from collections import deque
from math import isqrt

_popcount = int.bit_count if hasattr(int, "bit_count") else (lambda x: bin(x).count("1"))


def _iter_bits(mask: int):
    while mask:
        lsb = mask & -mask
        yield lsb.bit_length() - 1
        mask ^= lsb


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = int(instance["n"])
    if n == 0:
        return 0, [], {"n": 0, "mode": "empty"}

    raw_lists = instance["lists"]
    orig_lists = [sorted({int(c) for c in raw_lists[v]}) for v in range(n)]
    for v in range(n):
        if not orig_lists[v]:
            return 1, [[1], [-1]], {"n": n, "mode": "unsat"}

    all_colors = sorted({c for lst in orig_lists for c in lst})
    c_to_id = {c: i for i, c in enumerate(all_colors)}
    l_ids = [[c_to_id[c] for c in orig_lists[v]] for v in range(n)]
    l_mask = [0] * n
    for v in range(n):
        m = 0
        for cid in l_ids[v]:
            m |= 1 << cid
        l_mask[v] = m

    adj = [set() for _ in range(n)]
    for e in instance["edges"]:
        u, v = int(e[0]), int(e[1])
        if u == v:
            return 1, [[1], [-1]], {"n": n, "mode": "unsat"}
        if u > v:
            u, v = v, u
        if l_mask[u] & l_mask[v]:
            adj[u].add(v)
            adj[v].add(u)

    # Sound low-degree / conflict-free-color peeling (aborted if whole graph peels).
    color_cnt = [{cid: 0 for cid in l_ids[v]} for v in range(n)]
    for u in range(n):
        um = l_mask[u]
        for v in adj[u]:
            if u < v:
                for cid in _iter_bits(um & l_mask[v]):
                    color_cnt[u][cid] += 1
                    color_cnt[v][cid] += 1

    free_cnt = [sum(1 for cnt in color_cnt[v].values() if cnt == 0) for v in range(n)]
    deg = [len(adj[v]) for v in range(n)]
    peeled = [False] * n
    q = deque()
    for v in range(n):
        if deg[v] < len(l_ids[v]) or free_cnt[v] > 0:
            peeled[v] = True
            q.append(v)

    peel_order = []
    while q:
        v = q.popleft()
        peel_order.append(v)
        vm = l_mask[v]
        for u in adj[v]:
            if peeled[u]:
                continue
            deg[u] -= 1
            for cid in _iter_bits(l_mask[u] & vm):
                color_cnt[u][cid] -= 1
                if color_cnt[u][cid] == 0:
                    free_cnt[u] += 1
            if deg[u] < len(l_ids[u]) or free_cnt[u] > 0:
                peeled[u] = True
                q.append(u)

    if len(peel_order) == n:
        peel_order = []
        core_verts = list(range(n))
    else:
        core_verts = [v for v in range(n) if not peeled[v]]

    # Exact false-twin merging on non-isolated core vertices.
    core_set = set(core_verts)
    sig_rep = {}
    reps = []
    twins = []
    for v in core_verts:
        nbrs = tuple(sorted(u for u in adj[v] if u in core_set))
        if nbrs:
            sig = (nbrs, tuple(l_ids[v]))
            rep = sig_rep.get(sig)
            if rep is not None:
                twins.append([v, rep])
                continue
            sig_rep[sig] = v
        reps.append(v)

    m_n = len(reps)
    orig_to_loc = {v: i for i, v in enumerate(reps)}
    loc_l_ids = [l_ids[v] for v in reps]
    loc_l_mask = [l_mask[v] for v in reps]
    adj_mask = [0] * m_n
    edge_count = 0
    for i, u in enumerate(reps):
        am = 0
        for v in adj[u]:
            j = orig_to_loc.get(v)
            if j is not None:
                am |= 1 << j
                if i < j:
                    edge_count += 1
        adj_mask[i] = am

    nvars = 0
    clauses: list[list[int]] = []

    def new_var() -> int:
        nonlocal nvars
        nvars += 1
        return nvars

    def emit_amo(lit_list: list[int]) -> None:
        d = len(lit_list)
        if d <= 1:
            return
        if d <= 7:
            for a in range(d):
                la = -lit_list[a]
                for b in range(a + 1, d):
                    clauses.append([la, -lit_list[b]])
            return
        p = isqrt(d)
        if p * p < d:
            p += 1
        q_dim = (d + p - 1) // p
        rows = [new_var() for _ in range(p)]
        cols = [new_var() for _ in range(q_dim)]
        for idx, lit in enumerate(lit_list):
            r, c = divmod(idx, q_dim)
            clauses.append([-lit, rows[r]])
            clauses.append([-lit, cols[c]])
        emit_amo(rows)
        emit_amo(cols)

    # Variable allocation (1-variable encoding for 2-list vertices) + ALO + AMO.
    lits: list[dict[int, int]] = []
    var_info = []
    for i in range(m_n):
        cids = loc_l_ids[i]
        d = len(cids)
        lm = {}
        if d == 2:
            v = new_var()
            c0, c1 = cids
            lm[c0] = v
            lm[c1] = -v
            var_info.append([[v, all_colors[c0]], [-v, all_colors[c1]]])
        else:
            vs = []
            info = []
            for cid in cids:
                v = new_var()
                lm[cid] = v
                vs.append(v)
                info.append([v, all_colors[cid]])
            clauses.append(vs)
            if d >= 3:
                emit_amo(vs)
            var_info.append(info)
        lits.append(lm)

    # Edge conflict clauses.
    for i in range(m_n):
        li = lits[i]
        im = loc_l_mask[i]
        for j in _iter_bits(adj_mask[i] >> (i + 1)):
            jj = i + 1 + j
            lj = lits[jj]
            for cid in _iter_bits(im & loc_l_mask[jj]):
                clauses.append([-li[cid], -lj[cid]])

    # Per-component exact color symmetry breaking (clique anchoring + value precedence).
    visited = 0
    for start in range(m_n):
        if (visited >> start) & 1:
            continue
        comp = []
        stack = [start]
        visited |= 1 << start
        while stack:
            x = stack.pop()
            comp.append(x)
            nbrs = adj_mask[x] & ~visited
            while nbrs:
                lsb = nbrs & -nbrs
                y = lsb.bit_length() - 1
                nbrs ^= lsb
                visited |= lsb
                stack.append(y)
        if len(comp) < 2:
            continue
        comp.sort()
        c_supp: dict[int, int] = {}
        for v in comp:
            bv = 1 << v
            for cid in _iter_bits(loc_l_mask[v]):
                c_supp[cid] = c_supp.get(cid, 0) | bv
        supp_classes: dict[int, list[int]] = {}
        for cid, sm in c_supp.items():
            supp_classes.setdefault(sm, []).append(cid)
        ordered_classes = sorted(
            ((sm, sorted(cs)) for sm, cs in supp_classes.items() if len(cs) >= 2),
            key=lambda item: item[1][0],
        )
        for w_mask, s_cols in ordered_classes:
            m_col = len(s_cols)
            s_mask = 0
            for cid in s_cols:
                s_mask |= 1 << cid
            pure_list = [v for v in _iter_bits(w_mask) if loc_l_mask[v] == s_mask]
            best_q: list[int] = []
            if pure_list:
                pure_mask = 0
                for v in pure_list:
                    pure_mask |= 1 << v
                pure_list.sort(key=lambda v: (-_popcount(adj_mask[v] & pure_mask), -_popcount(adj_mask[v]), v))
                starts = pure_list[: (16 if len(pure_list) > 300 else 32)]
                for s0 in starts:
                    clq = [s0]
                    cand = adj_mask[s0] & pure_mask
                    while cand:
                        bv = -1
                        bk = None
                        for x in _iter_bits(cand):
                            key = (-_popcount(adj_mask[x] & cand), x)
                            if bk is None or key < bk:
                                bk = key
                                bv = x
                        clq.append(bv)
                        cand &= adj_mask[bv]
                    if len(clq) > len(best_q):
                        best_q = clq
                        if len(best_q) >= m_col:
                            break
            t = min(len(best_q), m_col)
            q_mask = 0
            for idx in range(t):
                qv = best_q[idx]
                q_mask |= 1 << qv
                clauses.append([lits[qv][s_cols[idx]]])
            if m_col - t <= 1:
                continue

            s_rem = s_cols[t:]
            r = len(s_rem)
            w_rem = w_mask & ~q_mask
            rem_cnt = _popcount(w_rem)
            if rem_cnt == 0:
                continue
            limit = min(rem_cnt, max(r + 16, 2000 // (r - 1)))
            if rem_cnt <= 250:
                w_seq = []
                placed = q_mask
                rem = w_rem
                while len(w_seq) < limit and rem:
                    bv = -1
                    bk = None
                    for x in _iter_bits(rem):
                        key = (
                            -_popcount(adj_mask[x] & placed),
                            -_popcount(adj_mask[x] & w_rem),
                            _popcount(loc_l_mask[x]),
                            x,
                        )
                        if bk is None or key < bk:
                            bk = key
                            bv = x
                    w_seq.append(bv)
                    placed |= 1 << bv
                    rem ^= 1 << bv
            else:
                w_seq = sorted(
                    _iter_bits(w_rem),
                    key=lambda x: (
                        -_popcount(adj_mask[x] & q_mask),
                        -_popcount(adj_mask[x] & w_rem),
                        _popcount(loc_l_mask[x]),
                        x,
                    ),
                )[:limit]

            l_len = len(w_seq)
            for idx in range(min(l_len, r - 1)):
                wi = w_seq[idx]
                for j in range(idx + 1, r):
                    clauses.append([-lits[wi][s_rem[j]]])
            for j in range(r - 1):
                if j + 1 >= l_len:
                    break
                cj, cj1 = s_rem[j], s_rem[j + 1]
                prev_p = lits[w_seq[j]][cj]
                for idx in range(j + 1, l_len):
                    wi = w_seq[idx]
                    clauses.append([-lits[wi][cj1], prev_p])
                    if idx < l_len - 1:
                        p_var = new_var()
                        clauses.append([-p_var, prev_p, lits[wi][cj]])
                        prev_p = p_var

    # Tight-clique cover clauses and near-tight (slack-1) clique Hall constraints.
    tight_cliques: list[tuple[list[int], int]] = []
    seen_tight: set[int] = set()
    slack1_cliques: list[tuple[list[int], int, int]] = []
    seen_slack1: set[int] = set()

    # Exact tight triangles (|L(i) | L(j) | L(k)| == 3).
    hi_tri = [0] * m_n
    for i in range(m_n):
        im = loc_l_mask[i]
        if _popcount(im) <= 3:
            hm = 0
            for off in _iter_bits(adj_mask[i] >> (i + 1)):
                j = i + 1 + off
                if _popcount(im | loc_l_mask[j]) <= 3:
                    hm |= 1 << j
            hi_tri[i] = hm
    tri_cap = 600
    for i in range(m_n):
        if len(tight_cliques) >= tri_cap:
            break
        hi_i = hi_tri[i]
        if not hi_i:
            continue
        im = loc_l_mask[i]
        for j in _iter_bits(hi_i):
            u_ij = im | loc_l_mask[j]
            for k in _iter_bits(hi_i & hi_tri[j]):
                u_ijk = u_ij | loc_l_mask[k]
                if _popcount(u_ijk) == 3:
                    cm = (1 << i) | (1 << j) | (1 << k)
                    if cm not in seen_tight:
                        seen_tight.add(cm)
                        tight_cliques.append(([i, j, k], u_ijk))
                        if len(tight_cliques) >= tri_cap:
                            break
            if len(tight_cliques) >= tri_cap:
                break

    # Multi-pass greedy clique growth minimizing |L(v) \ U| to catch tight/over-tight/slack-1 cliques.
    uncovered = adj_mask[:]
    vert_order = sorted(range(m_n), key=lambda x: (_popcount(loc_l_mask[x]), -_popcount(adj_mask[x]), x))
    seed_budget = 300 if edge_count > 25000 else min(1200, max(300, 3 * m_n))
    max_passes = 2 if edge_count > 25000 else 4
    seeds_used = 0
    for u in vert_order:
        if seeds_used >= seed_budget:
            break
        passes = 0
        um = loc_l_mask[u]
        while uncovered[u] and passes < max_passes and seeds_used < seed_budget:
            passes += 1
            seeds_used += 1
            best_v = -1
            bk = None
            for v in _iter_bits(uncovered[u]):
                key = (
                    _popcount(loc_l_mask[v] & ~um),
                    _popcount(loc_l_mask[v]),
                    -_popcount(adj_mask[u] & adj_mask[v]),
                    v,
                )
                if bk is None or key < bk:
                    bk = key
                    best_v = v
            uncovered[u] &= ~(1 << best_v)
            uncovered[best_v] &= ~(1 << u)
            c_list = [u, best_v]
            c_mask = (1 << u) | (1 << best_v)
            cur_u = um | loc_l_mask[best_v]
            cand = adj_mask[u] & adj_mask[best_v]
            while cand:
                bv = -1
                bk = None
                for v in _iter_bits(cand):
                    key = (
                        _popcount(loc_l_mask[v] & ~cur_u),
                        _popcount(loc_l_mask[v]),
                        -_popcount(adj_mask[v] & cand),
                        v,
                    )
                    if bk is None or key < bk:
                        bk = key
                        bv = v
                new_u = cur_u | loc_l_mask[bv]
                new_sz = len(c_list) + 1
                new_uc = _popcount(new_u)
                if new_uc < new_sz:
                    if len(c_list) >= 3 and c_mask not in seen_tight:
                        seen_tight.add(c_mask)
                        tight_cliques.append((c_list[:], cur_u))
                    break
                c_list.append(bv)
                c_mask |= 1 << bv
                cur_u = new_u
                cand &= adj_mask[bv]
                if new_uc == new_sz and new_sz >= 3 and c_mask not in seen_tight:
                    seen_tight.add(c_mask)
                    tight_cliques.append((c_list[:], cur_u))
            cur_uc = _popcount(cur_u)
            if len(c_list) >= 3 and cur_uc == len(c_list) + 1 and c_mask not in seen_slack1:
                seen_slack1.add(c_mask)
                slack1_cliques.append((c_list, cur_u, c_mask))
            if len(c_list) >= 3 and cur_uc <= len(c_list) + 1:
                for x in c_list:
                    uncovered[x] &= ~c_mask

    seen_cover: set[tuple[int, int]] = set()
    cover_emitted = 0
    for c_list, u_mask in tight_cliques:
        if cover_emitted >= 8000:
            break
        for cid in _iter_bits(u_mask):
            vm = 0
            cl = []
            for v in c_list:
                if (loc_l_mask[v] >> cid) & 1:
                    vm |= 1 << v
                    cl.append(lits[v][cid])
            key = (cid, vm)
            if cl and key not in seen_cover:
                seen_cover.add(key)
                clauses.append(cl)
                cover_emitted += 1

    slack1_cliques.sort(key=lambda item: (-len(item[0]), item[2]))
    slack1_limit = min(150, m_n)
    slack1_emitted = 0
    for c_list, u_mask, c_mask in slack1_cliques:
        if slack1_emitted >= slack1_limit:
            break
        if c_mask in seen_tight:
            continue
        neg_u = []
        for cid in _iter_bits(u_mask):
            uv = new_var()
            neg_u.append(-uv)
            clauses.append([-uv] + [lits[v][cid] for v in c_list if (loc_l_mask[v] >> cid) & 1])
        emit_amo(neg_u)
        slack1_emitted += 1

    meta = {
        "n": n,
        "mode": "sat",
        "reps": reps,
        "twins": twins,
        "peel_order": peel_order,
        "var_info": var_info,
    }
    return nvars, clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    n = meta["n"]
    if n == 0:
        return {"coloring": []}

    pos_set = {lit for lit in model_lits if lit > 0}
    coloring: list[int | None] = [None] * n
    reps = meta["reps"]
    var_info = meta["var_info"]
    for idx, orig_v in enumerate(reps):
        chosen = None
        for lit, color in var_info[idx]:
            if (lit > 0 and lit in pos_set) or (lit < 0 and (-lit) not in pos_set):
                chosen = color
                break
        coloring[orig_v] = var_info[idx][0][1] if chosen is None else chosen

    for w, rep in meta["twins"]:
        coloring[w] = coloring[rep]

    peel_order = meta["peel_order"]
    if peel_order:
        adj = [[] for _ in range(n)]
        for e in instance["edges"]:
            u, v = int(e[0]), int(e[1])
            if u != v:
                adj[u].append(v)
                adj[v].append(u)
        lists = instance["lists"]
        for v in reversed(peel_order):
            used = {coloring[u] for u in adj[v] if coloring[u] is not None}
            for c in lists[v]:
                ci = int(c)
                if ci not in used:
                    coloring[v] = ci
                    break

    return {"coloring": coloring}
