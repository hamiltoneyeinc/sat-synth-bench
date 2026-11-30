import math


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = int(instance["n"])
    if n <= 0:
        return 0, [], {"n": 0, "rep_of": [], "rep_lists": [], "rep_vars": []}

    raw_lists = instance["lists"]
    orig_lists = [sorted({int(c) for c in raw_lists[v]}) for v in range(n)]
    for v in range(n):
        if not orig_lists[v]:
            return 1, [[1], [-1]], {"n": n, "rep_of": [0] * n, "rep_lists": [[]], "rep_vars": [[]]}

    adj_sets = [set() for _ in range(n)]
    for e in instance["edges"]:
        u, v = int(e[0]), int(e[1])
        if u == v:
            return 1, [[1], [-1]], {"n": n, "rep_of": [0] * n, "rep_lists": [[]], "rep_vars": [[]]}
        adj_sets[u].add(v)
        adj_sets[v].add(u)

    all_colors = sorted({c for lst in orig_lists for c in lst})
    color_to_idx = {c: i for i, c in enumerate(all_colors)}
    idx_lists = [[color_to_idx[c] for c in lst] for lst in orig_lists]

    # False-twin quotient: identical list and open neighborhood => identical color
    ft_groups: dict[tuple[tuple[int, ...], tuple[int, ...]], int] = {}
    orig_to_grp = [0] * n
    rep_orig: list[int] = []
    for v in range(n):
        key = (tuple(idx_lists[v]), tuple(sorted(adj_sets[v])))
        gid = ft_groups.get(key)
        if gid is None:
            gid = len(rep_orig)
            ft_groups[key] = gid
            rep_orig.append(v)
        orig_to_grp[v] = gid

    m = len(rep_orig)
    raw_adj = [set() for _ in range(m)]
    for gid, ov in enumerate(rep_orig):
        for nb in adj_sets[ov]:
            ng = orig_to_grp[nb]
            if ng != gid:
                raw_adj[gid].add(ng)

    order_g = sorted(
        range(m),
        key=lambda g: (len(idx_lists[rep_orig[g]]), -len(raw_adj[g]), rep_orig[g]),
    )
    g_to_r = [0] * m
    for r, g in enumerate(order_g):
        g_to_r[g] = r

    rep_of = [g_to_r[orig_to_grp[v]] for v in range(n)]
    rep_lists_orig = [orig_lists[rep_orig[g]] for g in order_g]
    L = [idx_lists[rep_orig[g]] for g in order_g]
    L_set = [set(lst) for lst in L]
    adj = [sorted(g_to_r[ng] for ng in raw_adj[g]) for g in order_g]
    deg = [len(a) for a in adj]

    nvars = 0
    clauses: list[list[int]] = []

    def new_var() -> int:
        nonlocal nvars
        nvars += 1
        return nvars

    def add_amo(lits: list[int]) -> None:
        k = len(lits)
        if k <= 1:
            return
        if k <= 6:
            for i in range(k):
                li = -lits[i]
                for j in range(i + 1, k):
                    clauses.append([li, -lits[j]])
            return
        p = math.isqrt(k)
        q = (k + p - 1) // p
        if p == 2:
            r_var = new_var()
            c_vars = [new_var() for _ in range(q)]
            for idx, lit in enumerate(lits):
                rv, cv = divmod(idx, q)
                clauses.append([-lit, r_var if rv == 0 else -r_var])
                clauses.append([-lit, c_vars[cv]])
            add_amo(c_vars)
        else:
            r_vars = [new_var() for _ in range(p)]
            c_vars = [new_var() for _ in range(q)]
            for idx, lit in enumerate(lits):
                rv, cv = divmod(idx, q)
                clauses.append([-lit, r_vars[rv]])
                clauses.append([-lit, c_vars[cv]])
            add_amo(r_vars)
            add_amo(c_vars)

    # Vertex variables, ALO, and compact binary AMO (1-var encoding for |L(v)| == 2)
    lit_of: list[dict[int, int]] = []
    rep_vars: list[list[int]] = []
    for r in range(m):
        lst = L[r]
        d = len(lst)
        if d == 1:
            v = new_var()
            lit_of.append({lst[0]: v})
            rep_vars.append([v])
            clauses.append([v])
        elif d == 2:
            v = new_var()
            lit_of.append({lst[0]: v, lst[1]: -v})
            rep_vars.append([v, -v])
        else:
            vs = [new_var() for _ in range(d)]
            lit_of.append({c: lv for c, lv in zip(lst, vs)})
            rep_vars.append(vs)
            clauses.append(vs[:])
            add_amo(vs)

    # Bitmasks for fast polynomial-time clique discovery and symmetry detection
    adj_mask = [0] * m
    col_mask = [0] * m
    for r in range(m):
        am = 0
        for nb in adj[r]:
            am |= 1 << nb
        adj_mask[r] = am
        cm = 0
        for c in L[r]:
            cm |= 1 << c
        col_mask[r] = cm

    tight_cliques: set[frozenset[int]] = set()
    delta1_cliques: set[frozenset[int]] = set()
    large_cliques: list[list[int]] = []
    large_seen: set[frozenset[int]] = set()
    covered_edges: set[tuple[int, int]] = set()
    ops_left = 120_000

    def grow_clique(init_q: list[int]) -> None:
        nonlocal ops_left
        q = list(init_q)
        u_msk = 0
        cand = adj_mask[q[0]]
        for w in q:
            u_msk |= col_mask[w]
        for w in q[1:]:
            cand &= adj_mask[w]
        if len(q) >= 3 and u_msk.bit_count() == len(q):
            tight_cliques.add(frozenset(q))
        while cand and ops_left > 0:
            best_u = -1
            best_key = None
            x = cand
            checked = 0
            while x and checked < 48:
                lsb = x & -x
                u = lsb.bit_length() - 1
                x ^= lsb
                checked += 1
                ops_left -= 1
                key = ((u_msk | col_mask[u]).bit_count(), -(cand & adj_mask[u]).bit_count(), len(L[u]), u)
                if best_key is None or key < best_key:
                    best_key = key
                    best_u = u
            if best_u < 0:
                break
            q.append(best_u)
            u_msk |= col_mask[best_u]
            cand &= adj_mask[best_u]
            q_cnt = len(q)
            u_cnt = u_msk.bit_count()
            if q_cnt >= 3 and u_cnt == q_cnt:
                tight_cliques.add(frozenset(q))
            elif u_cnt < q_cnt:
                break
        q_cnt = len(q)
        if q_cnt >= 3:
            fq = frozenset(q)
            if u_msk.bit_count() == q_cnt + 1 and len(delta1_cliques) < 250:
                delta1_cliques.add(fq)
            if q_cnt >= 10 and fq not in large_seen:
                large_seen.add(fq)
                large_cliques.append(sorted(q))
            if len(covered_edges) < 100_000 and q_cnt <= 64:
                sq = sorted(q)
                for i in range(q_cnt):
                    a = sq[i]
                    for j in range(i + 1, q_cnt):
                        covered_edges.add((a, sq[j]))

    for r in range(m):
        if ops_left <= 0:
            break
        if deg[r] >= 2:
            grow_clique([r])
    for u in range(m):
        if ops_left <= 0:
            break
        if deg[u] < 2:
            continue
        mu = adj_mask[u]
        for v in adj[u]:
            if ops_left <= 0:
                break
            if v > u and deg[v] >= 2 and (u, v) not in covered_edges and (mu & adj_mask[v]):
                grow_clique([u, v])

    # Edge conflicts (with 2-Product AMO compression on large cliques)
    if not large_cliques:
        for u in range(m):
            lu, lsu = lit_of[u], L_set[u]
            for v in adj[u]:
                if v > u:
                    lv, lsv = lit_of[v], L_set[v]
                    if len(lsu) <= len(lsv):
                        for c in L[u]:
                            if c in lsv:
                                clauses.append([-lu[c], -lv[c]])
                    else:
                        for c in L[v]:
                            if c in lsu:
                                clauses.append([-lu[c], -lv[c]])
    else:
        large_cliques.sort(key=len, reverse=True)
        color_edges: dict[int, list[tuple[int, int]]] = {}
        for u in range(m):
            lsu = L_set[u]
            for v in adj[u]:
                if v > u:
                    lsv = L_set[v]
                    if len(lsu) <= len(lsv):
                        for c in L[u]:
                            if c in lsv:
                                color_edges.setdefault(c, []).append((u, v))
                    else:
                        for c in L[v]:
                            if c in lsu:
                                color_edges.setdefault(c, []).append((u, v))
        for c in sorted(color_edges):
            edges_c = color_edges[c]
            covered_c: set[tuple[int, int]] = set()
            for q in large_cliques:
                qc = [v for v in q if c in L_set[v]]
                k = len(qc)
                if k >= 10:
                    uncov = sum(1 for i in range(k) for j in range(i + 1, k) if (qc[i], qc[j]) not in covered_c)
                    if uncov > 3 * k:
                        add_amo([lit_of[v][c] for v in qc])
                        for i in range(k):
                            a = qc[i]
                            for j in range(i + 1, k):
                                covered_c.add((a, qc[j]))
            for u, v in edges_c:
                if (u, v) not in covered_c:
                    clauses.append([-lit_of[u][c], -lit_of[v][c]])

    # Implied Hall/clique color-covering clauses for tight (|U|=|Q|) and near-tight (|U|=|Q|+1) cliques
    seen_cover: set[tuple[int, ...]] = set()
    for fq in sorted(tight_cliques, key=lambda s: (len(s), sorted(s))):
        if len(seen_cover) >= 8000:
            break
        by_c: dict[int, list[int]] = {}
        for v in sorted(fq):
            for c in L[v]:
                by_c.setdefault(c, []).append(lit_of[v][c])
        for c in sorted(by_c):
            cl = by_c[c]
            key = tuple(sorted(cl))
            if key not in seen_cover:
                seen_cover.add(key)
                clauses.append(cl)

    for fq in sorted(delta1_cliques, key=lambda s: (-len(s), sorted(s)))[:150]:
        by_c = {}
        for v in sorted(fq):
            for c in L[v]:
                by_c.setdefault(c, []).append(lit_of[v][c])
        unused_lits: list[int] = []
        for c in sorted(by_c):
            vs_lits = by_c[c]
            if len(vs_lits) == 1:
                used_lit = vs_lits[0]
            else:
                used_lit = new_var()
                clauses.append([-used_lit] + vs_lits)
                for lv in vs_lits:
                    clauses.append([-lv, used_lit])
            unused_lits.append(-used_lit)
        add_amo(unused_lits)

    # Connected components & exact color-equivalence symmetry breaking
    comp_id = [-1] * m
    components: list[list[int]] = []
    for start in range(m):
        if comp_id[start] != -1:
            continue
        cid = len(components)
        comp = []
        stk = [start]
        comp_id[start] = cid
        while stk:
            u = stk.pop()
            comp.append(u)
            for nb in adj[u]:
                if comp_id[nb] == -1:
                    comp_id[nb] = cid
                    stk.append(nb)
        comp.sort()
        components.append(comp)

    sym_colors_by_comp: list[set[int]] = [set() for _ in range(len(components))]
    for cid, comp in enumerate(components):
        sup: dict[int, list[int]] = {}
        for v in comp:
            for c in L[v]:
                sup.setdefault(c, []).append(v)
        by_sup: dict[tuple[int, ...], list[int]] = {}
        for c in sorted(sup):
            by_sup.setdefault(tuple(sup[c]), []).append(c)
        for sup_t, colors in sorted(by_sup.items(), key=lambda kv: (kv[1][0], kv[0])):
            m_c = len(colors)
            if m_c < 2:
                continue
            sym_colors_by_comp[cid].update(colors)
            s_mask = 0
            for v in sup_t:
                s_mask |= 1 << v
            vis_s = 0
            for sv in sup_t:
                if (vis_s >> sv) & 1:
                    continue
                k_verts: list[int] = []
                stk = [sv]
                vis_s |= 1 << sv
                while stk:
                    u = stk.pop()
                    k_verts.append(u)
                    nbs = adj_mask[u] & s_mask & ~vis_s
                    while nbs:
                        lsb = nbs & -nbs
                        nb = lsb.bit_length() - 1
                        nbs ^= lsb
                        vis_s |= lsb
                        stk.append(nb)
                k_verts.sort()
                r_k = len(k_verts)
                if r_k == 1:
                    v0 = k_verts[0]
                    for j in range(1, m_c):
                        clauses.append([-lit_of[v0][colors[j]]])
                    continue
                k_mask = 0
                for v in k_verts:
                    k_mask |= 1 << v
                deg_k = {v: (adj_mask[v] & k_mask).bit_count() for v in k_verts}
                v0 = min(k_verts, key=lambda v: (len(L[v]), -deg_k[v], -deg[v], v))
                cp = [v0]
                cand = adj_mask[v0] & k_mask
                while cand and len(cp) < m_c:
                    best_u, best_key, x, chk = -1, None, cand, 0
                    while x and chk < 64:
                        lsb = x & -x
                        u = lsb.bit_length() - 1
                        x ^= lsb
                        chk += 1
                        key = (len(L[u]), -(cand & adj_mask[u]).bit_count(), -deg_k[u], u)
                        if best_key is None or key < best_key:
                            best_key, best_u = key, u
                    if best_u < 0:
                        break
                    cp.append(best_u)
                    cand &= adj_mask[best_u]
                in_cp = set(cp)
                rest = sorted((v for v in k_verts if v not in in_cp), key=lambda v: (len(L[v]), -deg_k[v], -deg[v], v))
                order = cp + rest
                for i in range(min(r_k, m_c)):
                    vi = order[i]
                    for j in range(i + 1, m_c):
                        clauses.append([-lit_of[vi][colors[j]]])
                q_pure = 0
                for v in cp:
                    if len(L[v]) == m_c:
                        q_pure += 1
                    else:
                        break
                rem_c = (m_c - 1) - q_pure
                if rem_c <= 0:
                    continue
                lim = min(r_k, max(m_c + 8, 2000 // rem_c))
                prev_u: dict[int, int] = {}
                for j in range(q_pure, m_c - 1):
                    cj, cj_next = colors[j], colors[j + 1]
                    cur_u: dict[int, int] = {}
                    for i in range(j, lim - 1):
                        lit_ij = lit_of[order[i]][cj]
                        if i == j:
                            u_ij = lit_ij
                        else:
                            up = cur_u[i - 1]
                            u_ij = new_var()
                            clauses.append([-u_ij, up, lit_ij])
                            clauses.append([-up, u_ij])
                            clauses.append([-lit_ij, u_ij])
                            if j > q_pure and (i - 1) in prev_u:
                                clauses.append([-u_ij, prev_u[i - 1]])
                        cur_u[i] = u_ij
                        clauses.append([-lit_of[order[i + 1]][cj_next], u_ij])
                    prev_u = cur_u

    # True-twin symmetry breaking (only when color list is disjoint from symmetric colors)
    tt_groups: dict[tuple[tuple[int, ...], tuple[int, ...]], list[int]] = {}
    for r in range(m):
        tt_groups.setdefault((tuple(L[r]), tuple(sorted(adj[r] + [r]))), []).append(r)
    for grp in sorted(tt_groups.values(), key=lambda g: g[0]):
        t = len(grp)
        if t < 2:
            continue
        lst = L[grp[0]]
        d = len(lst)
        if t > d or not L_set[grp[0]].isdisjoint(sym_colors_by_comp[comp_id[grp[0]]]):
            continue
        for k in range(t):
            vk = grp[k]
            for i in range(k):
                clauses.append([-lit_of[vk][lst[i]]])
            for i in range(d - t + k + 1, d):
                clauses.append([-lit_of[vk][lst[i]]])
        for k in range(t - 1):
            v1, v2 = grp[k], grp[k + 1]
            lo1, hi1, lo2, hi2 = k, d - t + k, k + 1, d - t + k + 1
            if d <= 8:
                for i in range(lo1, hi1 + 1):
                    l1 = -lit_of[v1][lst[i]]
                    for j in range(lo2, min(i, hi2 + 1)):
                        clauses.append([l1, -lit_of[v2][lst[j]]])
            elif hi1 > lo1:
                p_prev = lit_of[v1][lst[lo1]]
                clauses.append([-lit_of[v2][lst[lo1 + 1]], p_prev])
                for i in range(lo1 + 1, hi1):
                    lv1 = lit_of[v1][lst[i]]
                    p_cur = new_var()
                    clauses.append([-p_cur, p_prev, lv1])
                    clauses.append([-p_prev, p_cur])
                    clauses.append([-lv1, p_cur])
                    clauses.append([-p_prev, -lv1])
                    clauses.append([-lit_of[v2][lst[i + 1]], p_cur])
                    p_prev = p_cur

    meta = {"n": n, "rep_of": rep_of, "rep_lists": rep_lists_orig, "rep_vars": rep_vars}
    return nvars, clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    n = meta["n"]
    if n == 0:
        return {"coloring": []}
    true_set = {lit for lit in model_lits if lit > 0}
    rep_color: list[int] = []
    for colors, lits in zip(meta["rep_lists"], meta["rep_vars"]):
        chosen = colors[0]
        for c, lit in zip(colors, lits):
            if (lit > 0 and lit in true_set) or (lit < 0 and (-lit) not in true_set):
                chosen = c
                break
        rep_color.append(chosen)
    return {"coloring": [rep_color[r] for r in meta["rep_of"]]}
