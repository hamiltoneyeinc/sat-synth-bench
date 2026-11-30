"""High-performance, 100% sound SAT encoder for Graph L(2,1)-Labeling."""

_popcount = int.bit_count if hasattr(int, "bit_count") else lambda x: bin(x).count("1")


def _iter_bits(mask: int):
    while mask:
        lsb = mask & -mask
        yield lsb.bit_length() - 1
        mask ^= lsb


def _add_amo(lits: list[int], clauses: list[list[int]], new_var) -> None:
    m = len(lits)
    if m <= 1:
        return
    if m <= 10:
        for i in range(m):
            ni = -lits[i]
            for j in range(i + 1, m):
                clauses.append([ni, -lits[j]])
        return
    prev = new_var()
    clauses.append([-lits[0], prev])
    for i in range(1, m - 1):
        curr = new_var()
        li = lits[i]
        clauses.append([-li, curr])
        clauses.append([-prev, curr])
        clauses.append([-prev, -li])
        prev = curr
    clauses.append([-prev, -lits[m - 1]])


def _add_atmost(lits: list[int], k: int, clauses: list[list[int]], new_var) -> None:
    m = len(lits)
    if k >= m:
        return
    if k <= 0:
        for lit in lits:
            clauses.append([-lit])
        return
    if k == 1:
        _add_amo(lits, clauses, new_var)
        return
    prev = [new_var()]
    clauses.append([-lits[0], prev[0]])
    for i in range(1, m - 1):
        max_j = i if i < k else k - 1
        curr = [new_var() for _ in range(max_j + 1)]
        li = lits[i]
        clauses.append([-li, curr[0]])
        for j in range(len(prev)):
            clauses.append([-prev[j], curr[j]])
        for j in range(1, max_j + 1):
            clauses.append([-li, -prev[j - 1], curr[j]])
        if len(prev) == k:
            clauses.append([-li, -prev[k - 1]])
        prev = curr
    clauses.append([-lits[m - 1], -prev[k - 1]])


def _add_lt(xu: list[int], xv: list[int], clauses: list[list[int]], new_var) -> None:
    k = len(xu)
    if k <= 12:
        for a in range(k):
            nxa = -xu[a]
            for b in range(a + 1):
                clauses.append([nxa, -xv[b]])
        return
    clauses.append([-xv[0]])
    ge = [0] * k
    for c in range(1, k):
        ge[c] = new_var()
    clauses.append([-xu[k - 1], ge[k - 1]])
    for c in range(k - 2, 0, -1):
        clauses.append([-ge[c + 1], ge[c]])
        clauses.append([-xu[c], ge[c]])
    for c in range(1, k):
        clauses.append([-ge[c], -xv[c]])


def _greedy_g2_clique(init_mask: int, cand: int, adj12: list[int], min_sz: int) -> int:
    cmask = init_mask
    csz = _popcount(cmask)
    while cand:
        if csz + _popcount(cand) < min_sz:
            return 0
        best_u = -1
        best_d = -1
        tmp = cand
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            d = _popcount(cand & adj12[u])
            if d > best_d:
                best_d = d
                best_u = u
            tmp ^= lsb
        cmask |= 1 << best_u
        csz += 1
        cand &= adj12[best_u]
    return cmask if csz >= min_sz else 0


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = int(instance["n"])
    span = int(instance["span"])
    raw_edges = instance["edges"]

    if n <= 0:
        return 1, [[1]], {"n": 0, "span": span, "x_start": []}
    if span < 0:
        return 1, [[1], [-1]], {"n": n, "span": span, "x_start": []}

    adj1 = [0] * n
    for edge in raw_edges:
        u, v = int(edge[0]), int(edge[1])
        if 0 <= u < n and 0 <= v < n and u != v:
            adj1[u] |= 1 << v
            adj1[v] |= 1 << u

    nbrs = [list(_iter_bits(adj1[v])) for v in range(n)]
    deg = [len(nbrs[v]) for v in range(n)]
    edges = [(u, v) for u in range(n) for v in nbrs[u] if v > u]

    if span == 0:
        clauses = [[v + 1] for v in range(n)]
        for u, v in edges:
            clauses.append([-(u + 1), -(v + 1)])
        return n, clauses, {"n": n, "span": 0, "x_start": [v + 1 for v in range(n)]}

    k = span + 1
    nvars = 0
    clauses: list[list[int]] = []

    def new_var() -> int:
        nonlocal nvars
        nvars += 1
        return nvars

    # 1. Vertex direct vars x[v, c] and 2-window vars p[v, c] <=> (x[v, c] | x[v, c+1]).
    x_start = [-1] * n
    x_vars: list[list[int] | None] = [None] * n
    p_vars: list[list[int] | None] = [None] * n
    for v in range(n):
        if deg[v] == 0:
            clauses.append([new_var()])
            continue
        x_start[v] = nvars + 1
        xv = [new_var() for _ in range(k)]
        pv = [new_var() for _ in range(span)]
        x_vars[v] = xv
        p_vars[v] = pv
        for c in range(span):
            pvc = pv[c]
            clauses.append([-xv[c], pvc])
            clauses.append([-xv[c + 1], pvc])
            clauses.append([-pvc, xv[c], xv[c + 1]])
        even = [pv[c] for c in range(0, span, 2)]
        if span % 2 == 0:
            even.append(xv[span])
        clauses.append(even)
        odd = [xv[0]] + [pv[c] for c in range(1, span, 2)]
        if span % 2 == 1:
            odd.append(xv[span])
        clauses.append(odd)
        _add_amo(xv, clauses, new_var)
        if span >= 2 and len(even) <= 6:
            _add_amo(even, clauses, new_var)
            for i in range(len(odd)):
                ni = -odd[i]
                for j in range(i + 1, len(odd)):
                    if i == 0 and j == len(odd) - 1 and span % 2 == 1:
                        continue
                    clauses.append([ni, -odd[j]])

    # 2. Distance-1 constraints: |f(u) - f(v)| >= 2 <=> forall c in 0..span-1, ~(p[u,c] & p[v,c]).
    for u, v in edges:
        pu = p_vars[u]
        pv = p_vars[v]
        for c in range(span):
            clauses.append([-pu[c], -pv[c]])

    # 3. Distance-2 graph (bitsets) and constraints: f(u) != f(v) for dist(u, v) == 2.
    adj12 = [0] * n
    adj2 = [0] * n
    for v in range(n):
        if deg[v] == 0:
            continue
        m = adj1[v]
        for u in nbrs[v]:
            m |= adj1[u]
        m &= ~(1 << v)
        adj12[v] = m
        adj2[v] = m & ~adj1[v]

    num_e2 = sum(_popcount(m) for m in adj2) // 2
    if num_e2 * k <= 60000:
        for u in range(n):
            xu = x_vars[u]
            if xu is None:
                continue
            for v in _iter_bits(adj2[u] >> (u + 1)):
                xv = x_vars[u + 1 + v]
                for c in range(k):
                    clauses.append([-xu[c], -xv[c]])
    else:
        uncov = list(adj2)
        for w in sorted(range(n), key=lambda v: (-deg[v], v)):
            if deg[w] < 10:
                break
            nw = nbrs[w]
            mw = adj1[w]
            cov = sum(_popcount(uncov[u] & mw) for u in nw) // 2
            if cov > 3 * deg[w]:
                for c in range(k):
                    _add_amo([x_vars[u][c] for u in nw], clauses, new_var)
                for u in nw:
                    uncov[u] &= ~mw
        for u in range(n):
            xu = x_vars[u]
            if xu is None:
                continue
            for v in _iter_bits(uncov[u] >> (u + 1)):
                xv = x_vars[u + 1 + v]
                for c in range(k):
                    clauses.append([-xu[c], -xv[c]])

    # 4. Neighborhood domain pruning, exact bijection (deg == span - 1), and AMK on unused labels.
    avail = [k - ((1 if c > 0 else 0) + 1 + (1 if c < span else 0)) for c in range(k)]
    for w in range(n):
        d = deg[w]
        if d == 0:
            continue
        xw = x_vars[w]
        for c in range(k):
            if d > avail[c]:
                clauses.append([-xw[c]])
        if span >= 2 and d == span - 1:
            nw = nbrs[w]
            a0 = {c2 for c2 in range(k) if c2 >= 2}
            a_hi = {c2 for c2 in range(k) if c2 <= span - 2}
            for c2 in sorted(a0 & a_hi):
                clauses.append([x_vars[u][c2] for u in nw])
            for c2 in sorted(a0 - a_hi):
                clauses.append([-xw[0]] + [x_vars[u][c2] for u in nw])
            for c2 in sorted(a_hi - a0):
                clauses.append([-xw[span]] + [x_vars[u][c2] for u in nw])

    used_aux = 0
    cand_w = [w for w in range(n) if deg[w] >= 2 and 3 <= k - deg[w] <= (5 if n * k <= 4000 else 4)]
    cand_w.sort(key=lambda w: (k - deg[w], -deg[w], w))
    for w in cand_w:
        b = k - deg[w]
        est = (b + 1) * k
        if used_aux + est > (45000 if b == 3 else 25000):
            continue
        used_aux += est
        nw = nbrs[w]
        xw = x_vars[w]
        pw = p_vars[w]
        yw = [new_var() for _ in range(k)]
        for c in range(k):
            yc = yw[c]
            clauses.append([-yc] + [x_vars[u][c] for u in nw])
            for u in nw:
                clauses.append([-x_vars[u][c], yc])
        for c in range(span):
            clauses.append([-pw[c], -yw[c]])
            clauses.append([-pw[c], -yw[c + 1]])
        if b == 3:
            for c in range(1, span):
                nxc = -xw[c]
                for c2 in range(k):
                    if abs(c2 - c) >= 2:
                        clauses.append([nxc, yw[c2]])
        _add_atmost([-yc for yc in yw], b, clauses, new_var)

    # 5. Polynomial-time greedy G^2-clique surjectivity / cardinality constraints.
    if span >= 2 and n >= 4:
        min_clq = min(k, max(4, k - 2))
        closed_nh = {(1 << w) | adj1[w] for w in range(n) if deg[w] >= 1}
        seeds = [v for v in range(n) if deg[v] >= 1]
        seeds.sort(key=lambda v: (-_popcount(adj12[v]), -deg[v], v))
        seeds = seeds[: n if n <= 80 else 48]
        found: set[int] = set()
        for v in seeds:
            c1 = _greedy_g2_clique(1 << v, adj12[v], adj12, min_clq)
            if c1 and c1 not in closed_nh:
                found.add(c1)
            cm = (1 << v) | adj1[v]
            cand = adj2[v]
            for u in nbrs[v]:
                cand &= adj12[u]
                if not cand:
                    break
            c2 = _greedy_g2_clique(cm, cand, adj12, min_clq)
            if c2 and c2 not in closed_nh:
                found.add(c2)
        ranked = sorted(((_popcount(m), m) for m in found), key=lambda t: (-t[0], t[1]))
        kept_full: set[int] = set()
        kept_near: list[int] = []
        cnt_k1 = cnt_k2 = 0
        for sz, cmask in ranked:
            verts = list(_iter_bits(cmask))
            if sz >= k:
                sub = verts[:k]
                smask = 0
                for u in sub:
                    smask |= 1 << u
                if smask in kept_full or len(kept_full) >= 12:
                    continue
                kept_full.add(smask)
                for c in range(k):
                    clauses.append([x_vars[u][c] for u in sub])
            elif sz == k - 1 and sz >= 4 and cnt_k1 < 12:
                if any(_popcount(pm & cmask) >= sz - 1 for pm in kept_near):
                    continue
                est = k + (0 if k <= 10 else k)
                if used_aux + est > 55000:
                    continue
                used_aux += est
                cnt_k1 += 1
                kept_near.append(cmask)
                yc = [new_var() for _ in range(k)]
                for c in range(k):
                    clauses.append([-yc[c]] + [x_vars[u][c] for u in verts])
                    for u in verts:
                        clauses.append([-x_vars[u][c], yc[c]])
                _add_amo([-v for v in yc], clauses, new_var)
            elif sz == k - 2 and sz >= 5 and cnt_k2 < 6:
                if any(_popcount(pm & cmask) >= sz - 1 for pm in kept_near):
                    continue
                est = 3 * k
                if used_aux + est > 55000:
                    continue
                used_aux += est
                cnt_k2 += 1
                kept_near.append(cmask)
                yc = [new_var() for _ in range(k)]
                for c in range(k):
                    clauses.append([-yc[c]] + [x_vars[u][c] for u in verts])
                    for u in verts:
                        clauses.append([-x_vars[u][c], yc[c]])
                _add_atmost([-v for v in yc], 2, clauses, new_var)

    # 6. Provably sound per-component symmetry breaking: label reversal + twin ordering.
    seen = [False] * n
    mid = span // 2
    for start in range(n):
        if seen[start] or deg[start] == 0:
            continue
        comp = [start]
        seen[start] = True
        head = 0
        while head < len(comp):
            cur = comp[head]
            head += 1
            for u in nbrs[cur]:
                if not seen[u]:
                    seen[u] = True
                    comp.append(u)
        comp.sort()
        v0 = max(comp, key=lambda v: (deg[v], sum(deg[u] for u in nbrs[v]), -v))
        for c in range(mid + 1, k):
            clauses.append([-x_vars[v0][c]])
        protected = {v0}
        if span % 2 == 0:
            ft_cnt: dict[int, int] = {}
            tt_cnt: dict[int, int] = {}
            for v in comp:
                if v != v0:
                    ft_cnt[adj1[v]] = ft_cnt.get(adj1[v], 0) + 1
                    km = adj1[v] | (1 << v)
                    tt_cnt[km] = tt_cnt.get(km, 0) + 1
            v1 = max(
                nbrs[v0],
                key=lambda u: (
                    1 if (ft_cnt.get(adj1[u], 0) == 1 and tt_cnt.get(adj1[u] | (1 << u), 0) == 1) else 0,
                    deg[u],
                    -u,
                ),
            )
            protected.add(v1)
            for c in range(mid + 1, k):
                clauses.append([-x_vars[v0][mid], -x_vars[v1][c]])
        rem = [v for v in comp if v not in protected]
        used_tw: set[int] = set()
        for step, key_fn in ((1, lambda v: adj1[v]), (2, lambda v: adj1[v] | (1 << v))):
            groups: dict[int, list[int]] = {}
            for v in rem:
                if v not in used_tw:
                    groups.setdefault(key_fn(v), []).append(v)
            for grp in groups.values():
                if len(grp) < 2:
                    continue
                used_tw.update(grp)
                kg = len(grp)
                for idx, u in enumerate(grp):
                    xu = x_vars[u]
                    for c in range(min(step * idx, k)):
                        clauses.append([-xu[c]])
                    hi = span - step * (kg - 1 - idx)
                    for c in range(max(0, hi + 1), k):
                        clauses.append([-xu[c]])
                for idx in range(kg - 1):
                    _add_lt(x_vars[grp[idx]], x_vars[grp[idx + 1]], clauses, new_var)

    return nvars, clauses, {"n": n, "span": span, "x_start": x_start}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    n = int(meta["n"])
    if n <= 0:
        return {"labeling": []}
    k = int(meta["span"]) + 1
    x_start = meta["x_start"]
    true_vars = {lit for lit in model_lits if lit > 0}
    labeling = [0] * n
    for v in range(n):
        base = x_start[v]
        if base < 0:
            labeling[v] = 0
            continue
        for c in range(k):
            if (base + c) in true_vars:
                labeling[v] = c
                break
    return {"labeling": labeling}
