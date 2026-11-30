import math

_T = object()
_F = object()


class _CNF:
    __slots__ = ("nvars", "clauses")

    def __init__(self) -> None:
        self.nvars = 0
        self.clauses: list[list[int]] = []

    def new_var(self) -> int:
        self.nvars += 1
        return self.nvars

    def add(self, clause: list[int]) -> None:
        self.clauses.append(clause)


def _johnson_bound(n: int, w: int, i_max: int, cap: int) -> int:
    if w < 0 or w > n:
        return 0
    if i_max >= w:
        return cap
    if i_max < 0:
        return min(cap, 1)
    if i_max == 0:
        return min(cap, n // w)
    sub = _johnson_bound(n - 1, w - 1, i_max - 1, cap)
    b = min(cap, (n * sub) // w)
    denom = w * w - n * i_max
    if denom > 0:
        b2 = (n * (w - i_max)) // denom
        if b2 < b:
            b = b2
    return b


def _add_amo(cnf: _CNF, lits: list[int]) -> None:
    n = len(lits)
    if n <= 1:
        return
    if n <= 5:
        for i in range(n):
            li = -lits[i]
            for j in range(i + 1, n):
                cnf.add([li, -lits[j]])
        return
    p = math.isqrt(n)
    q = (n + p - 1) // p
    rows = [cnf.new_var() for _ in range(p)]
    cols = [cnf.new_var() for _ in range(q)]
    for idx, lit in enumerate(lits):
        r, c = divmod(idx, q)
        cnf.add([-lit, rows[r]])
        cnf.add([-lit, cols[c]])
    _add_amo(cnf, rows)
    _add_amo(cnf, cols)


def _add_tot_amk(cnf: _CNF, lits: list[int], k: int) -> None:
    n = len(lits)
    if k >= n:
        return
    if k == 0:
        for lit in lits:
            cnf.add([-lit])
        return
    if k == 1:
        _add_amo(cnf, lits)
        return

    def build(sub: list[int], is_root: bool) -> list[int]:
        if len(sub) == 1:
            return sub
        mid = len(sub) // 2
        left = build(sub[:mid], False)
        right = build(sub[mid:], False)
        ml, mr = len(left), len(right)
        if is_root:
            for i in range(1, ml + 1):
                j = k + 1 - i
                if 1 <= j <= mr:
                    cnf.add([-left[i - 1], -right[j - 1]])
            return []
        m = min(ml + mr, k)
        out = [cnf.new_var() for _ in range(m)]
        for i in range(ml):
            cnf.add([-left[i], out[i]])
        for j in range(mr):
            cnf.add([-right[j], out[j]])
        for i in range(1, ml + 1):
            li = -left[i - 1]
            for j in range(1, mr + 1):
                s = i + j
                if s <= m:
                    cnf.add([li, -right[j - 1], out[s - 1]])
                elif s == k + 1:
                    cnf.add([li, -right[j - 1]])
        return out

    build(lits, True)


def _add_range_counter(cnf: _CNF, lits: list[int], lo: int, hi: int) -> list[int]:
    n = len(lits)
    if n == 0:
        return []

    def emit(items: list[object]) -> None:
        if _T in items:
            return
        cnf.add([x for x in items if x is not _F])  # type: ignore[misc]

    def neg(x: object) -> object:
        return _F if x is _T else (_T if x is _F else -x)  # type: ignore[operator]

    prev_lo, prev_hi = 0, 0
    prev_vars: dict[int, int] = {}
    for i, lit in enumerate(lits):
        cur_lo = max(0, lo - (n - 1 - i))
        cur_hi = min(i + 1, hi)
        cur_vars = {j: cnf.new_var() for j in range(cur_lo + 1, cur_hi + 1)}

        def get_prev(j: int) -> object:
            return _T if j <= prev_lo else (_F if j > prev_hi else prev_vars[j])

        def get_cur(j: int) -> object:
            return _T if j <= cur_lo else (_F if j > cur_hi else cur_vars[j])

        j_start = max(1, cur_lo)
        j_end = min(hi + 1, cur_hi + 1)
        for j in range(j_start, j_end + 1):
            pj, pjm1, cj = get_prev(j), get_prev(j - 1), get_cur(j)
            emit([neg(pj), cj])
            emit([neg(pjm1), -lit, cj])
            emit([neg(cj), pjm1])
            emit([neg(cj), pj, lit])
        prev_lo, prev_hi, prev_vars = cur_lo, cur_hi, cur_vars
    return [prev_vars[j] for j in range(lo + 1, hi + 1)]


def _add_lex(cnf: _CNF, a: list[int], b: list[int], strict: bool) -> None:
    L = len(a)
    if L == 0:
        return
    if L == 1:
        if strict:
            cnf.add([a[0]])
            cnf.add([-b[0]])
        else:
            cnf.add([-b[0], a[0]])
        return
    p = [0] + [cnf.new_var() for _ in range(L - 1)]
    cnf.add([-b[0], a[0]])
    cnf.add([p[1], a[0]])
    cnf.add([p[1], -b[0]])
    for k in range(1, L - 1):
        pk, pk1, ak, bk = p[k], p[k + 1], a[k], b[k]
        cnf.add([-pk, ak, -bk])
        cnf.add([-pk, pk1, ak])
        cnf.add([-pk, pk1, -bk])
    pl, al, bl = p[L - 1], a[L - 1], b[L - 1]
    if strict:
        cnf.add([-pl, al])
        cnf.add([-pl, -bl])
    else:
        cnf.add([-pl, al, -bl])


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    N = int(instance["N"])
    w = int(instance["w"])
    d_min = int(instance["d_min"])
    M = int(instance["M"])
    raw_forbid = instance.get("forbid_pairs") or []

    if M < 0 or N < 0:
        return 1, [[1], [-1]], {"M": M, "N": N, "x": []}
    if M == 0:
        return 1, [[1]], {"M": 0, "N": N, "x": []}
    if w < 0 or w > N:
        return 1, [[1], [-1]], {"M": M, "N": N, "x": []}
    i_max = (2 * w - d_min) // 2
    if M >= 2 and i_max < 0:
        return 1, [[1], [-1]], {"M": M, "N": N, "x": []}
    if N == 0:
        return 1, [[1]], {"M": M, "N": 0, "x": [[] for _ in range(M)]}

    self_loops: set[int] = set()
    raw_edges: set[tuple[int, int]] = set()
    for pair in raw_forbid:
        u, v = int(pair[0]), int(pair[1])
        if 0 <= u < N and 0 <= v < N:
            if u == v:
                self_loops.add(u)
            else:
                raw_edges.add((u, v) if u < v else (v, u))

    active_cols = [v for v in range(N) if v not in self_loops]
    active_set = set(active_cols)
    edges = {(u, v) for u, v in raw_edges if u in active_set and v in active_set}
    adj: dict[int, set[int]] = {v: set() for v in active_cols}
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)

    unpart = set(active_cols)
    cliques: list[list[int]] = []
    while unpart:
        v = min(unpart, key=lambda u: (-len(adj[u] & unpart), u))
        cand = adj[v] & unpart
        clq = [v]
        while cand:
            u = min(cand, key=lambda z: (-len(adj[z] & cand), z))
            clq.append(u)
            cand = cand & adj[u]
        cliques.append(clq)
        unpart.difference_update(clq)
    for v in sorted(self_loops):
        cliques.append([v])

    clique_of = {v: cid for cid, clq in enumerate(cliques) for v in clq}
    if len(cliques) < w:
        split_clq: list[list[int]] = []
        rem = list(cliques)
        while rem and len(split_clq) + len(rem) < w:
            c_pop = rem.pop()
            if len(c_pop) > 1:
                split_clq.extend([v] for v in c_pop)
            else:
                split_clq.append(c_pop)
        cliques = split_clq + rem

    ft_map: dict[frozenset[int], list[int]] = {}
    for v in active_cols:
        ft_map.setdefault(frozenset(adj[v]), []).append(v)
    false_twins = [cls for cls in ft_map.values() if len(cls) >= 2]
    in_ft = {v for cls in false_twins for v in cls}
    tt_map: dict[frozenset[int], list[int]] = {}
    for v in active_cols:
        if v not in in_ft:
            tt_map.setdefault(frozenset(adj[v] | {v}), []).append(v)
    true_twins = [cls for cls in tt_map.values() if len(cls) >= 2]

    U = [0] * N
    for v in active_cols:
        if w > 0:
            nbrs = [u for u in active_cols if u != v and u not in adj[v]]
            if len({clique_of[u] for u in nbrs}) >= w - 1:
                U[v] = _johnson_bound(len(nbrs), w - 1, i_max - 1, M)
    for cls in false_twins + true_twins:
        ub = min(U[v] for v in cls)
        for v in cls:
            U[v] = ub

    pos_u_cols = sorted((v for v in active_cols if U[v] > 0), key=lambda v: (U[v], -len(adj[v]), v))
    pi_cols = pos_u_cols + [v for v in range(N) if U[v] == 0]
    pos_in_pi = {v: idx for idx, v in enumerate(pi_cols)}

    cnf = _CNF()
    x = [[cnf.new_var() for _ in range(N)] for _ in range(M)]
    fixed: list[list[int | None]] = [[None] * N for _ in range(M)]

    for v in range(N):
        if U[v] == 0:
            for c in range(M):
                fixed[c][v] = 0
    prefix_u = 0
    for v in pos_u_cols:
        prefix_u += U[v]
        for c in range(prefix_u, M):
            fixed[c][v] = 0
    for cls in true_twins:
        ocls = sorted(cls, key=lambda v: pos_in_pi[v])
        for t in range(1, len(ocls)):
            v = ocls[t]
            for c in range(min(t, M)):
                fixed[c][v] = 0
    if not self_loops and not edges and w > 0:
        for j in range(w):
            fixed[0][j] = 1
        for j in range(w, N):
            fixed[0][j] = 0
        if M >= 2 and 0 <= i_max < w and 2 * w - i_max <= N:
            for j in range(i_max, w):
                fixed[1][j] = 0
            for j in range(w, 2 * w - i_max):
                fixed[1][j] = 1
            for j in range(2 * w, N):
                fixed[1][j] = 0

    for c in range(M):
        for v in range(N):
            fv = fixed[c][v]
            if fv == 1:
                cnf.add([x[c][v]])
            elif fv == 0:
                cnf.add([-x[c][v]])

    clq_id = {v: cid for cid, clq in enumerate(cliques) for v in clq}
    cross_edges = [(u, v) for u, v in edges if clq_id[u] != clq_id[v]]
    for c in range(M):
        q_lits: list[int] = []
        for clq in cliques:
            if len(clq) == 1:
                q_lits.append(x[c][clq[0]])
            else:
                avail = [x[c][v] for v in clq if fixed[c][v] != 0]
                if len(avail) == 0:
                    q_lits.append(x[c][clq[0]])
                elif len(avail) == 1:
                    q_lits.append(avail[0])
                else:
                    _add_amo(cnf, avail)
                    q = cnf.new_var()
                    for lit in avail:
                        cnf.add([-lit, q])
                    cnf.add([-q] + avail)
                    q_lits.append(q)
        for u, v in cross_edges:
            if fixed[c][u] != 0 and fixed[c][v] != 0:
                cnf.add([-x[c][u], -x[c][v]])
        if not (all(fv is not None for fv in fixed[c]) and sum(fixed[c]) == w):  # type: ignore[arg-type]
            _add_range_counter(cnf, q_lits, w, w)

    if M >= 2 and 0 <= i_max < w:
        if i_max == 0:
            for v in pos_u_cols:
                _add_amo(cnf, [x[c][v] for c in range(M) if fixed[c][v] != 0])
        else:
            use_col_pair = False
            allowed_pairs: list[tuple[int, int]] = []
            if i_max == 1:
                for idx, u in enumerate(pos_u_cols):
                    au = adj[u]
                    for v in pos_u_cols[idx + 1 :]:
                        if v not in au:
                            allowed_pairs.append((u, v))
                use_col_pair = len(allowed_pairs) * M <= (M * (M - 1) // 2) * len(pos_u_cols)
            if use_col_pair:
                for u, v in allowed_pairs:
                    both_one = [c for c in range(M) if fixed[c][u] == 1 and fixed[c][v] == 1]
                    if both_one:
                        c0 = both_one[0]
                        for c in range(M):
                            if c != c0 and fixed[c][u] != 0 and fixed[c][v] != 0:
                                cnf.add([-x[c][u], -x[c][v]])
                    else:
                        plits: list[int] = []
                        for c in range(M):
                            fu, fv = fixed[c][u], fixed[c][v]
                            if fu == 0 or fv == 0:
                                continue
                            if fu == 1:
                                plits.append(x[c][v])
                            elif fv == 1:
                                plits.append(x[c][u])
                            else:
                                pv = cnf.new_var()
                                cnf.add([-x[c][u], -x[c][v], pv])
                                plits.append(pv)
                        _add_amo(cnf, plits)
            else:
                for a in range(M):
                    for b in range(a + 1, M):
                        ylits: list[int] = []
                        common = 0
                        for v in pos_u_cols:
                            fa, fb = fixed[a][v], fixed[b][v]
                            if fa == 0 or fb == 0:
                                continue
                            if fa == 1 and fb == 1:
                                common += 1
                            elif fa == 1:
                                ylits.append(x[b][v])
                            elif fb == 1:
                                ylits.append(x[a][v])
                            else:
                                yv = cnf.new_var()
                                cnf.add([-x[a][v], -x[b][v], yv])
                                ylits.append(yv)
                        if i_max - common >= 0:
                            _add_tot_amk(cnf, ylits, i_max - common)

    slack = sum(U) - M * w
    if i_max == 0 and 0 <= slack <= 4 and pos_u_cols:
        if slack == 0:
            for v in pos_u_cols:
                cnf.add([x[c][v] for c in range(M)])
        elif len(pos_u_cols) <= 80:
            deficits: list[int] = []
            for v in pos_u_cols:
                uv = cnf.new_var()
                col = [x[c][v] for c in range(M)]
                for lit in col:
                    cnf.add([-lit, uv])
                cnf.add([-uv] + col)
                deficits.append(-uv)
            _add_range_counter(cnf, deficits, slack, slack)
    elif 1 <= i_max < w and pos_u_cols:
        if 0 <= slack <= 4 and sum(min(U[v], slack) for v in pos_u_cols) <= 100:
            deficits = []
            for v in pos_u_cols:
                outs = _add_range_counter(cnf, [x[c][v] for c in range(M)], max(0, U[v] - slack), U[v])
                deficits.extend(-o for o in outs)
            if slack > 0:
                _add_range_counter(cnf, deficits, slack, slack)
        else:
            for v in pos_u_cols:
                if U[v] < M:
                    col_lits = [x[c][v] for c in range(M) if fixed[c][v] is None]
                    ones = sum(1 for c in range(M) if fixed[c][v] == 1)
                    if U[v] - ones >= 0:
                        _add_tot_amk(cnf, col_lits, U[v] - ones)

    if M >= 2 and pos_u_cols:
        strict = i_max < w
        if strict:
            t = w - i_max
            l_act = len(pos_u_cols)
            row_cols = pos_u_cols[: l_act - 2 * t + 1] if l_act >= 2 * t else pos_u_cols
        else:
            row_cols = pos_u_cols
        for c in range(M - 1):
            _add_lex(cnf, [x[c][v] for v in row_cols], [x[c + 1][v] for v in row_cols], strict)

    for cls in false_twins + true_twins:
        ocls = sorted((v for v in cls if U[v] > 0), key=lambda v: pos_in_pi[v])
        for idx in range(len(ocls) - 1):
            u, v = ocls[idx], ocls[idx + 1]
            _add_lex(cnf, [x[c][u] for c in range(M)], [x[c][v] for c in range(M)], False)

    return cnf.nvars, cnf.clauses, {"M": M, "N": N, "x": x}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    pos = {lit for lit in model_lits if lit > 0}
    return {"codewords": [[1 if var in pos else 0 for var in row] for row in meta["x"]]}
