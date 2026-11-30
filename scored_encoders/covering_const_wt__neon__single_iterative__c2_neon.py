from itertools import combinations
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


def _clique_cover(verts: list[int], adj: dict[int, set[int]]) -> list[list[int]]:
    unpart = set(verts)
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
    return cliques


def _add_amo(cnf: _CNF, lits: list[int]) -> None:
    n = len(lits)
    if n <= 1:
        return
    if n <= 7:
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
    if k == n - 1 or (n <= 6 and math.comb(n, k + 1) <= 6):
        for comb in combinations(lits, k + 1):
            cnf.add([-lit for lit in comb])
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
    hi = min(hi, n)
    lo = max(0, min(lo, hi))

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

        for j in range(max(1, cur_lo), min(hi + 1, cur_hi + 1) + 1):
            pj, pjm1, cj = get_prev(j), get_prev(j - 1), get_cur(j)
            emit([neg(pj), cj])
            emit([neg(pjm1), -lit, cj])
            emit([neg(cj), pjm1])
            emit([neg(cj), pj, lit])
        prev_lo, prev_hi, prev_vars = cur_lo, cur_hi, cur_vars
    return [prev_vars[j] for j in range(lo + 1, hi + 1)]


def _add_eq_k(cnf: _CNF, lits: list[int], k: int) -> None:
    n = len(lits)
    if k == 0:
        for lit in lits:
            cnf.add([-lit])
    elif k == n:
        for lit in lits:
            cnf.add([lit])
    elif k == 1:
        cnf.add(list(lits))
        _add_amo(cnf, lits)
    elif k == n - 1:
        neg = [-lit for lit in lits]
        cnf.add(neg)
        _add_amo(cnf, neg)
    else:
        _add_range_counter(cnf, lits, k, k)


def _add_lex(
    cnf: _CNF,
    a: list[int],
    b: list[int],
    fa: list[int | None],
    fb: list[int | None],
    strict: bool,
) -> None:
    aa: list[int] = []
    bb: list[int] = []
    for ai, bi, fai, fbi in zip(a, b, fa, fb):
        if fai is not None and fai == fbi:
            continue
        if fai == 1 and fbi == 0:
            strict = False
            break
        if fai == 0 and fbi == 1:
            if not aa:
                cnf.add([ai, -bi])
                return
            strict = True
            break
        aa.append(ai)
        bb.append(bi)
    L = len(aa)
    if L == 0:
        if strict and a:
            cnf.add([a[0]])
            cnf.add([-a[0]])
        return
    if L == 1:
        if strict:
            cnf.add([aa[0]])
            cnf.add([-bb[0]])
        else:
            cnf.add([-bb[0], aa[0]])
        return
    p = [0] + [cnf.new_var() for _ in range(L - 1)]
    cnf.add([-bb[0], aa[0]])
    cnf.add([p[1], aa[0]])
    cnf.add([p[1], -bb[0]])
    for k in range(1, L - 1):
        pk, pk1, ak, bk = p[k], p[k + 1], aa[k], bb[k]
        cnf.add([-pk, ak, -bk])
        cnf.add([-pk, pk1, ak])
        cnf.add([-pk, pk1, -bk])
    pl, al, bl = p[L - 1], aa[L - 1], bb[L - 1]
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
    orig_edges = {(u, v) for u, v in raw_edges if u in active_set and v in active_set}
    orig_adj: dict[int, set[int]] = {v: set() for v in active_cols}
    for u, v in orig_edges:
        orig_adj[u].add(v)
        orig_adj[v].add(u)

    all_edges = set(orig_edges)
    cur_adj: dict[int, set[int]] = {v: set(orig_adj[v]) for v in active_cols}
    U = [0] * N
    if w > 0:
        alive = list(active_cols)
        for v in alive:
            U[v] = M
        implied_done = False
        while alive:
            al_clq = _clique_cover(alive, cur_adj)
            clq_of = {v: cid for cid, clq in enumerate(al_clq) for v in clq}
            added_edge = False
            if not implied_done and w >= 3 and 2 <= len(alive) <= 80 and any(cur_adj[v] for v in alive):
                implied_done = True
                al_bit = {v: 1 << idx for idx, v in enumerate(alive)}
                al_all = (1 << len(alive)) - 1
                nbr_mask = {v: al_all ^ al_bit[v] ^ sum(al_bit[u] for u in cur_adj[v] if u in al_bit) for v in alive}
                clq_masks = [sum(al_bit[v] for v in clq) for clq in al_clq]
                for idx, u in enumerate(alive):
                    mu = nbr_mask[u]
                    for v in alive[idx + 1 :]:
                        if v not in cur_adj[u]:
                            cm = mu & nbr_mask[v]
                            if sum(1 for cmask in clq_masks if cm & cmask) < w - 2:
                                cur_adj[u].add(v)
                                cur_adj[v].add(u)
                                all_edges.add((u, v) if u < v else (v, u))
                                added_edge = True
            new_U = [0] * N
            for v in alive:
                nbrs = [u for u in alive if u != v and u not in cur_adj[v]]
                caps: dict[int, int] = {}
                for u in nbrs:
                    cid = clq_of[u]
                    caps[cid] = caps.get(cid, 0) + (1 if i_max == 1 else U[u])
                if len(caps) >= w - 1:
                    ub = min(U[v], _johnson_bound(len(nbrs), w - 1, i_max - 1, M))
                    if w >= 2 and i_max >= 1:
                        cvals = list(caps.values())
                        while ub > 0 and sum(ub if ub < s else s for s in cvals) < ub * (w - 1):
                            ub -= 1
                    new_U[v] = ub
            if new_U == U and not added_edge:
                break
            U = new_U
            alive = [v for v in alive if U[v] > 0]
            al_set = set(alive)
            for v in alive:
                cur_adj[v] &= al_set

    pos_u_set = {v for v in active_cols if U[v] > 0}
    red_adj = {v: orig_adj[v] & pos_u_set for v in pos_u_set}
    ft_map: dict[frozenset[int], list[int]] = {}
    for v in sorted(pos_u_set):
        ft_map.setdefault(frozenset(red_adj[v]), []).append(v)
    false_twins = [cls for cls in ft_map.values() if len(cls) >= 2]
    in_ft = {v for cls in false_twins for v in cls}
    tt_map: dict[frozenset[int], list[int]] = {}
    for v in sorted(pos_u_set):
        if v not in in_ft:
            tt_map.setdefault(frozenset(red_adj[v] | {v}), []).append(v)
    true_twins = [cls for cls in tt_map.values() if len(cls) >= 2]

    iso_map: dict[tuple[int, frozenset[int]], list[list[int]]] = {}
    for cls in true_twins:
        ext = frozenset(red_adj[cls[0]] - set(cls))
        iso_map.setdefault((len(cls), ext), []).append(cls)
    iso_groups = [grp for grp in iso_map.values() if len(grp) >= 2]

    for cls in false_twins + true_twins:
        ub = min(U[v] for v in cls)
        for v in cls:
            U[v] = ub
    for grp in iso_groups:
        ub = min(U[v] for cls in grp for v in cls)
        for cls in grp:
            for v in cls:
                U[v] = ub

    cls_min = {v: v for v in pos_u_set}
    grp_min = {v: v for v in pos_u_set}
    for cls in false_twins + true_twins:
        cm = min(cls)
        for v in cls:
            cls_min[v] = grp_min[v] = cm
    for grp in iso_groups:
        gm = min(min(cls) for cls in grp)
        for cls in grp:
            for v in cls:
                grp_min[v] = gm

    pos_u_cols = sorted(pos_u_set, key=lambda v: (U[v], -len(red_adj[v]), grp_min[v], cls_min[v], v))
    pos_in_pi = {v: idx for idx, v in enumerate(pos_u_cols)}

    full_adj: dict[int, set[int]] = {v: set() for v in active_cols}
    for u, v in all_edges:
        full_adj[u].add(v)
        full_adj[v].add(u)
    cliques = _clique_cover(active_cols, full_adj)
    for v in sorted(self_loops):
        cliques.append([v])
    if len(cliques) < w:
        split_clq: list[list[int]] = []
        rem = list(cliques)
        while rem and len(split_clq) + len(rem) < w:
            c_pop = rem.pop()
            split_clq.extend([v] for v in c_pop)
        cliques = split_clq + rem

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

    no_pos_edges = not any(full_adj[v] & pos_u_set for v in pos_u_cols)
    if no_pos_edges and w > 0 and len(pos_u_cols) >= w:
        for j, v in enumerate(pos_u_cols):
            fixed[0][v] = 1 if j < w else 0
        if M >= 2 and 0 <= i_max < w and 2 * w - i_max <= len(pos_u_cols):
            for j in range(i_max, w):
                fixed[1][pos_u_cols[j]] = 0
            for j in range(w, 2 * w - i_max):
                fixed[1][pos_u_cols[j]] = 1
            for j in range(2 * w, len(pos_u_cols)):
                fixed[1][pos_u_cols[j]] = 0

    for c in range(M):
        for v in range(N):
            fv = fixed[c][v]
            if fv == 1:
                cnf.add([x[c][v]])
            elif fv == 0:
                cnf.add([-x[c][v]])

    clq_id = {v: cid for cid, clq in enumerate(cliques) for v in clq}
    cross_edges = [(u, v) for u, v in all_edges if clq_id[u] != clq_id[v]]
    for c in range(M):
        q_lits: list[int] = []
        all_q: list[int] = []
        ones_lits: list[int] = []
        for clq in cliques:
            f_ones = [v for v in clq if fixed[c][v] == 1]
            if f_ones:
                ones_lits.extend(x[c][v] for v in f_ones)
                for v in clq:
                    if fixed[c][v] is None:
                        cnf.add([-x[c][v]])
                continue
            avail = [x[c][v] for v in clq if fixed[c][v] != 0]
            if not avail:
                all_q.append(x[c][clq[0]])
            elif len(avail) == 1:
                q_lits.append(avail[0])
                all_q.append(avail[0])
            else:
                _add_amo(cnf, avail)
                q = cnf.new_var()
                for lit in avail:
                    cnf.add([-lit, q])
                cnf.add([-q] + avail)
                q_lits.append(q)
                all_q.append(q)
        for u, v in cross_edges:
            if fixed[c][u] != 0 and fixed[c][v] != 0:
                cnf.add([-x[c][u], -x[c][v]])
        need = w - len(ones_lits)
        if need < 0:
            cnf.add([-lit for lit in ones_lits])
        elif need <= len(q_lits):
            _add_eq_k(cnf, q_lits, need)
        else:
            _add_eq_k(cnf, all_q, need)

    if M >= 2 and 0 <= i_max < w:
        if i_max == 0:
            for v in pos_u_cols:
                _add_amo(cnf, [x[c][v] for c in range(M) if fixed[c][v] != 0])
        else:
            allowed_pairs: list[tuple[int, int]] = []
            need_exact_pairs = False
            use_col_pair = False
            pair_slack = -1
            if i_max == 1:
                for idx, u in enumerate(pos_u_cols):
                    au = full_adj[u]
                    for v in pos_u_cols[idx + 1 :]:
                        if v not in au:
                            allowed_pairs.append((u, v))
                pair_slack = len(allowed_pairs) - M * (w * (w - 1) // 2)
                need_exact_pairs = 0 <= pair_slack <= 4 and len(allowed_pairs) <= 120 and w >= 2
                use_col_pair = need_exact_pairs or len(allowed_pairs) * M <= (M * (M - 1) // 2) * len(pos_u_cols)
            if use_col_pair:
                pair_deficits: list[int] = []
                for u, v in allowed_pairs:
                    both_one = [c for c in range(M) if fixed[c][u] == 1 and fixed[c][v] == 1]
                    if both_one:
                        c0 = both_one[0]
                        for c in range(M):
                            if c != c0 and fixed[c][u] != 0 and fixed[c][v] != 0:
                                cnf.add([-x[c][u], -x[c][v]])
                        continue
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
                            if need_exact_pairs:
                                cnf.add([-pv, x[c][u]])
                                cnf.add([-pv, x[c][v]])
                            plits.append(pv)
                    _add_amo(cnf, plits)
                    if need_exact_pairs:
                        z_lits = [x[c][u] if fixed[c][u] == 0 else x[c][v] for c in range(M)]
                        if pair_slack == 0:
                            cnf.add(plits if plits else z_lits)
                        elif not plits:
                            cov = cnf.new_var()
                            cnf.add([-cov] + z_lits)
                            pair_deficits.append(-cov)
                        elif len(plits) == 1:
                            pair_deficits.append(-plits[0])
                        else:
                            cov = cnf.new_var()
                            for pl in plits:
                                cnf.add([-pl, cov])
                            cnf.add([-cov] + plits)
                            pair_deficits.append(-cov)
                if need_exact_pairs and pair_slack > 0:
                    _add_tot_amk(cnf, pair_deficits, pair_slack)
            else:
                pos_cliques = [c_sub for clq in cliques if (c_sub := [v for v in clq if v in pos_u_set])]
                for a in range(M):
                    for b in range(a + 1, M):
                        ylits: list[int] = []
                        common_lits: list[int] = []
                        for clq in pos_cliques:
                            active_vs: list[int] = []
                            hit = False
                            for v in clq:
                                fa, fb = fixed[a][v], fixed[b][v]
                                if fa == 0 or fb == 0:
                                    continue
                                if fa == 1 and fb == 1:
                                    common_lits.append(x[a][v])
                                    hit = True
                                    break
                                active_vs.append(v)
                            if hit or not active_vs:
                                continue
                            if len(active_vs) == 1:
                                v = active_vs[0]
                                fa, fb = fixed[a][v], fixed[b][v]
                                if fa == 1:
                                    ylits.append(x[b][v])
                                elif fb == 1:
                                    ylits.append(x[a][v])
                                else:
                                    yv = cnf.new_var()
                                    cnf.add([-x[a][v], -x[b][v], yv])
                                    ylits.append(yv)
                            else:
                                yv = cnf.new_var()
                                for v in active_vs:
                                    fa, fb = fixed[a][v], fixed[b][v]
                                    if fa == 1:
                                        cnf.add([-x[b][v], yv])
                                    elif fb == 1:
                                        cnf.add([-x[a][v], yv])
                                    else:
                                        cnf.add([-x[a][v], -x[b][v], yv])
                                ylits.append(yv)
                        rem = i_max - len(common_lits)
                        if rem < 0:
                            cnf.add([-lit for lit in common_lits])
                        else:
                            _add_tot_amk(cnf, ylits, rem)

    slack = sum(U) - M * w
    if i_max == 0 and 0 <= slack <= 6 and pos_u_cols:
        if slack == 0:
            for v in pos_u_cols:
                if any(fixed[c][v] == 1 for c in range(M)):
                    continue
                avail = [x[c][v] for c in range(M) if fixed[c][v] != 0]
                cnf.add(avail if avail else [x[c][v] for c in range(M)])
        elif len(pos_u_cols) <= 100:
            deficits: list[int] = []
            for v in pos_u_cols:
                if any(fixed[c][v] == 1 for c in range(M)):
                    continue
                col = [x[c][v] for c in range(M) if fixed[c][v] != 0] or [x[c][v] for c in range(M)]
                if len(col) == 1:
                    deficits.append(-col[0])
                else:
                    uv = cnf.new_var()
                    for lit in col:
                        cnf.add([-lit, uv])
                    cnf.add([-uv] + col)
                    deficits.append(-uv)
            if slack <= len(deficits):
                _add_eq_k(cnf, deficits, slack)
    elif 1 <= i_max < w and pos_u_cols:
        col_free = {v: [x[c][v] for c in range(M) if fixed[c][v] is None] for v in pos_u_cols}
        col_ones = {v: [x[c][v] for c in range(M) if fixed[c][v] == 1] for v in pos_u_cols}
        u_eff = {v: min(U[v], len(col_ones[v]) + len(col_free[v])) for v in pos_u_cols}
        rem_slack = slack - sum(U[v] - u_eff[v] for v in pos_u_cols)
        if 0 <= slack <= 6 and rem_slack >= 0 and sum(min(u_eff[v] - len(col_ones[v]), rem_slack) for v in pos_u_cols) <= 120:
            deficits = []
            for v in pos_u_cols:
                hi_v = u_eff[v] - len(col_ones[v])
                lo_v = max(0, hi_v - rem_slack)
                if lo_v == hi_v:
                    _add_eq_k(cnf, col_free[v], hi_v)
                else:
                    outs = _add_range_counter(cnf, col_free[v], lo_v, hi_v)
                    deficits.extend(-o for o in outs)
            if rem_slack > 0:
                _add_eq_k(cnf, deficits, rem_slack)
        elif 0 <= slack <= 6 and rem_slack < 0 and sum(min(U[v], slack) for v in pos_u_cols) <= 120:
            deficits = []
            for v in pos_u_cols:
                outs = _add_range_counter(cnf, [x[c][v] for c in range(M)], max(0, U[v] - slack), U[v])
                deficits.extend(-o for o in outs)
            if slack > 0:
                _add_eq_k(cnf, deficits, slack)
        else:
            for v in pos_u_cols:
                if U[v] < M:
                    rem = U[v] - len(col_ones[v])
                    if rem < 0:
                        cnf.add([-lit for lit in col_ones[v]])
                    else:
                        _add_tot_amk(cnf, col_free[v], rem)

    if M >= 2 and pos_u_cols:
        strict = i_max < w
        if strict:
            t = w - i_max
            l_act = len(pos_u_cols)
            row_cols = pos_u_cols[: l_act - 2 * t + 1] if l_act >= 2 * t else pos_u_cols
        else:
            row_cols = pos_u_cols
        for c in range(M - 1):
            _add_lex(
                cnf,
                [x[c][v] for v in row_cols],
                [x[c + 1][v] for v in row_cols],
                [fixed[c][v] for v in row_cols],
                [fixed[c + 1][v] for v in row_cols],
                strict,
            )

    for cls in false_twins + true_twins:
        ocls = sorted(cls, key=lambda v: pos_in_pi[v])
        for idx in range(len(ocls) - 1):
            u, v = ocls[idx], ocls[idx + 1]
            _add_lex(
                cnf,
                [x[c][u] for c in range(M)],
                [x[c][v] for c in range(M)],
                [fixed[c][u] for c in range(M)],
                [fixed[c][v] for c in range(M)],
                False,
            )

    for grp in iso_groups:
        ogrp = [sorted(cls, key=lambda v: pos_in_pi[v]) for cls in grp]
        ogrp.sort(key=lambda cls: pos_in_pi[cls[0]])
        for idx in range(len(ogrp) - 1):
            c1, c2 = ogrp[idx], ogrp[idx + 1]
            _add_lex(
                cnf,
                [x[r][v] for r in range(M) for v in c1],
                [x[r][v] for r in range(M) for v in c2],
                [fixed[r][v] for r in range(M) for v in c1],
                [fixed[r][v] for r in range(M) for v in c2],
                False,
            )

    return cnf.nvars, cnf.clauses, {"M": M, "N": N, "x": x}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    pos = {lit for lit in model_lits if lit > 0}
    return {"codewords": [[1 if var in pos else 0 for var in row] for row in meta["x"]]}
