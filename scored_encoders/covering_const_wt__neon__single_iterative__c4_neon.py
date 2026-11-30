from itertools import combinations
import math

_T, _F = object(), object()


class _CNF:
    __slots__ = ("nvars", "clauses")
    def __init__(self) -> None: self.nvars, self.clauses = 0, []
    def new_var(self) -> int: self.nvars += 1; return self.nvars
    def add(self, clause: list[int]) -> None: self.clauses.append(clause)


def _johnson_bound(n: int, w: int, i_max: int, cap: int) -> int:
    if w < 0 or w > n: return 0
    if i_max >= w: return cap
    if i_max < 0: return min(cap, 1)
    if i_max == 0: return min(cap, n // w)
    b = min(cap, (n * _johnson_bound(n - 1, w - 1, i_max - 1, cap)) // w)
    d = w * w - n * i_max
    return min(b, (n * (w - i_max)) // d) if d > 0 else b


def _cap_ub(ub: int, vals: list[int], need: int) -> int:
    while ub > 0 and sum(ub if ub < s else s for s in vals) < ub * need: ub -= 1
    return ub


def _clique_cover(verts: list[int], adj: dict[int, set[int]]) -> list[list[int]]:
    unpart, cliques = set(verts), []
    while unpart:
        v = min(unpart, key=lambda u: (-len(adj[u] & unpart), u))
        cand, clq = adj[v] & unpart, [v]
        while cand:
            u = min(cand, key=lambda z: (-len(adj[z] & cand), z))
            clq.append(u); cand &= adj[u]
        cliques.append(clq); unpart.difference_update(clq)
    return cliques


def _add_amo(cnf: _CNF, lits: list[int]) -> None:
    n = len(lits)
    if n <= 1: return
    if n <= 7:
        for i in range(n):
            li = -lits[i]
            for j in range(i + 1, n): cnf.add([li, -lits[j]])
        return
    p = math.isqrt(n); q = (n + p - 1) // p
    rows, cols = [cnf.new_var() for _ in range(p)], [cnf.new_var() for _ in range(q)]
    for idx, lit in enumerate(lits):
        r, c = divmod(idx, q); cnf.add([-lit, rows[r]]); cnf.add([-lit, cols[c]])
    _add_amo(cnf, rows); _add_amo(cnf, cols)


def _tot_sum(cnf: _CNF, lits: list[int], cap: int) -> list[int]:
    if len(lits) == 1: return lits
    mid = len(lits) // 2
    left, right = _tot_sum(cnf, lits[:mid], cap), _tot_sum(cnf, lits[mid:], cap)
    ml, mr = len(left), len(right)
    m = min(ml + mr, cap)
    out = [cnf.new_var() for _ in range(m)]
    for i in range(ml): cnf.add([-left[i], out[i]])
    for j in range(mr): cnf.add([-right[j], out[j]])
    for i in range(1, ml + 1):
        li = -left[i - 1]
        for j in range(1, min(mr, cap + 1 - i) + 1):
            s = i + j; cnf.add([li, -right[j - 1], out[s - 1]] if s <= m else [li, -right[j - 1]])
    return out


def _add_tot_amk(cnf: _CNF, lits: list[int], k: int) -> None:
    n = len(lits)
    if k >= n: return
    if k == 0:
        for lit in lits: cnf.add([-lit])
    elif k == 1: _add_amo(cnf, lits)
    elif k == n - 1 or (n <= 9 and math.comb(n, k + 1) <= 10):
        for comb in combinations(lits, k + 1): cnf.add([-lit for lit in comb])
    else:
        mid = n // 2
        left, right = _tot_sum(cnf, lits[:mid], k), _tot_sum(cnf, lits[mid:], k)
        for i in range(1, len(left) + 1):
            j = k + 1 - i
            if 1 <= j <= len(right): cnf.add([-left[i - 1], -right[j - 1]])


def _add_range_counter(cnf: _CNF, lits: list[int], lo: int, hi: int) -> list[int]:
    n = len(lits)
    if n == 0: return []
    hi = min(hi, n); lo = max(0, min(lo, hi))
    if n == 1:
        if lo == 1: cnf.add([lits[0]])
        elif hi == 0: cnf.add([-lits[0]])
        return [lits[0]] if lo < hi else []
    neg = lambda x: _F if x is _T else (_T if x is _F else -x)
    prev_lo, prev_hi, prev_vars, start = (0, 1, {1: lits[0]}, 1) if (lo < n and hi > 0) else (0, 0, {}, 0)
    for i in range(start, n):
        lit = lits[i]
        cur_lo, cur_hi = max(0, lo - (n - 1 - i)), min(i + 1, hi)
        cur_vars = {j: cnf.new_var() for j in range(cur_lo + 1, cur_hi + 1)}
        for j in range(max(1, cur_lo), cur_hi + 2):
            pj = _T if j <= prev_lo else (_F if j > prev_hi else prev_vars[j])
            pjm1 = _T if j - 1 <= prev_lo else (_F if j - 1 > prev_hi else prev_vars[j - 1])
            cj = _T if j <= cur_lo else (_F if j > cur_hi else cur_vars[j])
            for xs in ([neg(pj), cj], [neg(pjm1), -lit, cj], [neg(cj), pjm1], [neg(cj), pj, lit]):
                if _T not in xs: cnf.add([x for x in xs if x is not _F])  # type: ignore[misc]
        prev_lo, prev_hi, prev_vars = cur_lo, cur_hi, cur_vars
    return [prev_vars[j] for j in range(lo + 1, hi + 1)]


def _add_eq_k(cnf: _CNF, lits: list[int], k: int) -> None:
    n = len(lits)
    if k == 0:
        for lit in lits: cnf.add([-lit])
    elif k == n:
        for lit in lits: cnf.add([lit])
    elif k == 1: cnf.add(list(lits)); _add_amo(cnf, lits)
    elif k == n - 1: neg = [-lit for lit in lits]; cnf.add(neg); _add_amo(cnf, neg)
    else: _add_range_counter(cnf, lits, k, k)


def _add_lex(cnf: _CNF, a: list[int], b: list[int], fa: list[int | None], fb: list[int | None], strict: bool) -> None:
    items: list[tuple[int, int, int | None, int | None]] = []
    for ai, bi, fai, fbi in zip(a, b, fa, fb):
        if fai is not None and fai == fbi: continue
        if fai == 1 and fbi == 0: strict = False; break
        if fai == 0 and fbi == 1: strict = True; break
        items.append((ai, bi, fai, fbi))
    while items and ((items[-1][2] == 0 or items[-1][3] == 1) if strict else (items[-1][2] == 1 or items[-1][3] == 0)):
        items.pop()
    if not items:
        if strict: v = a[0] if a else cnf.new_var(); cnf.add([v]); cnf.add([-v])
        return
    p_cur: int | None = None
    for ai, bi, fai, fbi in items[:-1]:
        pre = [] if p_cur is None else [-p_cur]
        if fai == 0 or fbi == 1: cnf.add(pre + ([-bi] if fai == 0 else [ai]))
        elif fai == 1 or fbi == 0:
            eq = bi if fai == 1 else -ai
            if p_cur is None: p_cur = eq
            else: pn = cnf.new_var(); cnf.add(pre + [-eq, pn]); p_cur = pn
        else:
            pn = cnf.new_var(); cnf.add(pre + [ai, -bi]); cnf.add(pre + [pn, ai]); cnf.add(pre + [pn, -bi]); p_cur = pn
    ai, bi, fai, fbi = items[-1]
    pre = [] if p_cur is None else [-p_cur]
    if strict:
        if fai is None: cnf.add(pre + [ai])
        if fbi is None: cnf.add(pre + [-bi])
    else: cnf.add(pre + ([-bi] if fai == 0 else ([ai] if fbi == 1 else [ai, -bi])))


def _pair_amo(cnf: _CNF, x: list[list[int]], fixed: list[list[int | None]], M: int, u: int, v: int, bi: bool) -> list[int] | None:
    both_one = [c for c in range(M) if fixed[c][u] == 1 and fixed[c][v] == 1]
    if both_one:
        for c in range(M):
            if c != both_one[0] and fixed[c][u] != 0 and fixed[c][v] != 0: cnf.add([-x[c][u], -x[c][v]])
        return None
    plits: list[int] = []
    for c in range(M):
        fu, fv = fixed[c][u], fixed[c][v]
        if fu == 0 or fv == 0: continue
        if fu == 1: plits.append(x[c][v])
        elif fv == 1: plits.append(x[c][u])
        else:
            pv = cnf.new_var(); cnf.add([-x[c][u], -x[c][v], pv])
            if bi: cnf.add([-pv, x[c][u]]); cnf.add([-pv, x[c][v]])
            plits.append(pv)
    _add_amo(cnf, plits)
    return plits


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    N, w, d_min, M = int(instance["N"]), int(instance["w"]), int(instance["d_min"]), int(instance["M"])
    unsat = (1, [[1], [-1]], {"M": M, "N": N, "x": []})
    if M < 0 or N < 0 or w < 0 or w > N: return unsat
    if M == 0: return 1, [[1]], {"M": 0, "N": N, "x": []}
    i_max = w if (M == 1 or d_min <= 0) else (2 * w - d_min) // 2
    if M >= 2 and i_max < 0: return unsat
    if N == 0: return 1, [[1]], {"M": M, "N": 0, "x": [[] for _ in range(M)]}
    self_loops: set[int] = set()
    raw_edges: set[tuple[int, int]] = set()
    for pair in instance.get("forbid_pairs") or []:
        u, v = int(pair[0]), int(pair[1])
        if 0 <= u < N and 0 <= v < N:
            if u == v: self_loops.add(u)
            else: raw_edges.add((u, v) if u < v else (v, u))
    active_cols = [v for v in range(N) if v not in self_loops]
    active_set = set(active_cols)
    orig_edges = {(u, v) for u, v in raw_edges if u in active_set and v in active_set}
    orig_adj: dict[int, set[int]] = {v: set() for v in active_cols}
    for u, v in orig_edges: orig_adj[u].add(v); orig_adj[v].add(u)
    all_edges, cur_adj = set(orig_edges), {v: set(orig_adj[v]) for v in active_cols}
    U, pair_cap = [0] * N, {}
    if w > 0:
        alive, need_pair, passes, shrunk, loc_clqs = list(active_cols), True, 0, True, {}
        for v in alive: U[v] = M
        while alive:
            al_clq = _clique_cover(alive, cur_adj)
            clq_of = {v: cid for cid, clq in enumerate(al_clq) for v in clq}
            added_edge, has_e = False, any(cur_adj[v] for v in alive)
            if need_pair and passes < 6 and w >= 2 and 2 <= len(alive) <= 80 and has_e:
                passes, need_pair = passes + 1, False
                al_bit = {v: 1 << idx for idx, v in enumerate(alive)}
                al_all = (1 << len(alive)) - 1
                nbr_mask = {v: al_all ^ al_bit[v] ^ sum(al_bit[u] for u in cur_adj[v] if u in al_bit) for v in alive}
                clq_masks = [sum(al_bit[v] for v in clq) for clq in al_clq]
                for idx, u in enumerate(alive):
                    mu = nbr_mask[u]
                    for v in alive[idx + 1 :]:
                        if v not in cur_adj[u]:
                            cm = mu & nbr_mask[v]
                            svals = [(cm & m).bit_count() for m in clq_masks if cm & m]
                            if w >= 3 and len(svals) < w - 2:
                                cur_adj[u].add(v); cur_adj[v].add(u)
                                all_edges.add((u, v) if u < v else (v, u)); added_edge = True
                            elif i_max >= 2:
                                p_uv = min(U[u], U[v], _johnson_bound(cm.bit_count(), w - 2, i_max - 2, M))
                                if i_max == 2 and w >= 3: p_uv = _cap_ub(p_uv, svals, w - 2)
                                pair_cap[(u, v)] = pair_cap[(v, u)] = p_uv
            use_loc = w >= 2 and 2 <= len(alive) <= 60 and has_e
            if use_loc and (not loc_clqs or added_edge or shrunk):
                loc_clqs = {v: _clique_cover([u for u in alive if u != v and u not in cur_adj[v]], cur_adj) for v in alive}
            new_U = [0] * N
            for v in alive:
                nbrs = [u for u in alive if u != v and u not in cur_adj[v]]
                caps: dict[int, int] = {}
                for u in nbrs:
                    cid = clq_of[u]
                    caps[cid] = caps.get(cid, 0) + (1 if i_max == 1 else min(U[u], pair_cap.get((v, u), U[u])))
                if len(caps) >= w - 1:
                    ub = min(U[v], _johnson_bound(len(nbrs), w - 1, i_max - 1, M))
                    if w >= 2 and i_max >= 1: ub = _cap_ub(ub, list(caps.values()), w - 1)
                    if use_loc and ub > 0:
                        lclq = loc_clqs[v]
                        if len(lclq) < w - 1: ub = 0
                        elif i_max >= 1:
                            ub = _cap_ub(ub, [sum(1 if i_max == 1 else min(U[u], pair_cap.get((v, u), U[u])) for u in clq) for clq in lclq], w - 1)
                    new_U[v] = ub
            if new_U == U and not added_edge: break
            U = new_U
            new_alive = [v for v in alive if U[v] > 0]
            shrunk = len(new_alive) < len(alive)
            if added_edge or shrunk: need_pair = True
            alive, al_set = new_alive, set(new_alive)
            for v in alive: cur_adj[v] &= al_set
    pos_u_set = {v for v in active_cols if U[v] > 0}
    red_adj = {v: orig_adj[v] & pos_u_set for v in pos_u_set}
    ft_map: dict[frozenset[int], list[int]] = {}
    for v in sorted(pos_u_set): ft_map.setdefault(frozenset(red_adj[v]), []).append(v)
    false_twins = [c for c in ft_map.values() if len(c) >= 2]
    in_ft = {v for c in false_twins for v in c}
    tt_map: dict[frozenset[int], list[int]] = {}
    for v in sorted(pos_u_set):
        if v not in in_ft: tt_map.setdefault(frozenset(red_adj[v] | {v}), []).append(v)
    true_twins = [c for c in tt_map.values() if len(c) >= 2]
    tt_m: dict[tuple[int, frozenset[int]], list[list[int]]] = {}
    for c in true_twins: tt_m.setdefault((len(c), frozenset(red_adj[c[0]] - set(c))), []).append(c)
    ft_m: dict[tuple[int, frozenset[int]], list[list[int]]] = {}
    for c in false_twins: ft_m.setdefault((len(c), frozenset(red_adj[c[0]] | set(c))), []).append(c)
    tt_iso, ft_iso = [g for g in tt_m.values() if len(g) >= 2], [g for g in ft_m.values() if len(g) >= 2]
    iso_groups = tt_iso + ft_iso
    cls_min, grp_min = {v: v for v in pos_u_set}, {v: v for v in pos_u_set}
    for c in false_twins + true_twins:
        ub, cm = min(U[v] for v in c), min(c)
        for v in c: U[v], cls_min[v], grp_min[v] = ub, cm, cm
    for g in iso_groups:
        ub, gm = min(U[v] for c in g for v in c), min(min(c) for c in g)
        for c in g:
            for v in c: U[v], grp_min[v] = ub, gm
    pos_u_cols = sorted(pos_u_set, key=lambda v: (U[v], -len(red_adj[v]), grp_min[v], cls_min[v], v))
    pos_in_pi = {v: idx for idx, v in enumerate(pos_u_cols)}
    full_adj: dict[int, set[int]] = {v: set() for v in active_cols}
    for u, v in all_edges: full_adj[u].add(v); full_adj[v].add(u)
    cliques = _clique_cover(active_cols, full_adj) + [[v] for v in sorted(self_loops)]
    if len(cliques) < w:
        split_clq, rem_c = [], list(cliques)
        while rem_c and len(split_clq) + len(rem_c) < w: split_clq.extend([v] for v in rem_c.pop())
        cliques = split_clq + rem_c
    cnf = _CNF()
    x = [[cnf.new_var() for _ in range(N)] for _ in range(M)]
    fixed: list[list[int | None]] = [[None] * N for _ in range(M)]
    for v in range(N):
        if U[v] == 0:
            for c in range(M): fixed[c][v] = 0
    prefix_u = 0
    for v in pos_u_cols:
        prefix_u += U[v]
        for c in range(prefix_u, M): fixed[c][v] = 0
    for cls in true_twins:
        ocls = sorted(cls, key=lambda v: pos_in_pi[v])
        for t in range(1, len(ocls)):
            for c in range(min(t, M)): fixed[c][ocls[t]] = 0
    for grp in ft_iso:
        ogrp = sorted(grp, key=lambda cls: min(pos_in_pi[v] for v in cls))
        for t in range(1, len(ogrp)):
            for v in ogrp[t]:
                for c in range(min(t, M)): fixed[c][v] = 0
    is_empty = bool(pos_u_cols) and not any(full_adj[v] & pos_u_set for v in pos_u_cols)
    if w > 0 and pos_u_cols:
        if is_empty and len(pos_u_cols) >= w:
            for j, v in enumerate(pos_u_cols): fixed[0][v] = 1 if j < w else 0
            if M >= 2 and 0 <= i_max < w and 2 * w - i_max <= len(pos_u_cols):
                for j in range(i_max, w): fixed[1][pos_u_cols[j]] = 0
                for j in range(w, 2 * w - i_max): fixed[1][pos_u_cols[j]] = 1
                for j in range(2 * w, len(pos_u_cols)): fixed[1][pos_u_cols[j]] = 0
        elif len(tt_iso) == 1 and sum(len(c) for c in tt_iso[0]) == len(pos_u_cols) and len(tt_iso[0]) >= w:
            ogrp = sorted([sorted(c, key=lambda v: pos_in_pi[v]) for c in tt_iso[0]], key=lambda c: pos_in_pi[c[0]])
            for idx, cls in enumerate(ogrp):
                for j, v in enumerate(cls): fixed[0][v] = 1 if (idx < w and j == 0) else 0
        elif len(ft_iso) == 1 and sum(len(c) for c in ft_iso[0]) == len(pos_u_cols) and len(ft_iso[0][0]) >= w:
            ogrp = sorted([sorted(c, key=lambda v: pos_in_pi[v]) for c in ft_iso[0]], key=lambda c: pos_in_pi[c[0]])
            for idx, cls in enumerate(ogrp):
                for j, v in enumerate(cls): fixed[0][v] = 1 if (idx == 0 and j < w) else 0
    def _col_stats():
        cf = {v: [x[c][v] for c in range(M) if fixed[c][v] is None] for v in pos_u_cols}
        co = {v: [x[c][v] for c in range(M) if fixed[c][v] == 1] for v in pos_u_cols}
        ue = {v: min(U[v], len(co[v]) + len(cf[v])) for v in pos_u_cols}
        return cf, co, ue, sum(ue.values()) - M * w, all(len(co[v]) <= ue[v] for v in pos_u_cols)
    if 0 <= i_max < w and pos_u_cols:
        col_free, col_ones, u_eff, rem_slack, all_ok = _col_stats()
        v0 = pos_u_cols[0]
        lo_0 = u_eff[v0] - rem_slack if (all_ok and rem_slack >= 0) else 0
        if lo_0 > 0:
            if is_empty and i_max == 1 and w >= 2 and 1 + lo_0 * (w - 1) <= len(pos_u_cols):
                for c in range(lo_0):
                    lo_j, hi_j = 1 + c * (w - 1), 1 + (c + 1) * (w - 1)
                    fixed[c][v0] = 1
                    for j in range(1, len(pos_u_cols)): fixed[c][pos_u_cols[j]] = 1 if lo_j <= j < hi_j else 0
                if rem_slack == 0 and lo_0 >= 2 and len(pos_u_cols) >= 2:
                    v1, k1 = pos_u_cols[1], u_eff[pos_u_cols[1]]
                    if lo_0 + k1 - 1 <= M:
                        for c in range(lo_0, lo_0 + k1 - 1):
                            fixed[c][v1] = 1
                            for j in range(2, w): fixed[c][pos_u_cols[j]] = 0
                        for c in range(lo_0 + k1 - 1, M): fixed[c][v1] = 0
            else:
                for c in range(lo_0):
                    if fixed[c][v0] is None: fixed[c][v0] = 1
                    for u in full_adj[v0]:
                        if fixed[c][u] is None: fixed[c][u] = 0
                if rem_slack == 0:
                    p_row, clq_p = lo_0, [v0]
                    for vt in pos_u_cols[1:]:
                        kt = u_eff[vt]
                        if p_row + kt > M or not all(vt in full_adj[pv] for pv in clq_p) or any(fixed[c][vt] == 0 for c in range(p_row, p_row + kt)): break
                        for c in range(p_row, p_row + kt):
                            if fixed[c][vt] is None: fixed[c][vt] = 1
                            for u in full_adj[vt]:
                                if fixed[c][u] is None: fixed[c][u] = 0
                        for c in range(p_row + kt, M):
                            if fixed[c][vt] is None: fixed[c][vt] = 0
                        p_row += kt; clq_p.append(vt)
            col_free, col_ones, u_eff, rem_slack, all_ok = _col_stats()
    for c in range(M):
        for v in range(N):
            if fixed[c][v] is not None: cnf.add([x[c][v] if fixed[c][v] == 1 else -x[c][v]])
    clq_id = {v: cid for cid, clq in enumerate(cliques) for v in clq}
    cross_edges = [(u, v) for u, v in sorted(all_edges) if clq_id[u] != clq_id[v]]
    for c in range(M):
        q_lits, all_q, ones_lits = [], [], []
        for clq in cliques:
            f_ones = [v for v in clq if fixed[c][v] == 1]
            if f_ones:
                if len(f_ones) >= 2: _add_amo(cnf, [x[c][v] for v in f_ones])
                ones_lits.extend(x[c][v] for v in f_ones)
                for v in clq:
                    if fixed[c][v] is None: cnf.add([-x[c][v]])
                continue
            avail = [x[c][v] for v in clq if fixed[c][v] != 0]
            if not avail: all_q.append(x[c][clq[0]])
            elif len(avail) == 1: q_lits.append(avail[0]); all_q.append(avail[0])
            else:
                _add_amo(cnf, avail); q = cnf.new_var()
                for lit in avail: cnf.add([-lit, q])
                cnf.add([-q] + avail); q_lits.append(q); all_q.append(q)
        for u, v in cross_edges:
            if fixed[c][u] != 0 and fixed[c][v] != 0: cnf.add([-x[c][u], -x[c][v]])
        need = w - len(ones_lits)
        if need < 0: cnf.add([-lit for lit in ones_lits])
        else: _add_eq_k(cnf, q_lits if need <= len(q_lits) else all_q, need)
    if M >= 2 and 0 <= i_max < w and pos_u_cols:
        if i_max == 0:
            for v in pos_u_cols: _add_amo(cnf, [x[c][v] for c in range(M) if fixed[c][v] != 0])
        else:
            pos_cliques = [s for clq in cliques if (s := [v for v in clq if v in pos_u_set])]
            allowed_pairs, tight_verts, need_exact, use_col_pair, pair_slack = [], set(), False, False, -1
            if i_max == 1:
                allowed_pairs = [(u, v) for idx, u in enumerate(pos_u_cols) for v in pos_u_cols[idx + 1 :] if v not in full_adj[u]]
                pair_slack = len(allowed_pairs) - M * (w * (w - 1) // 2)
                if w >= 2 and all_ok and rem_slack == 0:
                    tight_verts = {u for u in pos_u_cols if len(pos_u_cols) - 1 - len(full_adj[u] & pos_u_set) == u_eff[u] * (w - 1)}
                need_exact = w >= 2 and ((pair_slack == 0 and len(allowed_pairs) * M <= 40000) or (1 <= pair_slack <= 10 and len(allowed_pairs) <= 240))
                use_col_pair = need_exact or (bool(tight_verts) and len(allowed_pairs) * M <= 40000) or len(allowed_pairs) * M <= (M * (M - 1) // 2) * len(pos_cliques)
            if use_col_pair:
                pair_deficits: list[int] = []
                for u, v in allowed_pairs:
                    must_cov = (need_exact and pair_slack == 0) or (u in tight_verts or v in tight_verts)
                    plits = _pair_amo(cnf, x, fixed, M, u, v, need_exact or must_cov)
                    if plits is None or not (need_exact or must_cov): continue
                    z_lits = [x[c][u] if fixed[c][u] == 0 else x[c][v] for c in range(M)]
                    if must_cov: cnf.add(plits if plits else z_lits)
                    elif not plits: cov = cnf.new_var(); cnf.add([-cov] + z_lits); pair_deficits.append(-cov)
                    elif len(plits) == 1: pair_deficits.append(-plits[0])
                    else:
                        cov = cnf.new_var()
                        for pl in plits: cnf.add([-pl, cov])
                        cnf.add([-cov] + plits); pair_deficits.append(-cov)
                if need_exact and pair_slack > 0: _add_tot_amk(cnf, pair_deficits, pair_slack)
            else:
                for a in range(M):
                    for b in range(a + 1, M):
                        common_lits, clq_act = [], []
                        for clq in pos_cliques:
                            avs, hit = [], False
                            for v in clq:
                                fa, fb = fixed[a][v], fixed[b][v]
                                if fa == 0 or fb == 0: continue
                                if fa == 1 and fb == 1: common_lits.append(x[a][v]); hit = True; break
                                avs.append(v)
                            if not hit and avs: clq_act.append(avs)
                        rem = i_max - len(common_lits)
                        if rem < 0: cnf.add([-lit for lit in common_lits])
                        elif rem == 0:
                            for avs in clq_act:
                                for v in avs:
                                    fa, fb = fixed[a][v], fixed[b][v]
                                    cnf.add([-x[b][v]] if fa == 1 else ([-x[a][v]] if fb == 1 else [-x[a][v], -x[b][v]]))
                        else:
                            ylits: list[int] = []
                            for avs in clq_act:
                                if len(avs) == 1:
                                    v = avs[0]; fa, fb = fixed[a][v], fixed[b][v]
                                    if fa == 1: ylits.append(x[b][v])
                                    elif fb == 1: ylits.append(x[a][v])
                                    else: yv = cnf.new_var(); cnf.add([-x[a][v], -x[b][v], yv]); ylits.append(yv)
                                else:
                                    yv = cnf.new_var()
                                    for v in avs:
                                        fa, fb = fixed[a][v], fixed[b][v]
                                        cnf.add(([-x[b][v]] if fa == 1 else ([-x[a][v]] if fb == 1 else [-x[a][v], -x[b][v]])) + [yv])
                                    ylits.append(yv)
                            _add_tot_amk(cnf, ylits, rem)
                if i_max >= 2 and pair_cap:
                    unit_pairs = [(u, v) for idx, u in enumerate(pos_u_cols) for v in pos_u_cols[idx + 1 :] if v not in full_adj[u] and pair_cap.get((u, v)) == 1]
                    if unit_pairs and len(unit_pairs) * M <= 8000:
                        for u, v in unit_pairs: _pair_amo(cnf, x, fixed, M, u, v, False)
    if 0 <= i_max < w and pos_u_cols:
        slack = sum(U) - M * w
        if i_max == 0:
            if all_ok and 0 <= rem_slack <= 8 and len(pos_u_cols) <= 150:
                if rem_slack == 0:
                    for v in pos_u_cols:
                        if u_eff[v] == 1 and not col_ones[v]: cnf.add(col_free[v])
                else:
                    deficits = []
                    for v in pos_u_cols:
                        if u_eff[v] == 1 and not col_ones[v]:
                            col = col_free[v]
                            if len(col) == 1: deficits.append(-col[0])
                            else:
                                uv = cnf.new_var()
                                for lit in col: cnf.add([-lit, uv])
                                cnf.add([-uv] + col); deficits.append(-uv)
                    if rem_slack <= len(deficits): _add_eq_k(cnf, deficits, rem_slack)
        elif all_ok and 0 <= rem_slack <= 8 and sum(min(u_eff[v] - len(col_ones[v]), rem_slack) for v in pos_u_cols) <= 150:
            deficits = []
            for v in pos_u_cols:
                hi_v = u_eff[v] - len(col_ones[v]); lo_v = max(0, hi_v - rem_slack)
                if lo_v == hi_v: _add_eq_k(cnf, col_free[v], hi_v)
                else: deficits.extend(-o for o in _add_range_counter(cnf, col_free[v], lo_v, hi_v))
            if 0 < rem_slack <= len(deficits): _add_eq_k(cnf, deficits, rem_slack)
        elif rem_slack < 0 and 0 <= slack <= 8 and sum(min(U[v], slack) for v in pos_u_cols) <= 150:
            deficits = []
            for v in pos_u_cols:
                deficits.extend(-o for o in _add_range_counter(cnf, [x[c][v] for c in range(M)], max(0, U[v] - slack), U[v]))
            if 0 < slack <= len(deficits): _add_eq_k(cnf, deficits, slack)
        else:
            for v in pos_u_cols:
                if U[v] < M:
                    rem = U[v] - len(col_ones[v])
                    if rem < 0: cnf.add([-lit for lit in col_ones[v]])
                    else: _add_tot_amk(cnf, col_free[v], rem)
                if all_ok and rem_slack >= 0:
                    lo_v = u_eff[v] - rem_slack - len(col_ones[v])
                    if lo_v > 0: _add_tot_amk(cnf, [-lit for lit in col_free[v]], len(col_free[v]) - lo_v)
        if rem_slack < 0 and not (i_max >= 1 and 0 <= slack <= 8 and sum(min(U[v], slack) for v in pos_u_cols) <= 150):
            v0 = min(pos_u_cols, key=lambda v: u_eff[v])
            if u_eff[v0] == 0: cnf.add([x[c][v0] for c in range(M)])
            elif u_eff[v0] < M:
                out = _tot_sum(cnf, [x[c][v0] for c in range(M)], u_eff[v0] + 1)
                cnf.add([-out[u_eff[v0]]]); cnf.add([out[u_eff[v0]]])
    if M >= 2 and pos_u_cols:
        strict, t, l_act = i_max < w, w - i_max, len(pos_u_cols)
        row_cols = pos_u_cols[: l_act - 2 * t + 1] if (strict and l_act >= 2 * t) else pos_u_cols
        for c in range(M - 1):
            _add_lex(cnf, [x[c][v] for v in row_cols], [x[c + 1][v] for v in row_cols],
                     [fixed[c][v] for v in row_cols], [fixed[c + 1][v] for v in row_cols], strict)
    for cls in false_twins + true_twins:
        ocls = sorted(cls, key=lambda v: pos_in_pi[v])
        for idx in range(len(ocls) - 1):
            u, v = ocls[idx], ocls[idx + 1]
            _add_lex(cnf, [x[r][u] for r in range(M)], [x[r][v] for r in range(M)],
                     [fixed[r][u] for r in range(M)], [fixed[r][v] for r in range(M)], False)
    for grp in iso_groups:
        ogrp = sorted([sorted(cls, key=lambda v: pos_in_pi[v]) for cls in grp], key=lambda cls: pos_in_pi[cls[0]])
        for idx in range(len(ogrp) - 1):
            c1, c2 = ogrp[idx], ogrp[idx + 1]
            _add_lex(cnf, [x[r][v] for r in range(M) for v in c1], [x[r][v] for r in range(M) for v in c2],
                     [fixed[r][v] for r in range(M) for v in c1], [fixed[r][v] for r in range(M) for v in c2], False)
    return cnf.nvars, cnf.clauses, {"M": M, "N": N, "x": x}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    pos = {lit for lit in model_lits if lit > 0}
    return {"codewords": [[1 if var in pos else 0 for var in row] for row in meta["x"]]}
