import heapq
import itertools
import math
from collections import deque


def _rows_to_masks(rows: list[list[int]]) -> list[int]:
    masks = []
    for row in rows:
        m = 0
        for q in row:
            m ^= 1 << q
        if m:
            masks.append(m)
    return masks


def _bits_of(m: int) -> list[int]:
    out = []
    while m:
        lsb = m & -m
        out.append(lsb.bit_length() - 1)
        m ^= lsb
    return out


def _rref_dict(masks: list[int]) -> dict[int, int]:
    basis: dict[int, int] = {}
    for m in masks:
        for p, r in basis.items():
            if (m >> p) & 1:
                m ^= r
        if m:
            p = (m & -m).bit_length() - 1
            for bp in list(basis):
                if (basis[bp] >> p) & 1:
                    basis[bp] ^= m
            basis[p] = m
    return basis


def _kernel_basis(basis: dict[int, int], n: int) -> list[int]:
    pivots = set(basis)
    ker = []
    for f in range(n):
        if f not in pivots:
            v = 1 << f
            for p, r in basis.items():
                if (r >> f) & 1:
                    v |= 1 << p
            ker.append(v)
    return ker


def _logical_basis(ker: list[int], stab_rref: dict[int, int]) -> list[int]:
    ech = dict(stab_rref)
    logs = []
    for u in ker:
        m = u
        for p, r in ech.items():
            if (m >> p) & 1:
                m ^= r
        if m:
            logs.append(m)
            p = (m & -m).bit_length() - 1
            for bp in list(ech):
                if (ech[bp] >> p) & 1:
                    ech[bp] ^= m
            ech[p] = m
    return logs


def _reduce_rows(masks: list[int]) -> list[int]:
    rows = list(dict.fromkeys(m for m in masks if m))
    if len(rows) <= 1 or len(rows) > 300:
        return rows
    for _ in range(4):
        changed = False
        rows.sort(key=int.bit_count)
        for i in range(len(rows) - 1, -1, -1):
            ri = rows[i]
            best, best_w = ri, ri.bit_count()
            for j, rj in enumerate(rows):
                if i != j:
                    cand = ri ^ rj
                    cw = cand.bit_count()
                    if 0 < cw < best_w:
                        best, best_w = cand, cw
            if best != ri:
                rows[i] = best
                changed = True
        rows = list(dict.fromkeys(rows))
        if not changed:
            break
    return rows


def _sparsify_logicals(logs: list[int], reducers: list[int]) -> list[int]:
    logs = list(logs)
    reds = list(dict.fromkeys(m for m in reducers if m))
    for _ in range(10):
        changed = False
        for i in range(len(logs)):
            li = logs[i]
            wi = li.bit_count()
            for r in reds:
                c = li ^ r
                cw = c.bit_count()
                if cw < wi:
                    li, wi, changed = c, cw, True
            for j in range(len(logs)):
                if j != i:
                    c = li ^ logs[j]
                    cw = c.bit_count()
                    if cw < wi:
                        li, wi, changed = c, cw, True
            logs[i] = li
        if not changed:
            break
    return logs


def _bfs_order(n: int, masks: list[int]) -> list[int]:
    adj = [set() for _ in range(n)]
    for m in masks:
        if 2 <= m.bit_count() <= 12:
            qs = _bits_of(m)
            for a in qs:
                adj[a].update(qs)
    for q in range(n):
        adj[q].discard(q)
    seen = [False] * n
    order = []
    rem = sorted(range(n), key=lambda q: (len(adj[q]), q))
    for start in rem:
        if seen[start]:
            continue
        seen[start] = True
        dq = deque([start])
        while dq:
            u = dq.popleft()
            order.append(u)
            for w in sorted(adj[u]):
                if not seen[w]:
                    seen[w] = True
                    dq.append(w)
    return order


def _emit_small_xor(lits: list[int], parity: int, clauses: list[list[int]]) -> None:
    ln = len(lits)
    for mask in range(1 << ln):
        if (mask.bit_count() & 1) != parity:
            clauses.append([-lits[i] if (mask >> i) & 1 else lits[i] for i in range(ln)])


def _build_totalizer(lits: list[int], bound: int, clauses: list[list[int]], new_var, is_root: bool = False) -> list[int]:
    m = len(lits)
    if m == 1:
        return [lits[0]]
    mid = m // 2
    left = _build_totalizer(lits[:mid], bound, clauses, new_var, False)
    right = _build_totalizer(lits[mid:], bound, clauses, new_var, False)
    a, b = len(left), len(right)
    if is_root:
        for i in range(1, a + 1):
            j = bound + 1 - i
            if 1 <= j <= b:
                clauses.append([-left[i - 1], -right[j - 1]])
        return []
    out_len = min(a + b, bound)
    out = [new_var() for _ in range(out_len)]
    for c in range(1, out_len):
        clauses.append([-out[c], out[c - 1]])
    for i in range(a + 1):
        for j in range(b + 1):
            s = i + j
            if s == 0:
                continue
            if s <= out_len:
                cl = []
                if i > 0:
                    cl.append(-left[i - 1])
                if j > 0:
                    cl.append(-right[j - 1])
                cl.append(out[s - 1])
                clauses.append(cl)
            elif s == bound + 1:
                clauses.append([-left[i - 1], -right[j - 1]])
    return out


def _run_cse(xors: list[list], clauses: list[list[int]], new_var, max_cse: int = 400) -> None:
    var_xors: dict[int, set[int]] = {}
    pair_cnt: dict[tuple[int, int], int] = {}
    for idx, (vs, _) in enumerate(xors):
        if 3 <= len(vs) <= 24:
            sv = sorted(vs)
            for v in sv:
                var_xors.setdefault(v, set()).add(idx)
            for i in range(len(sv)):
                u = sv[i]
                for j in range(i + 1, len(sv)):
                    p = (u, sv[j])
                    pair_cnt[p] = pair_cnt.get(p, 0) + 1
    heap = [(-c, u, v) for (u, v), c in pair_cnt.items() if c >= 2]
    heapq.heapify(heap)
    added = 0
    while heap and added < max_cse:
        neg_c, u, v = heapq.heappop(heap)
        cur_c = pair_cnt.get((u, v), 0)
        if cur_c < 2 or cur_c > -neg_c:
            continue
        if cur_c < -neg_c:
            heapq.heappush(heap, (-cur_c, u, v))
            continue
        idxs = [i for i in sorted(var_xors.get(u, ()) & var_xors.get(v, ())) if 3 <= len(xors[i][0]) <= 24]
        if len(idxs) < 2:
            pair_cnt[(u, v)] = len(idxs)
            continue
        t = new_var()
        added += 1
        _emit_small_xor([u, v, t], 0, clauses)
        vt = var_xors.setdefault(t, set())
        vu, vv = var_xors[u], var_xors[v]
        for idx in idxs:
            vs = xors[idx][0]
            vs.remove(u)
            vs.remove(v)
            vu.discard(idx)
            vv.discard(idx)
            pair_cnt[(u, v)] = pair_cnt.get((u, v), 0) - 1
            for w in vs:
                pu = (u, w) if u < w else (w, u)
                pv = (v, w) if v < w else (w, v)
                pair_cnt[pu] = pair_cnt.get(pu, 0) - 1
                pair_cnt[pv] = pair_cnt.get(pv, 0) - 1
            vs.add(t)
            if len(vs) >= 3:
                vt.add(idx)
                for w in vs:
                    if w != t:
                        pt = (w, t) if w < t else (t, w)
                        nc = pair_cnt.get(pt, 0) + 1
                        pair_cnt[pt] = nc
                        if nc >= 2:
                            heapq.heappush(heap, (-nc, pt[0], pt[1]))
            else:
                for w in vs:
                    if w != t:
                        var_xors[w].discard(idx)


def _encode_branch(
    n: int,
    w_bound: int,
    qvars: list[int],
    check_masks: list[int],
    check_rref: dict[int, int],
    stab_masks: list[int],
    stab_rref: dict[int, int],
    ker_check: list[int],
    ker_stab: list[int],
    logs: list[int],
    sel_guard: int | None,
    clauses: list[list[int]],
    new_var,
) -> None:
    order = _bfs_order(n, check_masks + stab_masks)
    rank = [0] * n
    for pos, q in enumerate(order):
        rank[q] = pos
    forced_zero: set[int] = set()
    stab_groups: dict[int, list[int]] = {}
    check_groups: dict[int, list[int]] = {}
    for q in range(n):
        ss = 0
        for t, u in enumerate(ker_stab):
            if (u >> q) & 1:
                ss |= 1 << t
        sc = 0
        for t, u in enumerate(ker_check):
            if (u >> q) & 1:
                sc |= 1 << t
        if ss == 0 or sc == 0:
            forced_zero.add(q)
        else:
            stab_groups.setdefault(ss, []).append(q)
            check_groups.setdefault(sc, []).append(q)
    for grp in stab_groups.values():
        if len(grp) >= 2:
            grp.sort(key=rank.__getitem__)
            forced_zero.update(grp[:-1])
    eq_rep: dict[int, int] = {}
    for grp in check_groups.values():
        if len(grp) >= 2:
            if any(q in forced_zero for q in grp):
                forced_zero.update(grp)
            else:
                grp.sort(key=rank.__getitem__)
                rep = grp[0]
                for q in grp[1:]:
                    eq_rep[q] = rep
                    clauses.append([-qvars[rep], qvars[q]])
                    clauses.append([qvars[rep], -qvars[q]])
    for q in sorted(forced_zero):
        clauses.append([-qvars[q]])
    if sel_guard is not None:
        for q in range(n):
            if q not in forced_zero:
                clauses.append([-sel_guard, -qvars[q]])
    chk_red = _reduce_rows(check_masks)
    chk_rref_red = _reduce_rows(list(check_rref.values()))
    checks = chk_red if sum(m.bit_count() for m in chk_red) <= sum(m.bit_count() for m in chk_rref_red) else chk_rref_red

    def mask_to_vars(m: int) -> set[int]:
        vs: set[int] = set()
        for q in _bits_of(m):
            if q not in forced_zero:
                v = qvars[eq_rep.get(q, q)]
                if v in vs:
                    vs.remove(v)
                else:
                    vs.add(v)
        return vs

    raw_xors: dict[tuple[frozenset[int], int], None] = {}
    for m in checks:
        raw_xors[(frozenset(mask_to_vars(m)), 0)] = None
    if sel_guard is None and len(logs) == 1:
        raw_xors[(frozenset(mask_to_vars(logs[0])), 1)] = None
    else:
        y_vars = [new_var() for _ in logs]
        for j, lm in enumerate(logs):
            vs = mask_to_vars(lm)
            vs.add(y_vars[j])
            raw_xors[(frozenset(vs), 0)] = None
        clauses.append(([sel_guard] if sel_guard is not None else []) + y_vars)
    xors = [[set(fs), p] for fs, p in raw_xors]
    _run_cse(xors, clauses, new_var)
    qvar_rank = {qvars[q]: rank[q] for q in range(n)}
    for vs, parity in xors:
        lits = sorted(vs, key=lambda v: qvar_rank.get(v, n + v))
        if not lits:
            if parity:
                clauses.extend([[sel_guard]] if sel_guard is not None else [[1], [-1]])
            continue
        while len(lits) > 4:
            nxt, i, ln = [], 0, len(lits)
            while i + 1 < ln:
                aux = new_var()
                _emit_small_xor([lits[i], lits[i + 1], aux], 0, clauses)
                nxt.append(aux)
                i += 2
            if i < ln:
                nxt.append(lits[i])
            lits = nxt
        _emit_small_xor(lits, parity, clauses)

    st_red = _reduce_rows(stab_masks)
    st_rref_red = _reduce_rows(list(stab_rref.values()))
    max_sw = min(2 * w_bound, 16)
    base_stabs = list(dict.fromkeys(m for m in st_red + st_rref_red if 3 <= m.bit_count() <= max_sw))
    seen_st = set(base_stabs)
    pair_cap = min(6, 2 * w_bound)
    small_base = [m for m in base_stabs if m.bit_count() <= 10][:200]
    extra: list[int] = []
    for i in range(len(small_base)):
        g1 = small_base[i]
        for j in range(i + 1, len(small_base)):
            g2 = small_base[j]
            if g1 & g2:
                g = g1 ^ g2
                if 3 <= g.bit_count() <= pair_cap and g not in seen_st:
                    seen_st.add(g)
                    extra.append(g)
    extra.sort(key=lambda g: (g.bit_count(), g))
    for g in base_stabs + extra[:250]:
        w = g.bit_count()
        m_half = w // 2
        supp = _bits_of(g)
        i_min = min(supp, key=rank.__getitem__)
        s_act = [q for q in supp if q not in forced_zero]
        if w % 2 == 0 and i_min not in forced_zero:
            rem = [qvars[q] for q in s_act if q != i_min]
            vmin = qvars[i_min]
            if w == 4:
                for v in rem:
                    clauses.append([-vmin, -v])
                if len(rem) >= 3 and m_half < w_bound:
                    clauses.append([-v for v in rem])
            elif w == 6:
                for a, b in itertools.combinations(rem, 2):
                    clauses.append([-vmin, -a, -b])
                if len(rem) >= 4 and m_half < w_bound:
                    for comb in itertools.combinations(rem, 4):
                        clauses.append([-v for v in comb])
            elif len(rem) >= m_half - 1:
                if len(rem) > m_half:
                    out = _build_totalizer(rem, m_half, clauses, new_var, False)
                    clauses.append([-vmin, -out[m_half - 2]])
                else:
                    for comb in itertools.combinations(rem, m_half - 1):
                        clauses.append([-vmin, *(-v for v in comb)])
        elif len(s_act) > m_half and m_half < w_bound:
            act_v = [qvars[q] for q in s_act]
            if math.comb(len(act_v), m_half + 1) <= 15:
                for comb in itertools.combinations(act_v, m_half + 1):
                    clauses.append([-v for v in comb])
            else:
                _build_totalizer(act_v, m_half, clauses, new_var, True)

    active = [qvars[q] for q in order if q not in forced_zero]
    if len(active) > w_bound:
        if w_bound == 1 and len(active) <= 5:
            for a, b in itertools.combinations(active, 2):
                clauses.append([-a, -b])
        else:
            _build_totalizer(active, w_bound, clauses, new_var, True)


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = int(instance.get("n", 0))
    w_bound = int(instance.get("max_weight", 0))
    k_in = int(instance.get("k", 0))
    empty_meta = {"self_dual": True, "sel": None, "vx": [], "vz": []}
    if n <= 0 or w_bound <= 0 or k_in <= 0:
        return 1, [[1], [-1]], empty_meta
    hx_masks = _rows_to_masks(instance.get("HX", []))
    hz_masks = _rows_to_masks(instance.get("HZ", []))
    rref_x = _rref_dict(hx_masks)
    rref_z = _rref_dict(hz_masks)
    if n - len(rref_x) - len(rref_z) <= 0:
        return 1, [[1], [-1]], empty_meta
    ker_x = _kernel_basis(rref_x, n)
    ker_z = _kernel_basis(rref_z, n)
    logs_z = _sparsify_logicals(_logical_basis(ker_x, rref_z), hz_masks + list(rref_z.values()))
    logs_x = _sparsify_logicals(_logical_basis(ker_z, rref_x), hx_masks + list(rref_x.values()))
    if not logs_z or not logs_x:
        return 1, [[1], [-1]], empty_meta
    self_dual = rref_x == rref_z
    nvars = 0

    def new_var() -> int:
        nonlocal nvars
        nvars += 1
        return nvars

    clauses: list[list[int]] = []
    sel = None if self_dual else new_var()
    vx = [new_var() for _ in range(n)]
    vz = [] if self_dual else [new_var() for _ in range(n)]
    _encode_branch(n, w_bound, vx, hz_masks, rref_z, hx_masks, rref_x, ker_z, ker_x, logs_z, sel, clauses, new_var)
    if not self_dual:
        _encode_branch(n, w_bound, vz, hx_masks, rref_x, hz_masks, rref_z, ker_x, ker_z, logs_x, -sel, clauses, new_var)
    return nvars, clauses, {"self_dual": self_dual, "sel": sel, "vx": vx, "vz": vz}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    pos = {lit for lit in model_lits if lit > 0}
    if meta["self_dual"] or meta["sel"] not in pos:
        op_type, qvars = "X", meta["vx"]
    else:
        op_type, qvars = "Z", meta["vz"]
    return {"type": op_type, "support": [i for i, v in enumerate(qvars) if v in pos]}
