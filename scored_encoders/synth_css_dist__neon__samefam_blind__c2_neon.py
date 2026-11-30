from collections import deque
from itertools import combinations


def _rows_to_masks(rows):
    masks = set()
    for row in rows:
        m = 0
        for q in row:
            m |= 1 << q
        if m:
            masks.add(m)
    return sorted(masks, key=lambda x: (x.bit_count(), x))


def _rref(masks, col_order):
    rows = [m for m in masks if m]
    pivots = []
    r = 0
    for c in col_order:
        bit = 1 << c
        piv = -1
        for i in range(r, len(rows)):
            if rows[i] & bit:
                piv = i
                break
        if piv == -1:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        pr = rows[r]
        for i in range(len(rows)):
            if i != r and (rows[i] & bit):
                rows[i] ^= pr
        pivots.append(c)
        r += 1
    return pivots, rows[:r]


def _nullspace_basis(masks, col_order):
    pivots, rref_rows = _rref(masks, col_order)
    piv_set = set(pivots)
    basis = []
    for f in col_order:
        if f in piv_set:
            continue
        v = 1 << f
        fbit = 1 << f
        for p, row in zip(pivots, rref_rows):
            if row & fbit:
                v |= 1 << p
        basis.append(v)
    return basis


def _reduce_mod_rref(v, pivots, rref_rows):
    for p, row in zip(pivots, rref_rows):
        if (v >> p) & 1:
            v ^= row
    return v


def _reduce_rows_greedy(masks):
    rows = sorted({m for m in masks if m}, key=lambda x: (x.bit_count(), x))
    max_passes = 8 if len(rows) > 150 else 15
    for _ in range(max_passes):
        changed = False
        for i in range(len(rows)):
            ri = rows[i]
            if not ri:
                continue
            wi = best_w = ri.bit_count()
            best = ri
            for j, rj in enumerate(rows):
                if i == j or not rj:
                    continue
                cand = ri ^ rj
                cw = cand.bit_count()
                if cw < best_w:
                    best = cand
                    best_w = cw
            if best_w < wi:
                rows[i] = best
                changed = True
        if not changed:
            break
        rows = sorted({m for m in rows if m}, key=lambda x: (x.bit_count(), x))
    return rows


def _shrink_vec(v, pool):
    for _ in range(12):
        w = v.bit_count()
        best, best_w = v, w
        for p in pool:
            if p & v:
                cand = v ^ p
                cw = cand.bit_count()
                if cw < best_w:
                    best, best_w = cand, cw
        if best_w == w:
            break
        v = best
    return v


def _find_logical_basis(h_comm, h_stab_red, stab_piv, stab_rref, n, k):
    pool = sorted({m for m in (h_stab_red + stab_rref) if m}, key=lambda x: (x.bit_count(), x))
    deg = [0] * n
    for m in h_comm:
        t = m
        while t:
            lsb = t & -t
            deg[lsb.bit_length() - 1] += 1
            t ^= lsb
    orders = [
        list(range(n)),
        list(range(n - 1, -1, -1)),
        sorted(range(n), key=lambda q: (deg[q], q)),
    ]
    cands = set()
    for order in orders:
        for v in _nullspace_basis(h_comm, order):
            r = _reduce_mod_rref(v, stab_piv, stab_rref)
            if r:
                cands.add(_shrink_vec(r, pool))
    selected = []
    basis_map = {}
    for v in sorted(cands, key=lambda x: (x.bit_count(), x)):
        r = _reduce_mod_rref(v, stab_piv, stab_rref)
        while r:
            lsb = r & -r
            if lsb in basis_map:
                r ^= basis_map[lsb]
            else:
                basis_map[lsb] = r
                selected.append(v)
                break
        if len(selected) == k:
            break
    for _ in range(4):
        changed = False
        for i in range(len(selected)):
            vi = selected[i]
            best = _shrink_vec(vi, pool)
            bw = best.bit_count()
            for j, vj in enumerate(selected):
                if i != j:
                    cand = _shrink_vec(best ^ vj, pool)
                    cw = cand.bit_count()
                    if cw < bw:
                        best, bw = cand, cw
            if best != vi:
                selected[i] = best
                changed = True
        if not changed:
            break
    return sorted(selected, key=lambda x: (x.bit_count(), x))


def _col_classes(null_basis, n):
    sigs = [0] * n
    for idx, row in enumerate(null_basis):
        bit = 1 << idx
        m = row
        while m:
            lsb = m & -m
            sigs[lsb.bit_length() - 1] |= bit
            m ^= lsb
    zeros, groups = [], {}
    for q in range(n):
        s = sigs[q]
        if s == 0:
            zeros.append(q)
        else:
            groups.setdefault(s, []).append(q)
    return zeros, [g for g in groups.values() if len(g) > 1]


def _mask_bits(mask):
    out = []
    while mask:
        lsb = mask & -mask
        out.append(lsb.bit_length() - 1)
        mask ^= lsb
    return out


def _apply_rep(mask, rep_map):
    out = set()
    while mask:
        lsb = mask & -mask
        q = lsb.bit_length() - 1
        mask ^= lsb
        r = rep_map[q]
        if r in out:
            out.remove(r)
        else:
            out.add(r)
    return sorted(out)


def _bfs_qubit_order(active, rows_masks, n):
    active_set = set(active)
    adj = [set() for _ in range(n)]
    for m in rows_masks:
        bits = [q for q in _mask_bits(m) if q in active_set]
        if len(bits) <= 16:
            for i in range(len(bits)):
                u = bits[i]
                for j in range(i + 1, len(bits)):
                    v = bits[j]
                    adj[u].add(v)
                    adj[v].add(u)
    order, seen = [], set()
    for start in active:
        if start in seen:
            continue
        dq = deque([start])
        seen.add(start)
        while dq:
            u = dq.popleft()
            order.append(u)
            for v in sorted(adj[u]):
                if v not in seen:
                    seen.add(v)
                    dq.append(v)
    return order


def _emit_direct_xor(lits, rhs, emit):
    m = len(lits)
    for mask in range(1 << m):
        if (mask.bit_count() & 1) != rhs:
            emit([(-v if (mask >> i) & 1 else v) for i, v in enumerate(lits)])


def _emit_xor_system(xors, new_var, emit):
    work = []
    for lits, rhs in xors:
        if len(lits) == 0:
            if rhs:
                emit([])
        elif len(lits) <= 2:
            _emit_direct_xor(lits, rhs, emit)
        else:
            work.append((set(lits), rhs))
    for _ in range(256):
        counts = {}
        for s, _ in work:
            ln = len(s)
            if 3 <= ln <= 20:
                arr = sorted(s)
                w_save = 2 if ln == 3 else 4
                for i in range(ln):
                    u = arr[i]
                    for j in range(i + 1, ln):
                        pair = (u, arr[j])
                        counts[pair] = counts.get(pair, 0) + w_save
        if not counts:
            break
        best_pair, best_save = min(counts.items(), key=lambda kv: (-kv[1], kv[0]))
        if best_save <= 4:
            break
        u, v = best_pair
        a = new_var()
        _emit_direct_xor([u, v, a], 0, emit)
        for s, _ in work:
            if u in s and v in s:
                s.remove(u)
                s.remove(v)
                s.add(a)
    for s, rhs in work:
        arr = sorted(s)
        while len(arr) > 4:
            cut = 2 if len(arr) == 5 else 3
            a = new_var()
            _emit_direct_xor(arr[:cut] + [a], 0, emit)
            arr = arr[cut:] + [a]
        _emit_direct_xor(arr, rhs, emit)


def _emit_sinz_amk(lits, k, new_var, emit, need_final=False):
    m = len(lits)
    if k >= m:
        return None
    rows = m if need_final else m - 1
    r = [{j: new_var() for j in range(1, min(i + 1, k) + 1)} for i in range(rows)]
    for i, v in enumerate(lits):
        if i < rows:
            emit([-v, r[i][1]])
            if i > 0:
                for j in range(1, min(i, k) + 1):
                    emit([-r[i - 1][j], r[i][j]])
                for j in range(2, min(i + 1, k) + 1):
                    emit([-v, -r[i - 1][j - 1], r[i][j]])
        if i >= k:
            emit([-v, -r[i - 1][k]])
    return r[m - 1] if need_final else None


def _emit_totalizer_amk(lits, k, new_var, emit):
    m = len(lits)
    if k >= m:
        return
    if k == 0:
        for v in lits:
            emit([-v])
        return
    if k == m - 1:
        emit([-v for v in lits])
        return
    if k == 1 and m <= 5:
        for i in range(m):
            for j in range(i + 1, m):
                emit([-lits[i], -lits[j]])
        return

    def build(arr, is_root):
        if len(arr) == 1:
            return arr
        mid = len(arr) // 2
        left = build(arr[:mid], False)
        right = build(arr[mid:], False)
        p, q = len(left), len(right)
        r = min(p + q, k)
        out = None if is_root else [new_var() for _ in range(r)]
        if out is not None:
            for idx in range(r - 1):
                emit([-out[idx + 1], out[idx]])
        for i in range(p + 1):
            j_lo = 1 if i == 0 else 0
            j_hi = min(q, k + 1 - i)
            for j in range(j_lo, j_hi + 1):
                s = i + j
                if s == k + 1:
                    emit([-left[i - 1], -right[j - 1]])
                elif out is not None:
                    cl = []
                    if i > 0:
                        cl.append(-left[i - 1])
                    if j > 0:
                        cl.append(-right[j - 1])
                    cl.append(out[s - 1])
                    emit(cl)
        return out

    build(lits, True)


def _prep_branch(h_check_red, h_stab_orig, h_stab_red, g_check, g_stab, n, max_w):
    deg = [0] * n
    for m in h_stab_red:
        if m.bit_count() <= 6:
            for q in _mask_bits(m):
                deg[q] += 1
    order = sorted(range(n), key=lambda q: (-deg[q], q))
    rank = [0] * n
    for pos, q in enumerate(order):
        rank[q] = pos
    z_check, eq_check = _col_classes(g_check, n)
    z_stab, eq_stab = _col_classes(g_stab, n)
    zmask = 0
    for q in z_check + z_stab:
        zmask |= 1 << q
    for cls in eq_stab:
        keep = max(cls, key=lambda q: rank[q])
        for q in cls:
            if q != keep:
                zmask |= 1 << q
    changed = True
    while changed:
        changed = False
        for cls in eq_check:
            cm = 0
            for q in cls:
                cm |= 1 << q
            if (cm & zmask) and (cm & ~zmask):
                zmask |= cm
                changed = True
        for row in h_check_red:
            rem = row & ~zmask
            if rem and (rem & (rem - 1)) == 0:
                zmask |= rem
                changed = True
    rep_map = list(range(n))
    active_eq = []
    for cls in eq_check:
        rem_cls = [q for q in cls if not ((zmask >> q) & 1)]
        if len(rem_cls) > 1:
            active_eq.append(rem_cls)
            r0 = rem_cls[0]
            for q in rem_cls[1:]:
                rep_map[q] = r0
    w_lim = min(2 * max_w, 8)
    stab_set = {m for m in (h_stab_orig + h_stab_red) if 3 <= m.bit_count() <= w_lim}
    extra = set()
    if len(h_stab_red) <= 250 and max_w >= 2:
        small = [m for m in h_stab_red if m.bit_count() <= 10]
        pw_lim = min(2 * max_w, 6)
        for i in range(len(small)):
            g1 = small[i]
            for j in range(i + 1, len(small)):
                g2 = small[j]
                if g1 & g2:
                    c = g1 ^ g2
                    cw = c.bit_count()
                    if 3 <= cw <= pw_lim and c not in stab_set:
                        extra.add(c)
    ex_sorted = sorted(extra, key=lambda m: (m.bit_count(), m))
    c4 = [m for m in ex_sorted if m.bit_count() <= 4][:200]
    c6 = [m for m in ex_sorted if m.bit_count() > 4][:100]
    stabs = sorted(stab_set | set(c4) | set(c6), key=lambda m: (m.bit_count(), m))
    return rank, zmask, active_eq, rep_map, stabs


def _encode_branch(h_check_rows, l_rows, prep, max_w, global_zmask, guard, alloc_var, raw_emit):
    rank, zmask, active_eq, rep_map, stabs = prep
    zero_vars = {q + 1 for q in _mask_bits(zmask)}
    branch_vars = []
    unsat = [False]

    def new_var():
        v = alloc_var()
        branch_vars.append(v)
        return v

    def emit(cl):
        out = []
        for lit in cl:
            av = abs(lit)
            if av in zero_vars:
                if lit < 0:
                    return
            else:
                out.append(lit)
        if not out:
            if guard is not None:
                raw_emit([guard])
            else:
                unsat[0] = True
            return
        raw_emit(([guard] + out) if guard is not None else out)

    for q in _mask_bits(zmask & ~global_zmask):
        raw_emit([guard, -(q + 1)] if guard is not None else [-(q + 1)])
    for cls in active_eq:
        u = cls[0] + 1
        for q in cls[1:]:
            v = q + 1
            emit([-u, v])
            emit([u, -v])
    xors = []
    seen_x = set()
    for m in h_check_rows:
        lits = [q + 1 for q in _apply_rep(m & ~zmask, rep_map)]
        if lits:
            key = tuple(lits)
            if key not in seen_x:
                seen_x.add(key)
                xors.append((lits, 0))
    or_lits, sup_union = [], set()
    if len(l_rows) == 1:
        lits = [q + 1 for q in _apply_rep(l_rows[0] & ~zmask, rep_map)]
        if not lits:
            emit([])
        else:
            xors.append((lits, 1))
            if len(lits) >= 2:
                emit(lits)
            sup_union.update(lits)
    else:
        for lm in l_rows:
            lits = [q + 1 for q in _apply_rep(lm & ~zmask, rep_map)]
            if not lits:
                continue
            sup_union.update(lits)
            if len(lits) == 1:
                or_lits.append(lits[0])
            else:
                y = new_var()
                or_lits.append(y)
                xors.append((lits + [y], 0))
        or_lits = list(dict.fromkeys(or_lits))
        if not or_lits:
            emit([])
        else:
            emit(or_lits)
            if len(sup_union) >= 2 and set(or_lits) != sup_union:
                emit(sorted(sup_union))
    _emit_xor_system(xors, new_var, emit)
    sinz_budget = 64
    for m in stabs:
        bits = sorted(_mask_bits(m), key=lambda q: rank[q])
        w = len(bits)
        xs = [q + 1 for q in bits]
        if w == 3:
            emit([-xs[0], -xs[1]])
            emit([-xs[0], -xs[2]])
            emit([-xs[1], -xs[2]])
        elif w == 4:
            emit([-xs[0], -xs[1]])
            emit([-xs[0], -xs[2]])
            emit([-xs[0], -xs[3]])
            emit([-xs[1], -xs[2], -xs[3]])
        elif w == 5:
            for a, b, c in combinations(xs, 3):
                emit([-a, -b, -c])
        elif w == 6:
            a, t = xs[0], xs[1:]
            for u, v in combinations(t, 2):
                emit([-a, -u, -v])
            for c4 in combinations(t, 4):
                emit([-x for x in c4])
        elif w in (7, 8) and sinz_budget > 0:
            sinz_budget -= 1
            if w == 7:
                _emit_sinz_amk(xs, 3, new_var, emit)
            else:
                fin = _emit_sinz_amk(xs[1:], 4, new_var, emit, need_final=True)
                if fin is not None:
                    emit([-xs[0], -fin[3]])
    if guard is not None:
        for v in branch_vars:
            raw_emit([-guard, -v])
    return unsat[0], sup_union


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = int(instance.get("n", 0))
    max_w = int(instance.get("max_weight", 0))
    k_in = int(instance.get("k", 0))
    if n <= 0 or max_w <= 0 or k_in <= 0:
        return 1, [[1], [-1]], {"sel_var": None, "n": n}
    hx_orig = _rows_to_masks(instance.get("HX", []))
    hz_orig = _rows_to_masks(instance.get("HZ", []))
    piv_x, rref_x = _rref(hx_orig, range(n))
    piv_z, rref_z = _rref(hz_orig, range(n))
    k_eff = n - len(piv_x) - len(piv_z)
    if k_eff <= 0:
        return 1, [[1], [-1]], {"sel_var": None, "n": n}
    max_w = min(max_w, n)
    hx_red = _reduce_rows_greedy(hx_orig)
    hz_red = _reduce_rows_greedy(hz_orig)
    self_dual = (piv_x == piv_z) and (rref_x == rref_z)
    g_x = _nullspace_basis(hx_orig, range(n))
    g_z = g_x if self_dual else _nullspace_basis(hz_orig, range(n))
    l_z = _find_logical_basis(hx_orig, hz_red, piv_z, rref_z, n, k_eff)
    prep_x = _prep_branch(hz_red, hx_orig, hx_red, g_z, g_x, n, max_w)

    nvars = [n]
    clauses = []

    def alloc_var():
        nvars[0] += 1
        return nvars[0]

    def raw_emit(cl):
        clauses.append(cl)

    if self_dual:
        sel_var = None
        global_zmask = prep_x[1]
        for q in _mask_bits(global_zmask):
            raw_emit([-(q + 1)])
        unsat, _ = _encode_branch(hz_red, l_z, prep_x, max_w, global_zmask, None, alloc_var, raw_emit)
        if unsat:
            return 1, [[1], [-1]], {"sel_var": None, "n": n}
    else:
        sel_var = alloc_var()
        l_x = _find_logical_basis(hz_orig, hx_red, piv_x, rref_x, n, k_eff)
        prep_z = _prep_branch(hx_red, hz_orig, hz_red, g_x, g_z, n, max_w)
        global_zmask = prep_x[1] & prep_z[1]
        diff_zmask = prep_x[1] ^ prep_z[1]
        for q in _mask_bits(global_zmask):
            raw_emit([-(q + 1)])
        common = sorted(m for m in (set(hz_red) & set(hx_red)) if not (m & diff_zmask))
        common_set = set(common)
        if common:
            cxors = [([q + 1 for q in _mask_bits(m & ~global_zmask)], 0) for m in common]
            _emit_xor_system([(ls, r) for ls, r in cxors if ls], alloc_var, raw_emit)
        hz_only = [m for m in hz_red if m not in common_set]
        hx_only = [m for m in hx_red if m not in common_set]
        _, sup_x = _encode_branch(hz_only, l_z, prep_x, max_w, global_zmask, sel_var, alloc_var, raw_emit)
        _, sup_z = _encode_branch(hx_only, l_x, prep_z, max_w, global_zmask, -sel_var, alloc_var, raw_emit)
        all_sup = sorted(sup_x | sup_z)
        if all_sup:
            raw_emit(all_sup)

    active = [q for q in range(n) if not ((global_zmask >> q) & 1)]
    if active and max_w < len(active):
        bfs_q = _bfs_qubit_order(active, hx_red + hz_red, n)
        _emit_totalizer_amk([q + 1 for q in bfs_q], max_w, alloc_var, raw_emit)

    seen = set()
    uniq = []
    for cl in clauses:
        lset = set(cl)
        if not lset or any(-x in lset for x in lset):
            continue
        if len(lset) != len(cl):
            sl = set()
            cl = [x for x in cl if not (x in sl or sl.add(x))]
        key = tuple(sorted(cl))
        if key not in seen:
            seen.add(key)
            uniq.append(cl)
    if not uniq:
        return 1, [[1], [-1]], {"sel_var": None, "n": n}
    return nvars[0], uniq, {"sel_var": sel_var, "n": n}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    n = int(meta.get("n", instance.get("n", 0)))
    pos = {lit for lit in model_lits if lit > 0}
    sel_var = meta.get("sel_var")
    op_type = "X" if sel_var is None else ("Z" if sel_var in pos else "X")
    support = [i for i in range(n) if (i + 1) in pos]
    return {"type": op_type, "support": support}
