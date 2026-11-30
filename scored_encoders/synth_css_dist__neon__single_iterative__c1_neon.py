from itertools import combinations


def _rows_to_masks(rows):
    masks = []
    for row in rows:
        m = 0
        for q in row:
            m |= 1 << q
        if m:
            masks.append(m)
    return masks


def _mask_to_bits(m):
    bits = []
    while m:
        lsb = m & -m
        bits.append(lsb.bit_length() - 1)
        m ^= lsb
    return bits


def _gf2_rref(masks):
    pivots = {}
    for m in masks:
        cur = m
        while cur:
            p = cur.bit_length() - 1
            if p in pivots:
                cur ^= pivots[p]
            else:
                for q, pm in pivots.items():
                    if (cur >> q) & 1:
                        cur ^= pm
                for q in pivots:
                    if (pivots[q] >> p) & 1:
                        pivots[q] ^= cur
                pivots[p] = cur
                break
    return pivots


def _reduce_mod_rows(m, red_rows, max_passes=12):
    cw = m.bit_count()
    for _ in range(max_passes):
        changed = False
        for r in red_rows:
            if m & r:
                nm = m ^ r
                nw = nm.bit_count()
                if nw < cw:
                    m, cw, changed = nm, nw, True
        if not changed:
            break
    return m


def _sparsify_rows(masks):
    rows = list(dict.fromkeys(m for m in masks if m))
    if len(rows) > 400:
        return rows
    for _ in range(4):
        changed = False
        rows.sort(key=lambda x: (x.bit_count(), x))
        by_bit = {}
        for idx, m in enumerate(rows):
            tmp = m
            while tmp:
                lsb = tmp & -tmp
                by_bit.setdefault(lsb, []).append(idx)
                tmp ^= lsb
        for i in range(len(rows)):
            mi = rows[i]
            wi = mi.bit_count()
            if wi <= 4:
                continue
            best_m, best_w = mi, wi
            cands = set()
            tmp = mi
            while tmp:
                lsb = tmp & -tmp
                lst = by_bit.get(lsb)
                if lst and len(lst) <= 64:
                    cands.update(lst)
                tmp ^= lsb
            for j in sorted(cands):
                if j != i and rows[j]:
                    nm = mi ^ rows[j]
                    nw = nm.bit_count()
                    if nw < best_w:
                        best_m, best_w = nm, nw
            if best_w < wi:
                rows[i] = best_m
                changed = True
        rows = list(dict.fromkeys(m for m in rows if m))
        if not changed:
            break
    return rows


def _nullspace_basis(masks, n, order):
    pos = [0] * n
    for nb, ob in enumerate(order):
        pos[ob] = nb
    perm_masks = []
    for m in masks:
        pm = 0
        tmp = m
        while tmp:
            lsb = tmp & -tmp
            pm |= 1 << pos[lsb.bit_length() - 1]
            tmp ^= lsb
        if pm:
            perm_masks.append(pm)
    pivots = _gf2_rref(perm_masks)
    piv_items = list(pivots.items())
    basis = []
    for f in range(n):
        if f in pivots:
            continue
        w = 1 << order[f]
        for p, pm in piv_items:
            if (pm >> f) & 1:
                w |= 1 << order[p]
        basis.append(w)
    return basis


def _find_logical_basis(h_check, h_stab, n, k):
    deg_s = [0] * n
    for m in h_stab:
        for q in _mask_to_bits(m):
            deg_s[q] += 1
    deg_c = [0] * n
    for m in h_check:
        for q in _mask_to_bits(m):
            deg_c[q] += 1
    orders = [
        list(range(n)),
        sorted(range(n), key=lambda i: (-deg_s[i], i)),
        sorted(range(n), key=lambda i: (deg_c[i], i)),
    ]
    if n <= 160:
        orders.append(list(range(n - 1, -1, -1)))
        orders.append(sorted(range(n), key=lambda i: (deg_s[i], i)))
    red_rows = sorted(h_check, key=lambda x: (x.bit_count(), x))
    raw = set()
    for order in orders:
        raw.update(_nullspace_basis(h_stab, n, order))
    cands = sorted(
        {_reduce_mod_rows(w, red_rows, 8) for w in sorted(raw)},
        key=lambda x: (x.bit_count(), x),
    )
    echelon = {}
    for h in h_check:
        cur = h
        while cur:
            p = cur.bit_length() - 1
            if p in echelon:
                cur ^= echelon[p]
            else:
                echelon[p] = cur
                break
    logicals = []
    for w in cands:
        cur = w
        while cur:
            p = cur.bit_length() - 1
            if p in echelon:
                cur ^= echelon[p]
            else:
                echelon[p] = cur
                logicals.append(w)
                break
        if len(logicals) == k:
            break
    for _ in range(2):
        changed = False
        for i in range(k):
            best = logicals[i]
            bw = best.bit_count()
            for j in range(k):
                if i == j:
                    continue
                cand = _reduce_mod_rows(best ^ logicals[j], red_rows, 6)
                cw = cand.bit_count()
                if cw < bw:
                    best, bw, changed = cand, cw, True
            logicals[i] = best
        if not changed:
            break
    return logicals


def _find_disjoint_packing(target, h_check, limit):
    sorted_h = sorted(h_check, key=lambda x: (x.bit_count(), x))
    packing = [target]
    forbidden = target
    while len(packing) < limit:
        pivots = {}
        free_rows = []
        rem_h = []
        for h in sorted_h:
            if (h & forbidden) == 0:
                free_rows.append(h)
            else:
                rem_h.append(h)
        for h in rem_h:
            cur = h
            while True:
                rb = cur & forbidden
                if rb == 0:
                    if cur:
                        free_rows.append(cur)
                    break
                p = rb.bit_length() - 1
                if p in pivots:
                    cur ^= pivots[p]
                else:
                    pivots[p] = cur
                    break
        cur = target
        while True:
            rb = cur & forbidden
            if rb == 0:
                break
            p = rb.bit_length() - 1
            if p not in pivots:
                cur = 0
                break
            cur ^= pivots[p]
        if cur == 0:
            break
        if free_rows:
            cur = _reduce_mod_rows(cur, free_rows, 10)
        packing.append(cur)
        forbidden |= cur
    return packing


class _CNF:
    def __init__(self, nvars=0):
        self.nvars = nvars
        self.clauses = []

    def new_var(self):
        self.nvars += 1
        return self.nvars

    def add(self, clause):
        self.clauses.append(clause)

    def emit_xor_small(self, lits, rhs, gate):
        m = len(lits)
        for mask in range(1 << m):
            if (mask.bit_count() & 1) != rhs:
                self.clauses.append(
                    gate + [-lits[i] if (mask >> i) & 1 else lits[i] for i in range(m)]
                )

    def emit_xors(self, eqs, gate):
        eq_vars = [set(vs) for vs, _ in eqs]
        eq_rhs = [rhs for _, rhs in eqs]
        v2e = {}
        for idx, vs in enumerate(eq_vars):
            for v in vs:
                v2e.setdefault(v, set()).add(idx)
        cse_used = 0
        for _ in range(2):
            counts = {}
            for vs in eq_vars:
                if 4 <= len(vs) <= 40:
                    sv = sorted(vs)
                    for i in range(len(sv)):
                        a = sv[i]
                        for j in range(i + 1, len(sv)):
                            pair = (a, sv[j])
                            counts[pair] = counts.get(pair, 0) + 1
            cands = sorted(
                ((c, p) for p, c in counts.items() if c >= 2),
                key=lambda x: (-x[0], x[1]),
            )
            made = False
            for _, (a, b) in cands:
                if cse_used >= 400:
                    break
                hits = sorted(v2e.get(a, ()) & v2e.get(b, ()))
                if sum(1 for idx in hits if len(eq_vars[idx]) >= 4) < 2:
                    continue
                t = self.new_var()
                self.emit_xor_small([t, a, b], 0, gate)
                v2e[t] = set()
                for idx in hits:
                    eq_vars[idx].remove(a)
                    eq_vars[idx].remove(b)
                    eq_vars[idx].add(t)
                    v2e[a].discard(idx)
                    v2e[b].discard(idx)
                    v2e[t].add(idx)
                cse_used += 1
                made = True
            if not made:
                break
        for vs, rhs in zip(eq_vars, eq_rhs):
            lits = sorted(vs)
            while len(lits) > 4:
                m = len(lits)
                if m == 5:
                    t = self.new_var()
                    self.emit_xor_small([t, lits[0], lits[1]], 0, gate)
                    lits = [t, lits[2], lits[3], lits[4]]
                    break
                nxt = []
                i = 0
                while i + 3 <= m and len(nxt) + (m - i) > 4:
                    t = self.new_var()
                    self.emit_xor_small([t, lits[i], lits[i + 1], lits[i + 2]], 0, gate)
                    nxt.append(t)
                    i += 3
                nxt.extend(lits[i:])
                lits = nxt
            self.emit_xor_small(lits, rhs, gate)

    def emit_stabilizer_min(self, h_stab, v_vars, max_w, gate):
        w_cap = min(6, 2 * max_w)
        if w_cap < 1:
            return
        all_masks = set(m for m in h_stab if 0 < m.bit_count() <= w_cap)
        pair_cap = min(4, 2 * max_w)
        if pair_cap >= 1:
            by_bit = {}
            for idx, m in enumerate(h_stab):
                tmp = m
                while tmp:
                    lsb = tmp & -tmp
                    by_bit.setdefault(lsb, []).append(idx)
                    tmp ^= lsb
            extra_limit = max(200, 2 * len(h_stab))
            extra = 0
            for lst in by_bit.values():
                if len(lst) > 40 or extra >= extra_limit:
                    continue
                for i in range(len(lst)):
                    ma = h_stab[lst[i]]
                    for j in range(i + 1, len(lst)):
                        nm = ma ^ h_stab[lst[j]]
                        if nm and nm not in all_masks and nm.bit_count() <= pair_cap:
                            all_masks.add(nm)
                            extra += 1
                            if extra >= extra_limit:
                                break
                    if extra >= extra_limit:
                        break
        seen_cl = set()

        def emit_u(cl):
            key = tuple(cl)
            if key not in seen_cl:
                seen_cl.add(key)
                self.clauses.append(gate + cl)

        for m in sorted(all_masks, key=lambda x: (x.bit_count(), x)):
            vs = [v_vars[q] for q in _mask_to_bits(m)]
            w = len(vs)
            if w <= 2:
                emit_u([-vs[0]])
            elif w == 3:
                for x, y in combinations(vs, 2):
                    emit_u([-x, -y])
            elif w == 4:
                a, b, c, d = vs
                emit_u([-a, -b])
                emit_u([-a, -c])
                emit_u([-a, -d])
                emit_u([-b, -c, -d])
            elif w == 5:
                for tri in combinations(vs, 3):
                    emit_u([-x for x in tri])
            elif w == 6:
                a, rest = vs[0], vs[1:]
                for x, y in combinations(rest, 2):
                    emit_u([-a, -x, -y])
                for quad in combinations(rest, 4):
                    emit_u([-x for x in quad])

    def build_totalizer(self, v_vars, groups, max_w, gate):
        def merge_two(out_l, out_r, is_root):
            ml, mr = len(out_l), len(out_r)
            if is_root:
                for a in range(1, ml + 1):
                    b = max_w + 1 - a
                    if 1 <= b <= mr:
                        self.clauses.append(gate + [-out_l[a - 1], -out_r[b - 1]])
                return []
            mu = min(ml + mr, max_w)
            out_u = [self.new_var() for _ in range(mu)]
            for a in range(1, ml + 1):
                self.clauses.append(gate + [-out_l[a - 1], out_u[a - 1]])
            for b in range(1, mr + 1):
                self.clauses.append(gate + [-out_r[b - 1], out_u[b - 1]])
            for a in range(1, ml + 1):
                la = -out_l[a - 1]
                for b in range(1, mr + 1):
                    sab = a + b
                    if sab <= max_w:
                        self.clauses.append(gate + [la, -out_r[b - 1], out_u[sab - 1]])
                    elif sab == max_w + 1:
                        self.clauses.append(gate + [la, -out_r[b - 1]])
                        break
            return out_u

        def build_sub(lits, is_root):
            if len(lits) == 1:
                return [lits[0]]
            mid = len(lits) // 2
            return merge_two(build_sub(lits[:mid], False), build_sub(lits[mid:], False), is_root)

        def merge_nodes(nodes, is_root):
            if len(nodes) == 1:
                return nodes[0]
            mid = len(nodes) // 2
            return merge_two(merge_nodes(nodes[:mid], False), merge_nodes(nodes[mid:], False), is_root)

        used = set()
        g_outs = []
        for grp in groups:
            used.update(grp)
            g_outs.append(build_sub([v_vars[q] for q in grp], False))
        rem = [v_vars[q] for q in range(len(v_vars)) if q not in used]
        if not g_outs:
            build_sub(rem, True)
        elif not rem:
            if len(g_outs) > 1:
                merge_nodes(g_outs, True)
        else:
            merge_two(merge_nodes(g_outs, False), build_sub(rem, False), True)
        return [o[0] for o in g_outs]


def _encode_side(cnf, v_vars, h_check, h_stab, n, k, max_w, gate):
    logicals = _find_logical_basis(h_check, h_stab, n, k)
    packings = [
        [_mask_to_bits(m) for m in _find_disjoint_packing(l, h_check, max_w + 1)]
        for l in logicals
    ]
    eqs = [([v_vars[q] for q in _mask_to_bits(h)], 0) for h in h_check]
    if k == 1:
        p_vars = [None]
        eqs.append(([v_vars[q] for q in _mask_to_bits(logicals[0])], 1))
    else:
        p_vars = [cnf.new_var() for _ in range(k)]
        cnf.add(gate + p_vars)
        for j, l in enumerate(logicals):
            eqs.append(([p_vars[j]] + [v_vars[q] for q in _mask_to_bits(l)], 0))
    cnf.emit_xors(eqs, gate)
    cnf.emit_stabilizer_min(h_stab, v_vars, max_w, gate)

    def emit_disjoint_gadget(sets, p_pref, rem_bits=None):
        gs = []
        for s in sets:
            if len(s) == 1:
                g = v_vars[s[0]]
                cnf.add(p_pref + [g])
            else:
                g = cnf.new_var()
                for q in s:
                    cnf.add(gate + [-v_vars[q], g])
                cnf.add(p_pref + [v_vars[q] for q in s])
                cnf.add(p_pref + [g])
            gs.append(g)
        if rem_bits:
            if len(rem_bits) == 1:
                gr = v_vars[rem_bits[0]]
            else:
                gr = cnf.new_var()
                for q in rem_bits:
                    cnf.add(gate + [-v_vars[q], gr])
            gs.append(gr)
        cnf.add(gate + [-g for g in gs])

    if max_w >= n:
        for j, pack in enumerate(packings):
            p_pref = gate if p_vars[j] is None else gate + [-p_vars[j]]
            for s in pack:
                cnf.add(p_pref + [v_vars[q] for q in s])
        return

    best_j = None
    best_key = (-1, 10**9)
    for j, pack in enumerate(packings):
        if len(pack) <= max_w:
            key = (len(pack), -sum(len(s) for s in pack))
            if key > best_key:
                best_key, best_j = key, j

    align_groups = packings[best_j] if best_j is not None else []
    g_ge1 = cnf.build_totalizer(v_vars, align_groups, max_w, gate)
    for j, pack in enumerate(packings):
        p_pref = gate if p_vars[j] is None else gate + [-p_vars[j]]
        if len(pack) > max_w:
            emit_disjoint_gadget(pack[: max_w + 1], p_pref)
        elif j == best_j:
            for s, g1 in zip(pack, g_ge1):
                cnf.add(p_pref + [g1])
                if len(s) > 1:
                    cnf.add(p_pref + [v_vars[q] for q in s])
        elif len(pack) == max_w:
            used = {q for s in pack for q in s}
            rem_bits = [q for q in range(n) if q not in used]
            if rem_bits:
                emit_disjoint_gadget(pack, p_pref, rem_bits)
            else:
                for s in pack:
                    cnf.add(p_pref + [v_vars[q] for q in s])
        else:
            for s in pack:
                cnf.add(p_pref + [v_vars[q] for q in s])


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = int(instance["n"])
    k_in = int(instance["k"])
    max_w = int(instance["max_weight"])
    hx_masks = _rows_to_masks(instance["HX"])
    hz_masks = _rows_to_masks(instance["HZ"])
    rref_x = _gf2_rref(hx_masks)
    rref_z = _gf2_rref(hz_masks)
    k_act = n - len(rref_x) - len(rref_z)
    if n <= 0 or k_in <= 0 or k_act <= 0 or max_w <= 0:
        return 1, [[1], [-1]], {"n": max(n, 0), "s_var": None}
    hx_sp = _sparsify_rows(hx_masks)
    hz_sp = _sparsify_rows(hz_masks)
    cnf = _CNF(n)
    v_vars = list(range(1, n + 1))
    if rref_x == rref_z:
        _encode_side(cnf, v_vars, hz_sp, hx_sp, n, k_act, max_w, [])
        return cnf.nvars, cnf.clauses, {"n": n, "s_var": None}
    s = cnf.new_var()
    x_start = cnf.nvars + 1
    _encode_side(cnf, v_vars, hz_sp, hx_sp, n, k_act, max_w, [-s])
    x_end = cnf.nvars
    z_start = cnf.nvars + 1
    _encode_side(cnf, v_vars, hx_sp, hz_sp, n, k_act, max_w, [s])
    z_end = cnf.nvars
    for a in range(x_start, x_end + 1):
        cnf.add([s, -a])
    for b in range(z_start, z_end + 1):
        cnf.add([-s, -b])
    return cnf.nvars, cnf.clauses, {"n": n, "s_var": s}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    pos = {lit for lit in model_lits if lit > 0}
    s_var = meta.get("s_var")
    op_type = "X" if (s_var is None or s_var in pos) else "Z"
    n = meta.get("n", int(instance["n"]))
    support = [i for i in range(n) if (i + 1) in pos]
    return {"type": op_type, "support": support}
