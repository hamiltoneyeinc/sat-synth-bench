from itertools import combinations
from math import isqrt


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


def _is_xz_dual(hx, hz, rx, rz, n):
    if rx == rz:
        return True
    if len(rx) != len(rz):
        return False
    perms = [[n - 1 - i for i in range(n)]]
    if n % 2 == 0:
        h = n // 2
        perms.append([(i + h) % n for i in range(n)])
        s = isqrt(h)
        if s * s == h:
            perms.append([h + (i % s) * s + i // s for i in range(h)] + [(i % s) * s + i // s for i in range(h)])
    s = isqrt(n)
    if s * s == n:
        perms.append([(i % s) * s + i // s for i in range(n)])
        perms.append([(i % s) * s + s - 1 - i // s for i in range(n)])
    for p in perms:
        if _gf2_rref([sum(1 << p[q] for q in _mask_to_bits(m)) for m in hx]) == rz:
            if _gf2_rref([sum(1 << p[q] for q in _mask_to_bits(m)) for m in hz]) == rx:
                return True
    return False


def _reduce_mod_rows(m, red_rows, max_passes=10):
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
    for _ in range(10):
        changed = False
        rows.sort(key=lambda x: (x.bit_count(), x))
        by_bit = {}
        for idx, m in enumerate(rows):
            for q in _mask_to_bits(m):
                by_bit.setdefault(q, []).append(idx)
        for i, mi in enumerate(rows):
            wi = mi.bit_count()
            if wi <= 2:
                continue
            best_m, best_w, cands = mi, wi, set()
            for q in _mask_to_bits(mi):
                lst = by_bit.get(q)
                if lst and len(lst) <= 48:
                    cands.update(lst)
            for j in sorted(cands):
                if j != i and rows[j]:
                    nm = mi ^ rows[j]
                    nw = nm.bit_count()
                    if nw < best_w:
                        best_m, best_w = nm, nw
            if best_w < wi:
                rows[i], changed = best_m, True
        rows = list(dict.fromkeys(m for m in rows if m))
        if not changed:
            break
    return rows


def _nullspace_basis(masks, n, order):
    pos = [0] * n
    for nb, ob in enumerate(order):
        pos[ob] = nb
    pivots = _gf2_rref([sum(1 << pos[q] for q in _mask_to_bits(m)) for m in masks if m])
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
    deg_s, deg_c = [0] * n, [0] * n
    for m in h_stab:
        for q in _mask_to_bits(m):
            deg_s[q] += 1
    for m in h_check:
        for q in _mask_to_bits(m):
            deg_c[q] += 1
    orders = [
        list(range(n)),
        list(range(n // 2, n)) + list(range(n // 2)),
        sorted(range(n), key=lambda i: (-deg_s[i], i)),
        sorted(range(n), key=lambda i: (deg_c[i], i)),
    ]
    if n <= 180:
        orders += [list(range(n - 1, -1, -1)), sorted(range(n), key=lambda i: (deg_s[i], i))]
    red_rows = sorted(h_check, key=lambda x: (x.bit_count(), x))
    raw = set()
    for order in orders:
        raw.update(_nullspace_basis(h_stab, n, order))
    cands = sorted({_reduce_mod_rows(w, red_rows, 8) for w in sorted(raw)}, key=lambda x: (x.bit_count(), x))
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
    for _ in range(3):
        changed = False
        for i in range(k):
            best, bw = logicals[i], logicals[i].bit_count()
            for j in range(k):
                if i != j:
                    cand = _reduce_mod_rows(best ^ logicals[j], red_rows, 6)
                    if cand.bit_count() < bw:
                        best, bw, changed = cand, cand.bit_count(), True
            logicals[i] = best
        if not changed:
            break
    return logicals


def _find_disjoint_packing(target, h_check, limit):
    best = []
    for use_lsb in (False, True):
        packing, forb = [target], target
        while len(packing) < limit:
            pivots, free_rows, rem_h = {}, [], []
            for h in h_check:
                (rem_h if h & forb else free_rows).append(h)
            rem_h.sort(key=lambda h: ((h & ~forb).bit_count(), h.bit_count(), h))
            for h in rem_h:
                cur = h
                while True:
                    rb = cur & forb
                    if not rb:
                        if cur:
                            free_rows.append(cur)
                        break
                    p = (rb & -rb).bit_length() - 1 if use_lsb else rb.bit_length() - 1
                    if p in pivots:
                        if (cur & ~forb).bit_count() < (pivots[p] & ~forb).bit_count():
                            pivots[p], cur = cur, pivots[p]
                        cur ^= pivots[p]
                    else:
                        pivots[p] = cur
                        break
            free_rows = sorted(set(free_rows), key=lambda x: (x.bit_count(), x))[:250]
            best_cur, best_w = 0, 10**9
            for seed in packing:
                cur = seed
                while True:
                    rb = cur & forb
                    if not rb:
                        break
                    p = (rb & -rb).bit_length() - 1 if use_lsb else rb.bit_length() - 1
                    if p not in pivots:
                        cur = 0
                        break
                    cur ^= pivots[p]
                if not cur:
                    best_cur = 0
                    break
                if free_rows:
                    cur = _reduce_mod_rows(cur, free_rows, 8)
                cw = cur.bit_count()
                if cw < best_w:
                    best_cur, best_w = cur, cw
            if not best_cur:
                break
            packing.append(best_cur)
            forb |= best_cur
        if (len(packing), -sum(m.bit_count() for m in packing)) > (len(best), -sum(m.bit_count() for m in best)):
            best = packing
        if len(best) >= limit:
            break
    return best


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
                self.clauses.append(gate + [-lits[i] if (mask >> i) & 1 else lits[i] for i in range(m)])

    def emit_xors(self, eqs, gate):
        eq_vars, eq_rhs, v2e, cse_used = [set(vs) for vs, _ in eqs], [r for _, r in eqs], {}, 0
        for idx, vs in enumerate(eq_vars):
            for v in vs:
                v2e.setdefault(v, set()).add(idx)
        for _ in range(3):
            counts, made = {}, False
            for vs in eq_vars:
                if 4 <= len(vs) <= 50:
                    sv = sorted(vs)
                    for i, a in enumerate(sv):
                        for b in sv[i + 1 :]:
                            counts[(a, b)] = counts.get((a, b), 0) + 1
            for _, (a, b) in sorted(((c, p) for p, c in counts.items() if c >= 2), key=lambda x: (-x[0], x[1])):
                if cse_used >= 400:
                    break
                hits = sorted(v2e.get(a, ()) & v2e.get(b, ()))
                if sum(1 for idx in hits if len(eq_vars[idx]) >= 4) < 2:
                    continue
                t = self.new_var()
                self.emit_xor_small([t, a, b], 0, gate)
                v2e[t] = set()
                for idx in hits:
                    eq_vars[idx].remove(a); eq_vars[idx].remove(b); eq_vars[idx].add(t)
                    v2e[a].discard(idx); v2e[b].discard(idx); v2e[t].add(idx)
                cse_used += 1; made = True
            if not made:
                break
        for vs, rhs in zip(eq_vars, eq_rhs):
            lits = sorted(vs)
            while len(lits) > 4:
                if len(lits) == 5:
                    t = self.new_var()
                    self.emit_xor_small([t, lits[0], lits[1]], 0, gate)
                    lits = [t, lits[2], lits[3], lits[4]]
                    break
                nxt, i = [], 0
                while i + 3 <= len(lits) and len(nxt) + (len(lits) - i) > 4:
                    t = self.new_var()
                    self.emit_xor_small([t, lits[i], lits[i + 1], lits[i + 2]], 0, gate)
                    nxt.append(t); i += 3
                lits = nxt + lits[i:]
            self.emit_xor_small(lits, rhs, gate)

    def _tot_merge(self, ol, or_, cap, gate, is_root):
        ml, mr = len(ol), len(or_)
        if is_root:
            for a in range(1, ml + 1):
                b = cap + 1 - a
                if 1 <= b <= mr:
                    self.clauses.append(gate + [-ol[a - 1], -or_[b - 1]])
            return []
        ou = [self.new_var() for _ in range(min(ml + mr, cap))]
        for a in range(1, ml + 1):
            self.clauses.append(gate + [-ol[a - 1], ou[a - 1]])
        for b in range(1, mr + 1):
            self.clauses.append(gate + [-or_[b - 1], ou[b - 1]])
        for a in range(1, ml + 1):
            la = -ol[a - 1]
            for b in range(1, mr + 1):
                if a + b <= cap:
                    self.clauses.append(gate + [la, -or_[b - 1], ou[a + b - 1]])
                elif a + b == cap + 1:
                    self.clauses.append(gate + [la, -or_[b - 1]])
                    break
        return ou

    def _tot_sub(self, lits, cap, gate, is_root):
        if len(lits) == 1:
            return [lits[0]]
        mid = len(lits) // 2
        return self._tot_merge(self._tot_sub(lits[:mid], cap, gate, False), self._tot_sub(lits[mid:], cap, gate, False), cap, gate, is_root)

    def build_totalizer(self, v_vars, groups, max_w, gate):
        def merge_nodes(nodes, is_root):
            if len(nodes) == 1:
                return nodes[0]
            mid = len(nodes) // 2
            return self._tot_merge(merge_nodes(nodes[:mid], False), merge_nodes(nodes[mid:], False), max_w, gate, is_root)

        used, g_outs = set(), []
        for grp in groups:
            used.update(grp)
            g_outs.append(self._tot_sub([v_vars[q] for q in grp], max_w, gate, False))
        rem = [v_vars[q] for q in range(len(v_vars)) if q not in used]
        if not g_outs:
            self._tot_sub(rem, max_w, gate, True)
        elif not rem:
            if len(g_outs) > 1:
                merge_nodes(g_outs, True)
        else:
            self._tot_merge(merge_nodes(g_outs, False), self._tot_sub(rem, max_w, gate, False), max_w, gate, True)
        return [o[0] for o in g_outs]

    def emit_stabilizer_min(self, h_stab, v_vars, max_w, gate):
        w_cap = min(10 if len(h_stab) <= 150 else 6, 2 * max_w)
        if w_cap < 1:
            return
        all_masks = {m for m in h_stab if 0 < m.bit_count() <= w_cap}
        pair_cap = min(4, 2 * max_w)
        if pair_cap >= 1:
            by_bit, extra, lim = {}, 0, max(200, 2 * len(h_stab))
            for idx, m in enumerate(h_stab):
                for q in _mask_to_bits(m):
                    by_bit.setdefault(q, []).append(idx)
            for lst in by_bit.values():
                if len(lst) > 40 or extra >= lim:
                    continue
                for i in range(len(lst)):
                    ma = h_stab[lst[i]]
                    for j in range(i + 1, len(lst)):
                        nm = ma ^ h_stab[lst[j]]
                        if nm and nm not in all_masks and nm.bit_count() <= pair_cap:
                            all_masks.add(nm); extra += 1
                            if extra >= lim:
                                break
                    if extra >= lim:
                        break
        seen_cl, adj = set(), {}
        def emit_u(cl):
            key = tuple(cl)
            if key not in seen_cl:
                seen_cl.add(key); self.clauses.append(gate + cl)
        for m in sorted(all_masks):
            if m.bit_count() == 2:
                a, b = _mask_to_bits(m)
                adj.setdefault(a, []).append(b); adj.setdefault(b, []).append(a)
        vis = set()
        for start in sorted(adj):
            if start in vis:
                continue
            comp, stack = [], [start]
            vis.add(start)
            while stack:
                u = stack.pop(); comp.append(u)
                for nb in adj[u]:
                    if nb not in vis:
                        vis.add(nb); stack.append(nb)
            mx = max(comp)
            for q in sorted(comp):
                if q != mx:
                    emit_u([-v_vars[q]])
        for m in sorted(all_masks, key=lambda x: (x.bit_count(), x)):
            vs = [v_vars[q] for q in _mask_to_bits(m)]
            w = len(vs)
            if w <= 2:
                emit_u([-vs[0]])
            elif w == 3:
                for x, y in combinations(vs, 2): emit_u([-x, -y])
            elif w == 4:
                a, b, c, d = vs
                emit_u([-a, -b]); emit_u([-a, -c]); emit_u([-a, -d]); emit_u([-b, -c, -d])
            elif w == 5:
                for tri in combinations(vs, 3): emit_u([-x for x in tri])
            elif w == 6:
                a, rest = vs[0], vs[1:]
                for x, y in combinations(rest, 2): emit_u([-a, -x, -y])
                for quad in combinations(rest, 4): emit_u([-x for x in quad])
            else:
                t = w // 2
                if w & 1:
                    self._tot_sub(vs, t, gate, True)
                else:
                    a, rest = vs[0], vs[1:]
                    mid = len(rest) // 2
                    ol = self._tot_sub(rest[:mid], t, gate, False)
                    or_ = self._tot_sub(rest[mid:], t, gate, False)
                    self._tot_merge(ol, or_, t, gate, True)
                    lim = t - 1
                    if len(ol) >= lim: self.clauses.append(gate + [-a, -ol[lim - 1]])
                    if len(or_) >= lim: self.clauses.append(gate + [-a, -or_[lim - 1]])
                    for i in range(1, len(ol) + 1):
                        if 1 <= lim - i <= len(or_):
                            self.clauses.append(gate + [-a, -ol[i - 1], -or_[lim - i - 1]])


def _encode_side(cnf, v_vars, h_check, h_stab, n, k, max_w, gate):
    logicals = _find_logical_basis(h_check, h_stab, n, k)
    peeled, rem_logs, last_packs, active_checks = [], list(logicals), [], list(h_check)
    if max_w < n:
        while rem_logs:
            last_packs, found = [], False
            for idx, L in enumerate(rem_logs):
                pack = _find_disjoint_packing(L, active_checks, max_w + 1)
                if len(pack) > max_w:
                    peeled.append((L, [_mask_to_bits(x) for x in pack[: max_w + 1]]))
                    active_checks.append(L); rem_logs.pop(idx); found = True
                    break
                last_packs.append([_mask_to_bits(x) for x in pack])
            if found:
                continue
            if 2 <= len(rem_logs) <= 8 and n <= 180:
                pairs = sorted(((_reduce_mod_rows(rem_logs[i] ^ rem_logs[j], active_checks, 6), i)
                                for i in range(len(rem_logs)) for j in range(i + 1, len(rem_logs))),
                               key=lambda t: (t[0].bit_count(), t[0]))[:16]
                for cand, idx in pairs:
                    pack = _find_disjoint_packing(cand, active_checks, max_w + 1)
                    if len(pack) > max_w:
                        peeled.append((cand, [_mask_to_bits(x) for x in pack[: max_w + 1]]))
                        active_checks.append(cand); rem_logs.pop(idx); found = True
                        break
            if not found:
                break
    ordered_logs, m = [L for L, _ in peeled] + rem_logs, len(peeled)
    eqs = [([v_vars[q] for q in _mask_to_bits(h)], 0) for h in h_check]
    if k == 1:
        p_vars = [None]
        eqs.append(([v_vars[q] for q in _mask_to_bits(ordered_logs[0])], 1))
    else:
        p_vars = [cnf.new_var() for _ in range(k)]
        cnf.add(gate + p_vars)
        for j, L in enumerate(ordered_logs):
            eqs.append(([p_vars[j]] + [v_vars[q] for q in _mask_to_bits(L)], 0))
    cnf.emit_xors(eqs, gate)
    cnf.emit_stabilizer_min(h_stab, v_vars, max_w, gate)
    if max_w >= n:
        for j, L in enumerate(ordered_logs):
            cnf.add((gate if p_vars[j] is None else gate + [-p_vars[j]]) + [v_vars[q] for q in _mask_to_bits(L)])
        return

    cond_packs = {}
    if len(rem_logs) >= 2:
        for r_idx in range(max(1, len(rem_logs) - 8), len(rem_logs)):
            cp = _find_disjoint_packing(rem_logs[r_idx], active_checks + rem_logs[:r_idx], max_w + 1)
            if len(cp) > len(last_packs[r_idx]) and len(cp) >= max_w:
                cond_packs[m + r_idx] = [_mask_to_bits(x) for x in cp]

    all0 = [None]
    if k > 1:
        need = max([m if m < k else m - 1] + list(cond_packs))
        if need >= 1:
            all0.append(-p_vars[0])
        for j in range(2, need + 1):
            a, prev = cnf.new_var(), all0[j - 1]
            cnf.add(gate + [-a, prev]); cnf.add(gate + [-a, -p_vars[j - 1]]); cnf.add(gate + [-prev, p_vars[j - 1], a])
            all0.append(a)

    def pref(a_idx, j):
        if p_vars[j] is None:
            return gate
        return gate + ([-p_vars[j]] if a_idx == 0 else [-all0[a_idx], -p_vars[j]])

    def emit_disjoint_gadget(sets, p_pref, rem_bits=None):
        gs = []
        for s in sets:
            if len(s) == 1:
                g = v_vars[s[0]]; cnf.add(p_pref + [g])
            else:
                g = cnf.new_var()
                for q in s: cnf.add(gate + [-v_vars[q], g])
                cnf.add(p_pref + [v_vars[q] for q in s]); cnf.add(p_pref + [g])
            gs.append(g)
        if rem_bits:
            if len(rem_bits) == 1:
                gr = v_vars[rem_bits[0]]
            else:
                gr = cnf.new_var()
                for q in rem_bits: cnf.add(gate + [-v_vars[q], gr])
            gs.append(gr)
        cnf.add(gate + [-g for g in gs])

    best_r, best_key = None, (-1, 10**9)
    for r_idx, pack in enumerate(last_packs):
        key = (len(pack), -sum(len(s) for s in pack))
        if key > best_key:
            best_key, best_r = key, r_idx
    g_ge1 = cnf.build_totalizer(v_vars, last_packs[best_r] if best_r is not None else [], max_w, gate)
    for j in range(m):
        emit_disjoint_gadget(peeled[j][1], pref(j, j))
    for r_idx, pack in enumerate(last_packs):
        p_pref = pref(m, m + r_idx)
        if r_idx == best_r:
            for s, g1 in zip(pack, g_ge1):
                cnf.add(p_pref + [g1])
                if len(s) > 1: cnf.add(p_pref + [v_vars[q] for q in s])
        elif len(pack) == max_w:
            used = {q for s in pack for q in s}
            rem_bits = [q for q in range(n) if q not in used]
            if rem_bits: emit_disjoint_gadget(pack, p_pref, rem_bits)
            else:
                for s in pack: cnf.add(p_pref + [v_vars[q] for q in s])
            for s in pack:
                if 2 <= len(s) <= 6:
                    for a, b in combinations(s, 2): cnf.add(p_pref + [-v_vars[a], -v_vars[b]])
        else:
            for s in pack: cnf.add(p_pref + [v_vars[q] for q in s])
    for j, pack in sorted(cond_packs.items()):
        c_pref = pref(j, j)
        if len(pack) > max_w:
            emit_disjoint_gadget(pack[: max_w + 1], c_pref)
        else:
            used = {q for s in pack for q in s}
            rem_bits = [q for q in range(n) if q not in used]
            if rem_bits: emit_disjoint_gadget(pack, c_pref, rem_bits)
            for s in pack:
                if 2 <= len(s) <= 6:
                    for a, b in combinations(s, 2): cnf.add(c_pref + [-v_vars[a], -v_vars[b]])


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n, k_in, max_w = int(instance["n"]), int(instance["k"]), int(instance["max_weight"])
    hx, hz = _rows_to_masks(instance["HX"]), _rows_to_masks(instance["HZ"])
    rx, rz = _gf2_rref(hx), _gf2_rref(hz)
    k_act = n - len(rx) - len(rz)
    if n <= 0 or k_in <= 0 or k_act <= 0 or max_w <= 0:
        return 1, [[1], [-1]], {"n": max(n, 0), "s_var": None}
    hx_sp, hz_sp = _sparsify_rows(hx), _sparsify_rows(hz)
    cnf, v_vars = _CNF(n), list(range(1, n + 1))
    if _is_xz_dual(hx, hz, rx, rz, n):
        _encode_side(cnf, v_vars, hz_sp, hx_sp, n, k_act, max_w, [])
        return cnf.nvars, cnf.clauses, {"n": n, "s_var": None}
    s = cnf.new_var()
    x_start = cnf.nvars + 1
    _encode_side(cnf, v_vars, hz_sp, hx_sp, n, k_act, max_w, [-s])
    x_end = cnf.nvars
    z_start = cnf.nvars + 1
    _encode_side(cnf, v_vars, hx_sp, hz_sp, n, k_act, max_w, [s])
    z_end = cnf.nvars
    for a in range(x_start, x_end + 1): cnf.add([s, -a])
    for b in range(z_start, z_end + 1): cnf.add([-s, -b])
    return cnf.nvars, cnf.clauses, {"n": n, "s_var": s}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    pos = {lit for lit in model_lits if lit > 0}
    s_var = meta.get("s_var")
    op_type = "X" if (s_var is None or s_var in pos) else "Z"
    n = meta.get("n", int(instance["n"]))
    return {"type": op_type, "support": [i for i in range(n) if (i + 1) in pos]}
