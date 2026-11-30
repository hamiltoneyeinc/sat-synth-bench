from itertools import combinations
from math import isqrt

def _rows_to_masks(rows):
    return [m for r in rows if (m := sum(1 << q for q in set(r)))]

def _mask_to_bits(m):
    bits = []
    while m:
        lsb = m & -m; bits.append(lsb.bit_length() - 1); m ^= lsb
    return bits

def _perm_masks(masks, p):
    return [sum(1 << p[q] for q in _mask_to_bits(m)) for m in masks]

def _gf2_rref(masks):
    pivots = {}
    for cur in masks:
        while cur:
            p = cur.bit_length() - 1
            if p in pivots: cur ^= pivots[p]
            else:
                for q, pm in pivots.items():
                    if (cur >> q) & 1: cur ^= pm
                for q in pivots:
                    if (pivots[q] >> p) & 1: pivots[q] ^= cur
                pivots[p] = cur; break
    return pivots

def _echelon_add(ech, cur):
    while cur:
        p = cur.bit_length() - 1
        if p in ech: cur ^= ech[p]
        else: ech[p] = cur; return True
    return False

def _analyze_sym(hx, hz, rx, rz, n):
    ok = lambda p, tx, tz: _gf2_rref(_perm_masks(hx, p)) == tx and _gf2_rref(_perm_masks(hz, p)) == tz
    dual, s = rx == rz, isqrt(n)
    if not dual and len(rx) == len(rz):
        perms = [[n - 1 - i for i in range(n)]]
        if n % 2 == 0:
            h = n // 2; sh = isqrt(h)
            perms += [[(i + h) % n for i in range(n)], [h - 1 - i for i in range(h)] + [n - 1 - i for i in range(h)]]
            if sh * sh == h:
                perms.append([h + (i % sh) * sh + i // sh for i in range(h)] + [(i % sh) * sh + i // sh for i in range(h)])
            for c in sorted((d for d in range(2, sh + 1) if h % d == 0 and d * d < h), reverse=True)[:3]:
                r = h // c
                perms += [[h + (i % c) * r + i // c for i in range(h)] + [(i % r) * c + i // r for i in range(h)],
                          [h + (i % r) * c + i // r for i in range(h)] + [(i % c) * r + i // c for i in range(h)]]
        if s * s == n:
            perms += [[(i % s) * s + i // s for i in range(n)], [(i % s) * s + s - 1 - i // s for i in range(n)]]
        for c in range(1, s + 1):
            r = isqrt(n - c * c)
            if r > 0 and c * c + r * r == n:
                perms.append([(i % c) * c + i // c for i in range(c * c)] + [c * c + (i % r) * r + i // r for i in range(r * r)])
        dual = any(ok(p, rz, rx) for p in perms)
    autos = []
    if n >= 2 and ok([(i + 1) % n for i in range(n)], rx, rz):
        autos.append(("cyc1", n))
        if n >= 3 and ok(ref := [(n - 2 - i) % n for i in range(n)], rx, rz): autos.append(("lex", ref))
        return dual, autos
    if n >= 4 and n % 2 == 0:
        h = n // 2
        if ok([(i + 1) % h for i in range(h)] + [h + (i + 1) % h for i in range(h)], rx, rz):
            autos.append(("cyc2", h))
            if h >= 3 and ok(r2 := [(h - 2 - i) % h for i in range(h)] + [h + (h - 2 - i) % h for i in range(h)], rx, rz):
                autos.append(("lex", r2))
        if ok([(i + h) % n for i in range(n)], rx, rz): autos.append(("swap", h))
    if not any(t[0] == "cyc2" for t in autos):
        for b in (2, 1):
            if n % b != 0: continue
            h = n // b
            divs = sorted((d for d in range(2, h) if h % d == 0), key=lambda d: (abs(d - isqrt(h)), d))
            for m in divs[:10]:
                l = h // m
                pv = [k * h + ((r + 1) % l) * m + c for k in range(b) for r in range(l) for c in range(m)]
                ph = [k * h + r * m + (c + 1) % m for k in range(b) for r in range(l) for c in range(m)]
                got_v = ok(pv, rx, rz)
                if got_v:
                    autos.append(("gv", b, l, m))
                    if b == 1 and l == m and ok(pt := [(i % m) * m + i // m for i in range(n)], rx, rz): autos.append(("lex", pt))
                if not any(t[0] == "gh" for t in autos) and ok(ph, rx, rz): autos.append(("gh", m))
                if got_v: break
            if any(t[0] == "gv" for t in autos): break
    if not autos and n >= 3:
        invs = []
        if s * s == n:
            invs += [[(i // s) * s + (s - 1 - i % s) for i in range(n)], [(s - 1 - i // s) * s + (i % s) for i in range(n)], [(i % s) * s + i // s for i in range(n)]]
        for c in range(1, s + 1):
            r = isqrt(n - c * c)
            if r > 0 and c * c + r * r == n:
                c2, r2 = c * c, r * r
                invs += [[(i // c) * c + (c - 1 - i % c) for i in range(c2)] + [c2 + (i // r) * r + (r - 1 - i % r) for i in range(r2)],
                         [(c - 1 - i // c) * c + (i % c) for i in range(c2)] + [c2 + (r - 1 - i // r) * r + (i % r) for i in range(r2)],
                         [c2 - 1 - i for i in range(c2)] + [n - 1 - i for i in range(r2)]]
                break
        invs.append([n - 1 - i for i in range(n)])
        for p in invs:
            if ok(p, rx, rz):
                autos.append(("lex", p))
                if len(autos) >= 2: break
    return dual, autos

def _reduce_mod_rows(m, red_rows, max_passes=10):
    cw = m.bit_count()
    for _ in range(max_passes):
        ch = False
        for r in red_rows:
            if m & r and (nm := m ^ r).bit_count() < cw: m, cw, ch = nm, nm.bit_count(), True
        if not ch: break
    return m

def _sparsify_rows(masks):
    rows = list(dict.fromkeys(m for m in masks if m))
    if len(rows) <= 400:
        for _ in range(10):
            ch = False; rows.sort(key=lambda x: (x.bit_count(), x)); by_bit = {}
            for idx, m in enumerate(rows):
                for q in _mask_to_bits(m): by_bit.setdefault(q, []).append(idx)
            for i, mi in enumerate(rows):
                wi = mi.bit_count()
                if wi <= 2: continue
                best_m, best_w, cands = mi, wi, set()
                for q in _mask_to_bits(mi):
                    lst = by_bit.get(q)
                    if lst and len(lst) <= 48: cands.update(lst)
                for j in sorted(cands):
                    if j != i and rows[j] and (nm := mi ^ rows[j]).bit_count() < best_w: best_m, best_w = nm, nm.bit_count()
                if best_w < wi: rows[i], ch = best_m, True
            rows = list(dict.fromkeys(m for m in rows if m))
            if not ch: break
    rows.sort(key=lambda x: (x.bit_count(), x))
    ech, kept, extra = {}, [], 0
    for m in rows:
        if _echelon_add(ech, m): kept.append(m)
        elif m.bit_count() <= 6 and extra < 128: kept.append(m); extra += 1
    return kept

def _nullspace_basis(masks, n, order):
    pos = [0] * n
    for nb, ob in enumerate(order): pos[ob] = nb
    pivots = _gf2_rref(_perm_masks(masks, pos)); piv_items = list(pivots.items()); basis = []
    for f in range(n):
        if f not in pivots:
            w = 1 << order[f]
            for p, pm in piv_items:
                if (pm >> f) & 1: w |= 1 << order[p]
            basis.append(w)
    return basis

def _find_logical_basis(h_check, h_stab, n, k):
    deg_s, deg_c = [0] * n, [0] * n
    for m in h_stab:
        for q in _mask_to_bits(m): deg_s[q] += 1
    for m in h_check:
        for q in _mask_to_bits(m): deg_c[q] += 1
    orders = [list(range(n)), list(range(n // 2, n)) + list(range(n // 2)),
              sorted(range(n), key=lambda i: (-deg_s[i], i)), sorted(range(n), key=lambda i: (deg_c[i], i))]
    if n <= 180: orders += [list(range(n - 1, -1, -1)), sorted(range(n), key=lambda i: (deg_s[i], i))]
    red_rows = sorted(h_check, key=lambda x: (x.bit_count(), x))
    raw = {w for order in orders for w in _nullspace_basis(h_stab, n, order)}
    cands = sorted({_reduce_mod_rows(w, red_rows, 8) for w in sorted(raw)}, key=lambda x: (x.bit_count(), x))
    ech, logicals = {}, []
    for h in h_check: _echelon_add(ech, h)
    for w in cands:
        if _echelon_add(ech, w):
            logicals.append(w)
            if len(logicals) == k: break
    for _ in range(3):
        ch = False
        for i in range(k):
            best, bw = logicals[i], logicals[i].bit_count()
            for j in range(k):
                if i != j and (cand := _reduce_mod_rows(best ^ logicals[j], red_rows, 6)).bit_count() < bw: best, bw, ch = cand, cand.bit_count(), True
            logicals[i] = best
        if not ch: break
    return logicals

def _find_disjoint_packing(target, h_check, limit):
    def run(s0, use_lsb):
        packing, forb = [s0], s0
        while len(packing) < limit:
            pivots, free_rows, rem_h = {}, [], []
            for h in h_check: (rem_h if h & forb else free_rows).append(h)
            rem_h.sort(key=lambda h: ((h & ~forb).bit_count(), h.bit_count(), h))
            for cur in rem_h:
                while True:
                    rb = cur & forb
                    if not rb:
                        if cur: free_rows.append(cur)
                        break
                    p = (rb & -rb).bit_length() - 1 if use_lsb else rb.bit_length() - 1
                    if p in pivots:
                        if (cur & ~forb).bit_count() < (pivots[p] & ~forb).bit_count(): pivots[p], cur = cur, pivots[p]
                        cur ^= pivots[p]
                    else: pivots[p] = cur; break
            free_rows = sorted(set(free_rows), key=lambda x: (x.bit_count(), x))[:250]
            best_cur, best_w = 0, 10**9
            for cur in packing:
                while (rb := cur & forb):
                    p = (rb & -rb).bit_length() - 1 if use_lsb else rb.bit_length() - 1
                    if p not in pivots: cur = 0; break
                    cur ^= pivots[p]
                if not cur: best_cur = 0; break
                if free_rows: cur = _reduce_mod_rows(cur, free_rows, 8)
                if cur.bit_count() < best_w: best_cur, best_w = cur, cur.bit_count()
            if not best_cur: break
            packing.append(best_cur); forb |= best_cur
        return packing
    init = _reduce_mod_rows(target, sorted(h_check, key=lambda x: (x.bit_count(), x)), 8) if h_check else target
    if not init: return []
    best, tried, seeds = [], set(), [init]
    while seeds and len(best) < limit:
        s0 = seeds.pop(0)
        if s0 in tried: continue
        tried.add(s0)
        for use_lsb in (False, True):
            p = run(s0, use_lsb)
            if (len(p), -sum(m.bit_count() for m in p)) > (len(best), -sum(m.bit_count() for m in best)): best = p
            if len(best) >= limit: return best
        if len(tried) == 1 and len(best) >= 2:
            seeds.append(best[-1])
            if len(best) >= 3: seeds.append(best[1])
    return best

class _CNF:
    def __init__(self, nvars=0): self.nvars, self.clauses = nvars, []
    def new_var(self): self.nvars += 1; return self.nvars
    def add(self, clause): self.clauses.append(clause)
    def emit_xor_small(self, lits, rhs, gate):
        m = len(lits)
        if m == 0:
            if rhs:
                if gate: self.clauses.append(list(gate))
                else: self.clauses += [[1], [-1]]
            return
        for mask in range(1 << m):
            if (mask.bit_count() & 1) != rhs:
                self.clauses.append(gate + [-lits[i] if (mask >> i) & 1 else lits[i] for i in range(m)])

    def emit_xors(self, eqs, gate):
        eq_vars, eq_rhs, v2e, cse_used = [set(vs) for vs, _ in eqs], [r for _, r in eqs], {}, 0
        for idx, vs in enumerate(eq_vars):
            for v in vs: v2e.setdefault(v, set()).add(idx)
        for _ in range(3):
            counts, made = {}, False
            for vs in eq_vars:
                if 4 <= len(vs) <= 50:
                    sv = sorted(vs)
                    for i, a in enumerate(sv):
                        for b in sv[i + 1:]: counts[(a, b)] = counts.get((a, b), 0) + 1
            for _, (a, b) in sorted(((c, p) for p, c in counts.items() if c >= 2), key=lambda x: (-x[0], x[1])):
                if cse_used >= 400: break
                hits = sorted(v2e.get(a, ()) & v2e.get(b, ()))
                if sum(1 for idx in hits if len(eq_vars[idx]) >= 4) < 2: continue
                t = self.new_var(); self.emit_xor_small([t, a, b], 0, gate); v2e[t] = set()
                for idx in hits:
                    eq_vars[idx].remove(a); eq_vars[idx].remove(b); eq_vars[idx].add(t)
                    v2e[a].discard(idx); v2e[b].discard(idx); v2e[t].add(idx)
                cse_used += 1; made = True
            if not made: break
        for vs, rhs in zip(eq_vars, eq_rhs):
            lits = sorted(vs)
            while len(lits) > 4:
                if len(lits) == 5:
                    t = self.new_var(); self.emit_xor_small([t, lits[0], lits[1]], 0, gate)
                    lits = [t, lits[2], lits[3], lits[4]]; break
                nxt, i = [], 0
                while i + 3 <= len(lits) and len(nxt) + (len(lits) - i) > 4:
                    t = self.new_var(); self.emit_xor_small([t, lits[i], lits[i + 1], lits[i + 2]], 0, gate)
                    nxt.append(t); i += 3
                lits = nxt + lits[i:]
            self.emit_xor_small(lits, rhs, gate)

    def _tot_merge(self, ol, or_, cap, gate, is_root):
        ml, mr = len(ol), len(or_)
        if is_root:
            for a in range(1, ml + 1):
                if 1 <= (b := cap + 1 - a) <= mr: self.clauses.append(gate + [-ol[a - 1], -or_[b - 1]])
            return []
        ou = [self.new_var() for _ in range(min(ml + mr, cap))]
        for a in range(ml): self.clauses.append(gate + [-ol[a], ou[a]])
        for b in range(mr): self.clauses.append(gate + [-or_[b], ou[b]])
        for a in range(1, ml + 1):
            la = -ol[a - 1]
            for b in range(1, mr + 1):
                if a + b <= cap: self.clauses.append(gate + [la, -or_[b - 1], ou[a + b - 1]])
                elif a + b == cap + 1: self.clauses.append(gate + [la, -or_[b - 1]]); break
        return ou

    def _tot_sub(self, lits, cap, gate, is_root):
        if len(lits) == 1: return [lits[0]]
        mid = len(lits) // 2
        return self._tot_merge(self._tot_sub(lits[:mid], cap, gate, False), self._tot_sub(lits[mid:], cap, gate, False), cap, gate, is_root)

    def build_totalizer(self, v_vars, groups, max_w, gate, forced, stab_masks):
        def merge_nodes(nodes, is_root):
            if len(nodes) == 1: return nodes[0]
            mid = len(nodes) // 2
            return self._tot_merge(merge_nodes(nodes[:mid], False), merge_nodes(nodes[mid:], False), max_w, gate, is_root)
        used, g_outs = set(forced), []
        for grp in groups:
            used.update(grp); g_outs.append(self._tot_sub([v_vars[q] for q in grp], max_w, gate, False))
        rem_set, rem_nodes = {q for q in range(len(v_vars)) if q not in used}, []
        for m in stab_masks:
            bits = _mask_to_bits(m)
            if all(q in rem_set for q in bits):
                for q in bits: rem_set.remove(q)
                rem_nodes.append(self._tot_sub([v_vars[q] for q in bits], min(max_w, len(bits) // 2), gate, False))
        if rem_set:
            only_rem = not g_outs and not rem_nodes
            rem_nodes.append(self._tot_sub([v_vars[q] for q in sorted(rem_set)], max_w, gate, only_rem))
        if not g_outs:
            if len(rem_nodes) > 1: merge_nodes(rem_nodes, True)
        elif not rem_nodes:
            if len(g_outs) > 1: merge_nodes(g_outs, True)
        else: self._tot_merge(merge_nodes(g_outs, False), merge_nodes(rem_nodes, False), max_w, gate, True)
        return [o[0] for o in g_outs]

    def emit_stabilizer_min(self, h_stab, v_vars, max_w, gate):
        w_cap = min(10 if len(h_stab) <= 150 else (8 if len(h_stab) <= 250 else 6), 2 * max_w)
        if w_cap < 1: return set(), []
        all_masks = {m for m in h_stab if 0 < m.bit_count() <= w_cap}
        pair_cap = min(6 if len(h_stab) <= 180 and max_w >= 3 else 4, 2 * max_w)
        by_bit, ex4, ex56, lim4 = {}, set(), set(), max(250, 2 * len(h_stab))
        for idx, m in enumerate(h_stab):
            if m.bit_count() <= 10:
                for q in _mask_to_bits(m): by_bit.setdefault(q, []).append(idx)
        for q in sorted(by_bit):
            lst = by_bit[q]
            if len(lst) > 40: continue
            for i in range(len(lst)):
                ma = h_stab[lst[i]]
                for j in range(i + 1, len(lst)):
                    nm = ma ^ h_stab[lst[j]]; nw = nm.bit_count()
                    if 0 < nw <= pair_cap and nm not in all_masks:
                        if nw <= 4 and len(ex4) < lim4: ex4.add(nm)
                        elif nw > 4 and len(ex56) < 400: ex56.add(nm)
        all_masks.update(ex4); all_masks.update(sorted(ex56, key=lambda x: (x.bit_count(), x))[:100])
        seen_cl, adj, unit_bits, forced = set(), {}, set(), set()
        def emit_u(cl):
            if (k := tuple(cl)) not in seen_cl: seen_cl.add(k); self.clauses.append(gate + cl)
        for m in sorted(all_masks):
            w = m.bit_count()
            if w == 1: q = _mask_to_bits(m)[0]; unit_bits.add(q); forced.add(q); emit_u([-v_vars[q]])
            elif w == 2: a, b = _mask_to_bits(m); adj.setdefault(a, []).append(b); adj.setdefault(b, []).append(a)
        vis = set()
        for start in sorted(adj):
            if start in vis: continue
            comp, stack = [], [start]; vis.add(start)
            while stack:
                u = stack.pop(); comp.append(u)
                for nb in adj[u]:
                    if nb not in vis: vis.add(nb); stack.append(nb)
            kill_all, mx = any(q in unit_bits for q in comp), max(comp)
            for q in sorted(comp):
                if kill_all or q != mx: forced.add(q); emit_u([-v_vars[q]])
        for m in sorted(all_masks, key=lambda x: (x.bit_count(), x)):
            vs = [v_vars[q] for q in _mask_to_bits(m)]; w = len(vs)
            if w <= 2: continue
            elif w == 3:
                for x, y in combinations(vs, 2): emit_u([-x, -y])
            elif w == 4:
                a, b, c, d = vs; emit_u([-a, -b]); emit_u([-a, -c]); emit_u([-a, -d]); emit_u([-b, -c, -d])
            elif w == 5:
                for tri in combinations(vs, 3): emit_u([-x for x in tri])
            elif w == 6:
                a, rest = vs[0], vs[1:]
                for x, y in combinations(rest, 2): emit_u([-a, -x, -y])
                if max_w >= 4:
                    for quad in combinations(rest, 4): emit_u([-x for x in quad])
            elif w & 1: self._tot_sub(vs, w // 2, gate, True)
            else:
                a, rest, t = vs[0], vs[1:], w // 2; mid = len(rest) // 2; lim = t - 1
                ol, or_ = self._tot_sub(rest[:mid], t, gate, False), self._tot_sub(rest[mid:], t, gate, False)
                if t < max_w: self._tot_merge(ol, or_, t, gate, True)
                if len(ol) >= lim: self.clauses.append(gate + [-a, -ol[lim - 1]])
                if len(or_) >= lim: self.clauses.append(gate + [-a, -or_[lim - 1]])
                for i in range(1, len(ol) + 1):
                    if 1 <= lim - i <= len(or_): self.clauses.append(gate + [-a, -ol[i - 1], -or_[lim - i - 1]])
        return forced, sorted((m for m in all_masks if 3 <= m.bit_count() <= 6), key=lambda x: (x.bit_count(), x))

def _emit_lex_le(cnf, v_vars, pairs, gate, forced):
    pairs = [(i, j) for i, j in pairs if not (i in forced and j in forced)]
    if not pairs: return
    a0, b0 = v_vars[pairs[0][0]], v_vars[pairs[0][1]]; cnf.add(gate + [-a0, b0])
    if len(pairs) == 1: return
    eq = cnf.new_var(); cnf.add(gate + [-a0, eq]); cnf.add(gate + [b0, eq])
    for i, j in pairs[1:-1]:
        ai, bi = v_vars[i], v_vars[j]; cnf.add(gate + [-eq, -ai, bi])
        neq = cnf.new_var(); cnf.add(gate + [-eq, -ai, neq]); cnf.add(gate + [-eq, bi, neq]); eq = neq
    cnf.add(gate + [-eq, -v_vars[pairs[-1][0]], v_vars[pairs[-1][1]]])

def _encode_side(cnf, v_vars, h_check, h_stab, n, k, max_w, gate, autos):
    forced, stab_masks = cnf.emit_stabilizer_min(h_stab, v_vars, max_w, gate)
    for a in autos:
        if a[0] == "cyc1": cnf.add(gate + [v_vars[n - 1]])
        elif a[0] == "cyc2":
            h = a[1]; cnf.add(gate + [v_vars[h - 1], v_vars[n - 1]])
            for q in range(h - 1): cnf.add(gate + [-v_vars[q], v_vars[h - 1]])
        elif a[0] == "swap":
            h = a[1]; _emit_lex_le(cnf, v_vars, [(i, i + h) for i in range(h)], gate, forced)
            cnf.add(gate + [v_vars[q] for q in range(h, n)])
        elif a[0] == "gv":
            _, b, l, ms = a; h = l * ms
            if b == 1: cnf.add(gate + [v_vars[q] for q in range((l - 1) * ms, n)])
            else:
                lr0 = cnf.new_var(); cnf.add(gate + [-lr0] + [v_vars[q] for q in range((l - 1) * ms, h)])
                for q in range((l - 1) * ms): cnf.add(gate + [-v_vars[q], lr0])
                cnf.add(gate + [lr0] + [v_vars[q] for q in range(h + (l - 1) * ms, n)])
        elif a[0] == "gh":
            ms = a[1]; t = n // ms
            for q in range(ms - 1): cnf.add(gate + [-v_vars[q], v_vars[ms - 1]])
            nz = v_vars[ms - 1]
            for r in range(1, t - 1):
                base, last = r * ms, (r + 1) * ms - 1
                for q in range(base, last): cnf.add(gate + [nz, -v_vars[q], v_vars[last]])
                nnz = cnf.new_var(); cnf.add(gate + [-nnz, nz, v_vars[last]])
                cnf.add(gate + [-nz, nnz]); cnf.add(gate + [-v_vars[last], nnz]); nz = nnz
            cnf.add(gate + [nz, v_vars[n - 1]])
        elif a[0] == "lex":
            p = a[1]; _emit_lex_le(cnf, v_vars, [(i, p[i]) for i in range(n) if i < p[i]], gate, forced)
    keep = ((1 << n) - 1) ^ sum(1 << q for q in forced)
    m_checks = list(dict.fromkeys(h & keep for h in h_check if h & keep))
    rem_logs = [L & keep for L in _find_logical_basis(h_check, h_stab, n, k)]
    peeled, last_packs, active_checks, cond_packs = [], [], list(m_checks), {}
    if max_w < n:
        while rem_logs:
            last_packs, found = [], False
            for idx, L in enumerate(rem_logs):
                pack = _find_disjoint_packing(L, active_checks, max_w + 1)
                if len(pack) > max_w:
                    peeled.append((L, [_mask_to_bits(x) for x in pack[:max_w + 1]])); active_checks.append(L); rem_logs.pop(idx); found = True; break
                last_packs.append([_mask_to_bits(x) for x in pack])
            if found: continue
            if 2 <= len(rem_logs) <= 14 and n <= 220:
                pairs = sorted(((_reduce_mod_rows(rem_logs[i] ^ rem_logs[j], active_checks, 6), i) for i in range(len(rem_logs)) for j in range(i + 1, len(rem_logs))), key=lambda t: (t[0].bit_count(), t[0]))[:20]
                for cand, idx in pairs:
                    pack = _find_disjoint_packing(cand, active_checks, max_w + 1)
                    if len(pack) > max_w:
                        peeled.append((cand, [_mask_to_bits(x) for x in pack[:max_w + 1]])); active_checks.append(cand); rem_logs.pop(idx); found = True; break
            if not found: break
        if len(rem_logs) >= 2:
            pool, tail = list(zip(rem_logs, last_packs)), []
            for _ in range(min(len(pool) - 1, 16)):
                best_i, best_cp, best_sc = len(pool) - 1, None, (-1, -1, 0)
                for idx in sorted(range(len(pool)), key=lambda i: (-len(pool[i][1]), i))[:12]:
                    cp = _find_disjoint_packing(pool[idx][0], active_checks + [pool[j][0] for j in range(len(pool)) if j != idx], max_w + 1)
                    sc = (1 if len(cp) > max_w else 0, len(cp), -sum(x.bit_count() for x in cp))
                    if sc > best_sc:
                        best_i, best_cp, best_sc = idx, cp, sc
                        if len(cp) > max_w: break
                tail.append((pool.pop(best_i), best_cp))
            items = pool + [it for it, _ in reversed(tail)]
            rem_logs, last_packs = [it[0] for it in items], [it[1] for it in items]
            for off, (_, cp) in enumerate(reversed(tail)):
                r_idx = len(pool) + off
                if cp and len(cp) > len(last_packs[r_idx]) and len(cp) >= max_w: cond_packs[len(peeled) + r_idx] = [_mask_to_bits(x) for x in cp]
    ordered_logs, m = [L for L, _ in peeled] + rem_logs, len(peeled)
    eqs = [([v_vars[q] for q in _mask_to_bits(h)], 0) for h in m_checks]
    if k == 1: p_vars = [None]; eqs.append(([v_vars[q] for q in _mask_to_bits(ordered_logs[0])], 1))
    else:
        p_vars = [cnf.new_var() for _ in range(k)]; cnf.add(gate + p_vars)
        for j, L in enumerate(ordered_logs): eqs.append(([p_vars[j]] + [v_vars[q] for q in _mask_to_bits(L)], 0))
    cnf.emit_xors(eqs, gate)
    if max_w >= n:
        for j, L in enumerate(ordered_logs): cnf.add((gate if p_vars[j] is None else gate + [-p_vars[j]]) + [v_vars[q] for q in _mask_to_bits(L)])
        return
    all0 = [None]
    if k > 1:
        need = max([m if m < k else m - 1] + list(cond_packs))
        if need >= 1: all0.append(-p_vars[0])
        for j in range(2, need + 1):
            a, prev = cnf.new_var(), all0[j - 1]
            cnf.add(gate + [-a, prev]); cnf.add(gate + [-a, -p_vars[j - 1]]); cnf.add(gate + [-prev, p_vars[j - 1], a]); all0.append(a)
    pref = lambda ai, j: gate if p_vars[j] is None else gate + ([-p_vars[j]] if ai == 0 else [-all0[ai], -p_vars[j]])
    def emit_disjoint_gadget(sets, p_pref, rem_bits=None):
        gs = []
        for s in sets:
            if len(s) == 1: g = v_vars[s[0]]; cnf.add(p_pref + [g])
            else:
                g = cnf.new_var()
                for q in s: cnf.add(gate + [-v_vars[q], g])
                if rem_bits is not None: cnf.add(p_pref + [v_vars[q] for q in s])
                cnf.add(p_pref + [g])
            gs.append(g)
        if rem_bits:
            if len(rem_bits) == 1: gr = v_vars[rem_bits[0]]
            else:
                gr = cnf.new_var()
                for q in rem_bits: cnf.add(gate + [-v_vars[q], gr])
            gs.append(gr)
        cnf.add(gate + [-g for g in gs])
    def emit_exact_pack(pack, p_pref):
        used = set(forced).union(*pack); rem_bits = [q for q in range(n) if q not in used]
        if rem_bits: emit_disjoint_gadget(pack, p_pref, rem_bits)
        else:
            for s in pack: cnf.add(p_pref + [v_vars[q] for q in s])
        for s in pack:
            if 2 <= len(s) <= 6:
                for a, b in combinations(s, 2): cnf.add(p_pref + [-v_vars[a], -v_vars[b]])
            elif len(s) > 6:
                r = cnf.new_var(); cnf.add(gate + [-v_vars[s[0]], r])
                for q in s[1:-1]:
                    cnf.add(p_pref + [-r, -v_vars[q]]); nr = cnf.new_var()
                    cnf.add(gate + [-r, nr]); cnf.add(gate + [-v_vars[q], nr]); r = nr
                cnf.add(p_pref + [-r, -v_vars[s[-1]]])
    alive_end = len(rem_logs)
    while alive_end > 1 and (m + alive_end - 1) in cond_packs and len(cond_packs[m + alive_end - 1]) > max_w: alive_end -= 1
    best_r = max(range(alive_end), key=lambda i: (len(last_packs[i]), -sum(len(s) for s in last_packs[i]))) if last_packs else None
    g_ge1 = cnf.build_totalizer(v_vars, last_packs[best_r] if best_r is not None else [], max_w, gate, forced, stab_masks)
    for j in range(m): emit_disjoint_gadget(peeled[j][1], pref(j, j))
    for r_idx, pack in enumerate(last_packs):
        p_pref = pref(m, m + r_idx)
        if r_idx == best_r:
            for s, g1 in zip(pack, g_ge1):
                cnf.add(p_pref + [g1])
                if len(s) > 1: cnf.add(p_pref + [v_vars[q] for q in s])
        elif len(pack) == max_w: emit_exact_pack(pack, p_pref)
        else:
            for s in pack: cnf.add(p_pref + [v_vars[q] for q in s])
    for j, pack in sorted(cond_packs.items()):
        c_pref = pref(j, j)
        if len(pack) > max_w: emit_disjoint_gadget(pack[:max_w + 1], c_pref)
        else: emit_exact_pack(pack, c_pref)

def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n, k_in, max_w = int(instance["n"]), int(instance["k"]), int(instance["max_weight"])
    hx, hz = _rows_to_masks(instance["HX"]), _rows_to_masks(instance["HZ"])
    rx, rz = _gf2_rref(hx), _gf2_rref(hz); k_act = n - len(rx) - len(rz)
    if n <= 0 or k_in <= 0 or k_act <= 0 or max_w <= 0:
        return 1, [[1], [-1]], {"n": max(n, 0), "s_var": None}
    dual, autos = _analyze_sym(hx, hz, rx, rz, n)
    hx_sp, hz_sp = _sparsify_rows(hx), _sparsify_rows(hz)
    cnf, v_vars = _CNF(n), list(range(1, n + 1))
    if dual:
        _encode_side(cnf, v_vars, hz_sp, hx_sp, n, k_act, max_w, [], autos)
        return cnf.nvars, cnf.clauses, {"n": n, "s_var": None}
    s = cnf.new_var(); x_start = cnf.nvars + 1
    _encode_side(cnf, v_vars, hz_sp, hx_sp, n, k_act, max_w, [-s], autos)
    x_end = cnf.nvars; z_start = cnf.nvars + 1
    _encode_side(cnf, v_vars, hx_sp, hz_sp, n, k_act, max_w, [s], autos)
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
