"""Sound, high-propagation SAT encoder for Graph L(2,1)-Labeling."""
_pop = int.bit_count if hasattr(int, "bit_count") else lambda x: bin(x).count("1")

def _bits(mask: int):
    while mask:
        lsb = mask & -mask
        yield lsb.bit_length() - 1
        mask ^= lsb

def _add_amo(lits: list[int], cls: list[list[int]], nv) -> None:
    m = len(lits)
    if m <= 8:
        cls.extend([-lits[i], -lits[j]] for i in range(m) for j in range(i + 1, m))
        return
    prev = nv()
    cls.append([-lits[0], prev])
    for i in range(1, m - 1):
        curr, li = nv(), lits[i]
        cls.extend(([-li, curr], [-prev, curr], [-prev, -li]))
        prev = curr
    cls.append([-prev, -lits[m - 1]])

def _add_amk(lits: list[int], k: int, cls: list[list[int]], nv) -> None:
    m = len(lits)
    if k >= m: return
    if k <= 0: cls.extend([-x] for x in lits); return
    if k == 1: _add_amo(lits, cls, nv); return
    if k == m - 1: cls.append([-x for x in lits]); return
    prev = [nv()]
    cls.append([-lits[0], prev[0]])
    for i in range(1, m - 1):
        mj, li = (i if i < k else k - 1), lits[i]
        curr = [nv() for _ in range(mj + 1)]
        cls.append([-li, curr[0]])
        cls.extend([-prev[j], curr[j]] for j in range(len(prev)))
        cls.extend([-li, -prev[j - 1], curr[j]] for j in range(1, mj + 1))
        if len(prev) == k: cls.append([-li, -prev[k - 1]])
        prev = curr
    cls.append([-lits[m - 1], -prev[k - 1]])

def _add_lt(xu: list[int], xv: list[int], cls: list[list[int]], nv, step: int = 1) -> None:
    k = len(xu)
    cls.extend([-xv[c]] for c in range(min(step, k)))
    cls.extend([-xu[a]] for a in range(max(0, k - step), k))
    hi = k - 1 - step
    if hi <= 0: return
    if k <= 12: cls.extend([-xu[a], -xv[b]] for a in range(hi + 1) for b in range(step, a + step)); return
    ge = [0] + [nv() for _ in range(hi)]
    cls.append([-xu[hi], ge[hi]])
    for c in range(hi - 1, 0, -1): cls.extend(([-ge[c + 1], ge[c]], [-xu[c], ge[c]]))
    cls.extend([-ge[c], -xv[c + step - 1]] for c in range(1, hi + 1))

def _g2_clq(mask: int, cand: int, adj12: list[int], min_sz: int) -> int:
    csz = _pop(mask)
    while cand:
        if csz + _pop(cand) < min_sz: return 0
        u = max(_bits(cand), key=lambda x: _pop(cand & adj12[x]))
        mask |= 1 << u; csz += 1; cand &= adj12[u]
    return mask if csz >= min_sz else 0

def _find_aut(m: int, ladj: list[int], lnbrs: list[list[int]], fixed: list[int], a: int, b: int, orbs: list[set[int]]) -> list[int] | None:
    cA, cB = [0] * m, [0] * m
    for idx, oi in enumerate(orbs):
        bit = 1 << idx
        for v in oi: cA[v] |= bit; cB[v] |= bit
    if cA[a] != cB[b]: return None
    tag = (1 << len(orbs)) + 1
    for v in fixed: cA[v] = cB[v] = tag; tag += 1
    cA[a] = cB[b] = tag
    stack, steps = [(cA, cB, tag + 1)], 0
    while stack and steps < 24:
        steps += 1; cA, cB, t = stack.pop(); prev_nc = -1
        while True:
            kA = [(cA[v], tuple(sorted(cA[u] for u in lnbrs[v]))) for v in range(m)]
            kB = [(cB[v], tuple(sorted(cB[u] for u in lnbrs[v]))) for v in range(m)]
            uA = sorted(set(kA))
            if uA != sorted(set(kB)): cA = []; break
            rk = {ky: i for i, ky in enumerate(uA)}
            cA, cB = [rk[ky] for ky in kA], [rk[ky] for ky in kB]
            if len(uA) == prev_nc or len(uA) == m: break
            prev_nc = len(uA)
        if not cA: continue
        ba, bb = [[] for _ in range(m)], [[] for _ in range(m)]
        for v in range(m): ba[cA[v]].append(v); bb[cB[v]].append(v)
        if any(len(ba[c]) != len(bb[c]) for c in range(m)): continue
        pick = min((c for c in range(m) if len(ba[c]) > 1), key=lambda c: len(ba[c]), default=-1)
        if pick < 0:
            perm = [0] * m
            for c in range(m):
                if ba[c]: perm[ba[c][0]] = bb[c][0]
            if perm[a] == b and all(perm[v] == v for v in fixed) and all(perm[v] in oi for oi in orbs for v in oi) and all(len(lnbrs[v]) == len(lnbrs[perm[v]]) and all((ladj[perm[v]] >> perm[u]) & 1 for u in lnbrs[v]) for v in range(m)):
                return perm
            continue
        va = ba[pick][0]
        cands = ([va] + [x for x in bb[pick] if x != va]) if va in bb[pick] else bb[pick]
        for vb in reversed(cands[:4]):
            nA, nB = cA.copy(), cB.copy(); nA[va] = nB[vb] = m + t
            stack.append((nA, nB, t + 1))
    return None

def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n, span = int(instance["n"]), int(instance["span"])
    if n <= 0: return 1, [[1]], {"n": 0, "span": span, "x_start": []}
    if span < 0: return 1, [[1], [-1]], {"n": n, "span": span, "x_start": []}
    adj1 = [0] * n
    for edge in instance["edges"]:
        u, v = int(edge[0]), int(edge[1])
        if 0 <= u < n and 0 <= v < n and u != v: adj1[u] |= 1 << v; adj1[v] |= 1 << u
    nbrs = [list(_bits(adj1[v])) for v in range(n)]
    deg = [len(nbrs[v]) for v in range(n)]
    edges = [(u, v) for u in range(n) for v in nbrs[u] if v > u]
    if span == 0:
        return n, [[v + 1] for v in range(n)] + [[-(u + 1), -(v + 1)] for u, v in edges], {"n": n, "span": 0, "x_start": list(range(1, n + 1))}
    k, nvars, cls = span + 1, 0, []
    def nv() -> int:
        nonlocal nvars
        nvars += 1; return nvars
    def mk_or(verts: list[int]) -> list[int]:
        y = [nv() for _ in range(k)]
        for c in range(k):
            cls.append([-y[c]] + [x_vars[u][c] for u in verts])
            cls.extend([-x_vars[u][c], y[c]] for u in verts)
        return y
    # 1. Direct x[v,c], 2-window p[v,c] <=> (x[v,c] | x[v,c+1]), and parity ALO/AMO.
    x_start, x_vars, p_vars = [-1] * n, [None] * n, [None] * n
    for v in range(n):
        if deg[v] == 0: continue
        x_start[v] = nvars + 1
        xv, pv = [nv() for _ in range(k)], [nv() for _ in range(span)]
        x_vars[v], p_vars[v] = xv, pv
        for c in range(span): cls.extend(([-xv[c], pv[c]], [-xv[c + 1], pv[c]], [-pv[c], xv[c], xv[c + 1]]))
        even = [pv[c] for c in range(0, span, 2)] + ([xv[span]] if span % 2 == 0 else [])
        odd = [xv[0]] + [pv[c] for c in range(1, span, 2)] + ([xv[span]] if span % 2 == 1 else [])
        cls.extend((even, odd))
        _add_amo(even, cls, nv); _add_amo(odd, cls, nv)
    if nvars == 0: return 1, [[1]], {"n": n, "span": span, "x_start": x_start}
    # 2. Distance-1 & 3. Distance-2 (direct binary or Sinz AMO cover).
    for u, v in edges: cls.extend([-p_vars[u][c], -p_vars[v][c]] for c in range(span))
    adj12, adj2 = [0] * n, [0] * n
    for v in range(n):
        if deg[v]:
            m = adj1[v]
            for u in nbrs[v]: m |= adj1[u]
            m &= ~(1 << v); adj12[v], adj2[v] = m, m & ~adj1[v]
    uncov = list(adj2)
    if sum(_pop(m) for m in adj2) // 2 * k > 60000:
        for w in sorted(range(n), key=lambda v: (-deg[v], v)):
            if deg[w] < 9: break
            nw, mw = nbrs[w], adj1[w]
            if sum(_pop(uncov[u] & mw) for u in nw) // 2 > 3 * deg[w]:
                for c in range(k): _add_amo([x_vars[u][c] for u in nw], cls, nv)
                for u in nw: uncov[u] &= ~mw
    for u in range(n):
        if x_vars[u] is not None:
            xu = x_vars[u]
            for d in _bits(uncov[u] >> (u + 1)): cls.extend([-xu[c], -x_vars[u + 1 + d][c]] for c in range(k))
    # 4. Neighborhood domain pruning, exact bijection (deg == span - 1), and AMK on unused labels.
    avail = [k - ((1 if c > 0 else 0) + 1 + (1 if c < span else 0)) for c in range(k)]
    handled_nh: list[int] = []
    for w in range(n):
        d = deg[w]
        if d == 0: continue
        xw = x_vars[w]
        cls.extend([-xw[c]] for c in range(k) if d > avail[c])
        if d >= span - 1: handled_nh.append((1 << w) | adj1[w])
        if span >= 2 and d == span - 1:
            nw = nbrs[w]
            for c2 in range(k):
                in0, in_hi = c2 >= 2, c2 <= span - 2
                if in0 or in_hi:
                    lits = [x_vars[u][c2] for u in nw]
                    cls.append(lits if (in0 and in_hi) else ([-xw[0]] + lits if in0 else [-xw[span]] + lits))
    used_aux = 0
    for w in sorted((w for w in range(n) if deg[w] >= 2 and 3 <= k - deg[w] <= (5 if n * k <= 3000 else 4)), key=lambda w: (k - deg[w], -deg[w], w)):
        b = k - deg[w]; est = (b + 1) * k
        if used_aux + est > (45000 if b == 3 else (20000 if b == 4 else 15000)): continue
        used_aux += est; handled_nh.append((1 << w) | adj1[w])
        xw, pw, yw = x_vars[w], p_vars[w], mk_or(nbrs[w])
        for c in range(span): cls.extend(([-pw[c], -yw[c]], [-pw[c], -yw[c + 1]]))
        if b == 3: cls.extend([-xw[c], yw[c2]] for c in range(1, span) for c2 in range(k) if abs(c2 - c) >= 2)
        _add_amk([-yc for yc in yw], b, cls, nv)
    # 5. Polynomial-time G^2-cliques and maximal bicliques with exact join splitting and AMK surjectivity.
    if span >= 2 and n >= 4:
        min_clq = min(k, max(4, k - 2))
        seeds = sorted((v for v in range(n) if deg[v] >= 1), key=lambda v: (-_pop(adj12[v]), -deg[v], v))
        found, seen_b = set(), set()
        for v in seeds[: n if n <= 80 else 48]:
            c1 = _g2_clq(1 << v, adj12[v], adj12, min_clq)
            if c1: found.add(c1)
            cand = adj2[v]
            for u in nbrs[v]:
                cand &= adj12[u]
                if not cand: break
            c2 = _g2_clq((1 << v) | adj1[v], cand, adj12, min_clq)
            if c2: found.add(c2)
            if len(seen_b) < 512:
                av, mask2, off = adj1[v], (adj2[v] >> (v + 1)) if n <= 80 else adj2[v], (v + 1 if n <= 80 else 0)
                for d in _bits(mask2):
                    b0 = av & adj1[off + d]
                    if _pop(b0) < 2 or b0 in seen_b: continue
                    seen_b.add(b0); a_m = b_m = -1
                    for w in _bits(b0): a_m &= adj1[w]
                    for w in _bits(a_m): b_m &= adj1[w]
                    seen_b.add(b_m)
                    if _pop(a_m) + _pop(b_m) >= min_clq: found.add(a_m | b_m)
        for _, u, v in sorted(((_pop(adj12[u] & adj12[v]), u, v) for u, v in edges if 2 + _pop(adj12[u] & adj12[v]) >= min_clq), key=lambda t: (-t[0], t[1], t[2]))[:48]:
            c3 = _g2_clq((1 << u) | (1 << v), adj12[u] & adj12[v], adj12, min_clq)
            if c3: found.add(c3)
        def split_join(cmask: int, v0c: int) -> tuple[int, int]:
            ca, q = 1 << v0c, [v0c]
            while q:
                nn = (cmask & ~ca) & ~adj1[q.pop()]
                if nn: ca |= nn; q.extend(_bits(nn))
            return ca, cmask & ~ca
        def emit_join_or(al: list[int], bl: list[int], need_yc: bool) -> list[int]:
            ya, yb = mk_or(al), mk_or(bl)
            for c in range(span): cls.extend(([-ya[c], -yb[c + 1]], [-yb[c], -ya[c + 1]]))
            if not need_yc:
                for c in range(k): cls.extend(([ya[c], yb[c]], [-ya[c], -yb[c]]))
                return []
            yc = [nv() for _ in range(k)]
            for c in range(k): cls.extend(([-yc[c], ya[c], yb[c]], [-ya[c], yc[c]], [-yb[c], yc[c]], [-ya[c], -yb[c]]))
            return yc
        def emit_exact_join(al: list[int], bl: list[int]) -> None:
            a, b, s = len(al), len(bl), nv()
            for c in range(k):
                for side, l1, l2 in ((al, c < a, c > b), (bl, c > a, c < b)):
                    if not l1 and not l2: cls.extend([-x_vars[u][c]] for u in side)
                    elif l1 and l2: cls.append([x_vars[u][c] for u in side])
                    else:
                        lit = -s if l1 else s
                        cls.extend([-x_vars[u][c], lit] for u in side); cls.append([-lit] + [x_vars[u][c] for u in side])
        kept_full, kept_join, kept_near, cnt_k1, cnt_k2 = set(), set(), [], 0, 0
        for sz, cmask in sorted(((_pop(m), m) for m in found), key=lambda t: (-t[0], t[1])):
            if any((cmask & nh) == cmask for nh in handled_nh): continue
            verts = list(_bits(cmask)); ca, cb = split_join(cmask, verts[0])
            is_join = bool(cb and _pop(ca) >= 2 and _pop(cb) >= 2)
            if sz >= k:
                if is_join and k >= 4 and used_aux + 2 * k <= 55000:
                    al, bl = list(_bits(ca)), list(_bits(cb)); ta = min(len(al), k - 2); al, bl = al[:ta], bl[: k - ta]
                    smask = sum(1 << u for u in al) | sum(1 << u for u in bl)
                    if smask not in kept_full and len(kept_full) < 12: kept_full.add(smask); used_aux += 2 * k; emit_join_or(al, bl, False)
                else:
                    sub = verts[:k]; smask = sum(1 << u for u in sub)
                    if smask not in kept_full and len(kept_full) < 12: kept_full.add(smask); cls.extend([x_vars[u][c] for u in sub] for c in range(k))
            elif sz == k - 1 and sz >= 4:
                if is_join:
                    if cmask not in kept_join and len(kept_join) < (20 if k <= 25 else 10) and used_aux + k <= 55000:
                        kept_join.add(cmask); used_aux += 1; emit_exact_join(list(_bits(ca)), list(_bits(cb)))
                        cb1, cb2 = split_join(cb, next(_bits(cb)))
                        if cb2: emit_exact_join(list(_bits(cb1)), list(_bits(ca | cb2)))
                elif cnt_k1 < 12 and not any(_pop(pm & cmask) >= sz - 1 for pm in kept_near) and used_aux + 2 * k <= 55000:
                    cnt_k1 += 1; kept_near.append(cmask); used_aux += k + (0 if k <= 8 else k); _add_amo([-v for v in mk_or(verts)], cls, nv)
            elif sz == k - 2 and (sz >= 5 or (is_join and sz >= 4)) and cnt_k2 < 6:
                if not any(_pop(pm & cmask) >= sz - 1 for pm in kept_near) and used_aux + (4 if is_join else 3) * k <= 55000:
                    used_aux += (4 if is_join else 3) * k; cnt_k2 += 1; kept_near.append(cmask)
                    _add_amk([-v for v in (emit_join_or(list(_bits(ca)), list(_bits(cb)), True) if is_join else mk_or(verts))], 2, cls, nv)
    # 6. Provably sound per-component symmetry breaking: label reversal + 2-level Stab(v0) chain + twins.
    seen, mid = [False] * n, span // 2
    for start in range(n):
        if seen[start] or deg[start] == 0: continue
        comp, seen[start], head = [start], True, 0
        while head < len(comp):
            for u in nbrs[comp[head]]:
                if not seen[u]: seen[u] = True; comp.append(u)
            head += 1
        comp.sort(); tw_groups, t_of = [], {}
        for step, kfn in ((1, lambda v: adj1[v]), (2, lambda v: adj1[v] | (1 << v))):
            grps: dict[int, list[int]] = {}
            for v in comp:
                if v not in t_of: grps.setdefault(kfn(v), []).append(v)
            for grp in grps.values():
                if len(grp) >= 2:
                    tw_groups.append((grp, step))
                    for v in grp: t_of[v] = (grp, step)
        for v in comp: t_of.setdefault(v, ([v], 1))
        v0 = max(comp, key=lambda v: (deg[v], sum(deg[u] for u in nbrs[v]), -v))
        t0, s0 = t_of[v0]
        if len(t0) >= 2:
            lim = (span - s0 * (len(t0) - 1)) // 2
            cls.extend([-x_vars[t0[0]][c]] for c in range(max(0, lim + 1), k))
            _add_lt(x_vars[t0[0]], x_vars[t0[-1]][::-1], cls, nv, 0)
        else:
            cls.extend([-x_vars[v0][c]] for c in range(mid + 1, k))
            non_tw = [u for u in nbrs[v0] if len(t_of[u][0]) == 1]
            v1 = max(non_tw or nbrs[v0], key=lambda u: (deg[u], sum(deg[z] for z in nbrs[u]), -u))
            orb0 = [v1]
            if 1 <= len(non_tw) <= 24 and len(comp) <= 256:
                loc, m = {v: i for i, v in enumerate(comp)}, len(comp)
                lnbrs = [[loc[u] for u in nbrs[v]] for v in comp]
                ladj = [sum(1 << j for j in lnbrs[i]) for i in range(m)]
                fixed, orbs, budget = [loc[v0]], [], [64]
                def run_orbs(cand: list[int], trk: bool) -> None:
                    nonlocal orb0
                    while cand and budget[0] > 0:
                        ui = cand.pop(0); gens, orb = [], {ui}
                        for wi in cand:
                            if wi not in orb and budget[0] > 0:
                                budget[0] -= 1; p = _find_aut(m, ladj, lnbrs, fixed, ui, wi, orbs)
                                if p is not None:
                                    gens.append(p); q = list(orb)
                                    while q:
                                        cur = q.pop()
                                        for g in gens:
                                            if g[cur] not in orb: orb.add(g[cur]); q.append(g[cur])
                        if trk and ui == loc[v1]:
                            orb0 = [comp[wi] for wi in sorted(orb)]
                            if span % 2 == 0 and deg[v0] < span - 1: fixed.append(ui)
                        if len(orb) >= 2:
                            if ui not in fixed: fixed.append(ui)
                            orbs.append(orb); gu = comp[ui]
                            cls.extend([-x_vars[gu][c]] for c in range(max(0, span - len(orb) + 2), k))
                            for wi in sorted(orb):
                                if wi != ui: _add_lt(x_vars[gu], x_vars[comp[wi]], cls, nv, 2 if (adj1[gu] >> comp[wi]) & 1 else 1)
                            cand = [x for x in cand if x in orb] + [x for x in cand if x not in orb]
                if len(non_tw) >= 2: run_orbs([loc[v1]] + [loc[u] for u in non_tw if u != v1], True)
                if budget[0] > 0 and len(comp) <= 160:
                    for uf in [v1] + [u for u in non_tw if u != v1]:
                        if loc[uf] not in fixed: fixed.append(loc[uf])
                        c2 = [loc[x] for x in nbrs[uf] if ((adj2[v0] >> x) & 1) and len(t_of[x][0]) == 1 and loc[x] not in fixed]
                        if 2 <= len(c2) <= 10 and budget[0] > 0: run_orbs(c2, False)
            if span % 2 == 0 and deg[v0] < span - 1:
                if non_tw:
                    lim = (span - len(orb0) - 2) // 2
                    cls.extend([-x_vars[v0][mid], -x_vars[v1][c]] for c in range(max(0, lim + 1), k))
                    cls.extend([-x_vars[v0][mid], -x_vars[v1][a], -x_vars[gw][b]] for gw in orb0 if gw != v1 for a in range(1, min(lim, 6) + 1) for b in range(span - a + 1, k))
                else:
                    t1, s1 = t_of[v1]; r1 = len(t1) + (len(t1) & 1) if s1 == 2 else len(t1)
                    lim = (span - s1 * r1 - (2 if s1 == 1 else 0)) // 2
                    cls.extend([-x_vars[v0][mid], -x_vars[t1[0]][c]] for c in range(max(0, lim + 1), k))
                    cls.extend([-x_vars[v0][mid], -x_vars[t1[0]][a], -x_vars[t1[-1]][b]] for a in range(1, min(lim, 6) + 1) for b in range(span - a + 1, k))
        for grp, step in tw_groups:
            kg = len(grp)
            for idx, u in enumerate(grp):
                xu = x_vars[u]
                cls.extend([-xu[c]] for c in range(min(step * idx, k)))
                cls.extend([-xu[c]] for c in range(max(0, span - step * (kg - 1 - idx) + 1), k))
            for idx in range(kg - 1): _add_lt(x_vars[grp[idx]], x_vars[grp[idx + 1]], cls, nv, step)
    return nvars, cls, {"n": n, "span": span, "x_start": x_start}

def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    n = int(meta["n"])
    if n <= 0: return {"labeling": []}
    k, tv = int(meta["span"]) + 1, {lit for lit in model_lits if lit > 0}
    return {"labeling": [next((c for c in range(k) if b + c in tv), 0) if b >= 0 else 0 for b in meta["x_start"]]}
