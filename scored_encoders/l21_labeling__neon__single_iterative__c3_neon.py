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
    if m <= 8:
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
    if k == m - 1:
        clauses.append([-lit for lit in lits])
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


def _add_lt(xu: list[int], xv: list[int], clauses: list[list[int]], new_var, step: int = 1) -> None:
    k = len(xu)
    for c in range(min(step, k)):
        clauses.append([-xv[c]])
    for a in range(max(0, k - step), k):
        clauses.append([-xu[a]])
    hi = k - 1 - step
    if hi <= 0:
        return
    if k <= 12:
        for a in range(hi + 1):
            nxa = -xu[a]
            for b in range(step, a + step):
                clauses.append([nxa, -xv[b]])
        return
    ge = [0] + [new_var() for _ in range(hi)]
    clauses.append([-xu[hi], ge[hi]])
    for c in range(hi - 1, 0, -1):
        clauses.append([-ge[c + 1], ge[c]])
        clauses.append([-xu[c], ge[c]])
    for c in range(1, hi + 1):
        clauses.append([-ge[c], -xv[c + step - 1]])


def _greedy_g2_clique(init_mask: int, cand: int, adj12: list[int], min_sz: int) -> int:
    cmask, csz = init_mask, _popcount(init_mask)
    while cand:
        if csz + _popcount(cand) < min_sz:
            return 0
        best_u, best_d, tmp = -1, -1, cand
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            d = _popcount(cand & adj12[u])
            if d > best_d:
                best_d, best_u = d, u
            tmp ^= lsb
        cmask |= 1 << best_u
        csz += 1
        cand &= adj12[best_u]
    return cmask if csz >= min_sz else 0


def _find_aut(m: int, ladj: list[int], lnbrs: list[list[int]], fixed: list[int], a: int, b: int, prev_orbs: list[set[int]]) -> list[int] | None:
    cA, cB = [0] * m, [0] * m
    for idx, oi in enumerate(prev_orbs):
        bit = 1 << idx
        for v in oi:
            cA[v] |= bit
            cB[v] |= bit
    if cA[a] != cB[b]:
        return None
    tag = (1 << len(prev_orbs)) + 1
    for v in fixed:
        cA[v] = cB[v] = tag
        tag += 1
    cA[a] = cB[b] = tag
    tag += 1
    for _ in range(24):
        prev_nc = -1
        while True:
            kA = [(cA[v], tuple(sorted(cA[u] for u in lnbrs[v]))) for v in range(m)]
            kB = [(cB[v], tuple(sorted(cB[u] for u in lnbrs[v]))) for v in range(m)]
            uA = sorted(set(kA))
            if uA != sorted(set(kB)):
                return None
            nc = len(uA)
            rank = {ky: i for i, ky in enumerate(uA)}
            cA = [rank[ky] for ky in kA]
            cB = [rank[ky] for ky in kB]
            if nc == prev_nc or nc == m:
                break
            prev_nc = nc
        ba: list[list[int]] = [[] for _ in range(m)]
        bb: list[list[int]] = [[] for _ in range(m)]
        for v in range(m):
            ba[cA[v]].append(v)
            bb[cB[v]].append(v)
        pick, psz = -1, m + 1
        for cid in range(m):
            la = len(ba[cid])
            if la != len(bb[cid]):
                return None
            if 1 < la < psz:
                pick, psz = cid, la
        if pick < 0:
            perm = [0] * m
            for cid in range(m):
                if ba[cid]:
                    perm[ba[cid][0]] = bb[cid][0]
            if perm[a] != b or any(perm[v] != v for v in fixed):
                return None
            if any(perm[v] not in oi for oi in prev_orbs for v in oi):
                return None
            for v in range(m):
                pv = perm[v]
                if len(lnbrs[v]) != len(lnbrs[pv]) or any(not ((ladj[pv] >> perm[u]) & 1) for u in lnbrs[v]):
                    return None
            return perm
        va = ba[pick][0]
        vb = va if va in bb[pick] else bb[pick][0]
        cA[va] = cB[vb] = m + tag
        tag += 1
    return None


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n, span = int(instance["n"]), int(instance["span"])
    if n <= 0:
        return 1, [[1]], {"n": 0, "span": span, "x_start": []}
    if span < 0:
        return 1, [[1], [-1]], {"n": n, "span": span, "x_start": []}
    adj1 = [0] * n
    for edge in instance["edges"]:
        u, v = int(edge[0]), int(edge[1])
        if 0 <= u < n and 0 <= v < n and u != v:
            adj1[u] |= 1 << v
            adj1[v] |= 1 << u
    nbrs = [list(_iter_bits(adj1[v])) for v in range(n)]
    deg = [len(nbrs[v]) for v in range(n)]
    edges = [(u, v) for u in range(n) for v in nbrs[u] if v > u]
    if span == 0:
        clauses = [[v + 1] for v in range(n)] + [[-(u + 1), -(v + 1)] for u, v in edges]
        return n, clauses, {"n": n, "span": 0, "x_start": [v + 1 for v in range(n)]}

    k, nvars, clauses = span + 1, 0, []

    def new_var() -> int:
        nonlocal nvars
        nvars += 1
        return nvars

    def mk_or(verts: list[int]) -> list[int]:
        y = [new_var() for _ in range(k)]
        for c in range(k):
            yc = y[c]
            clauses.append([-yc] + [x_vars[u][c] for u in verts])
            for u in verts:
                clauses.append([-x_vars[u][c], yc])
        return y

    # 1. Direct x[v,c], 2-window p[v,c] <=> (x[v,c] | x[v,c+1]), and parity ALO/AMO.
    x_start = [-1] * n
    x_vars: list[list[int] | None] = [None] * n
    p_vars: list[list[int] | None] = [None] * n
    for v in range(n):
        if deg[v] == 0:
            continue
        x_start[v] = nvars + 1
        xv, pv = [new_var() for _ in range(k)], [new_var() for _ in range(span)]
        x_vars[v], p_vars[v] = xv, pv
        for c in range(span):
            pvc = pv[c]
            clauses.append([-xv[c], pvc])
            clauses.append([-xv[c + 1], pvc])
            clauses.append([-pvc, xv[c], xv[c + 1]])
        even = [pv[c] for c in range(0, span, 2)] + ([xv[span]] if span % 2 == 0 else [])
        odd = [xv[0]] + [pv[c] for c in range(1, span, 2)] + ([xv[span]] if span % 2 == 1 else [])
        clauses.append(even)
        clauses.append(odd)
        _add_amo(even, clauses, new_var)
        _add_amo(odd, clauses, new_var)
    if nvars == 0:
        clauses.append([new_var()])
        return nvars, clauses, {"n": n, "span": span, "x_start": x_start}

    # 2. Distance-1: |f(u) - f(v)| >= 2 <=> forall c in 0..span-1, ~(p[u,c] & p[v,c]).
    for u, v in edges:
        pu, pv = p_vars[u], p_vars[v]
        for c in range(span):
            clauses.append([-pu[c], -pv[c]])

    # 3. Distance-2: f(u) != f(v) for dist(u,v) == 2 (direct binary or Sinz AMO cover).
    adj12, adj2 = [0] * n, [0] * n
    for v in range(n):
        if deg[v] == 0:
            continue
        m = adj1[v]
        for u in nbrs[v]:
            m |= adj1[u]
        m &= ~(1 << v)
        adj12[v], adj2[v] = m, m & ~adj1[v]
    uncov = list(adj2)
    if sum(_popcount(m) for m in adj2) // 2 * k > 60000:
        for w in sorted(range(n), key=lambda v: (-deg[v], v)):
            if deg[w] < 9:
                break
            nw, mw = nbrs[w], adj1[w]
            if sum(_popcount(uncov[u] & mw) for u in nw) // 2 > 3 * deg[w]:
                for c in range(k):
                    _add_amo([x_vars[u][c] for u in nw], clauses, new_var)
                for u in nw:
                    uncov[u] &= ~mw
    for u in range(n):
        xu = x_vars[u]
        if xu is not None:
            for d in _iter_bits(uncov[u] >> (u + 1)):
                xv = x_vars[u + 1 + d]
                for c in range(k):
                    clauses.append([-xu[c], -xv[c]])

    # 4. Neighborhood domain pruning, exact bijection (deg == span - 1), and AMK on unused labels.
    avail = [k - ((1 if c > 0 else 0) + 1 + (1 if c < span else 0)) for c in range(k)]
    handled_nh: list[int] = []
    for w in range(n):
        d = deg[w]
        if d == 0:
            continue
        xw = x_vars[w]
        for c in range(k):
            if d > avail[c]:
                clauses.append([-xw[c]])
        if d >= span - 1:
            handled_nh.append((1 << w) | adj1[w])
        if span >= 2 and d == span - 1:
            nw = nbrs[w]
            for c2 in range(k):
                in0, in_hi = c2 >= 2, c2 <= span - 2
                if in0 or in_hi:
                    lits = [x_vars[u][c2] for u in nw]
                    clauses.append(lits if (in0 and in_hi) else ([-xw[0]] + lits if in0 else [-xw[span]] + lits))
    used_aux = 0
    cand_w = [w for w in range(n) if deg[w] >= 2 and 3 <= k - deg[w] <= (5 if n * k <= 3000 else 4)]
    cand_w.sort(key=lambda w: (k - deg[w], -deg[w], w))
    for w in cand_w:
        b = k - deg[w]
        est = (b + 1) * k
        if used_aux + est > (45000 if b == 3 else (20000 if b == 4 else 15000)):
            continue
        used_aux += est
        handled_nh.append((1 << w) | adj1[w])
        xw, pw, yw = x_vars[w], p_vars[w], mk_or(nbrs[w])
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

    # 5. Polynomial-time G^2-cliques and maximal bicliques with join separation and AMK surjectivity.
    if span >= 2 and n >= 4:
        min_clq = min(k, max(4, k - 2))
        seeds = sorted((v for v in range(n) if deg[v] >= 1), key=lambda v: (-_popcount(adj12[v]), -deg[v], v))
        found, seen_b = set(), set()
        for v in seeds[: n if n <= 80 else 48]:
            c1 = _greedy_g2_clique(1 << v, adj12[v], adj12, min_clq)
            if c1:
                found.add(c1)
            cand = adj2[v]
            for u in nbrs[v]:
                cand &= adj12[u]
                if not cand:
                    break
            c2 = _greedy_g2_clique((1 << v) | adj1[v], cand, adj12, min_clq)
            if c2:
                found.add(c2)
            if len(seen_b) < 512:
                av = adj1[v]
                for d in _iter_bits(adj2[v] >> (v + 1)):
                    b0 = av & adj1[v + 1 + d]
                    if _popcount(b0) < 2 or b0 in seen_b:
                        continue
                    seen_b.add(b0)
                    a_m, b_m = -1, -1
                    for w in _iter_bits(b0):
                        a_m &= adj1[w]
                    for w in _iter_bits(a_m):
                        b_m &= adj1[w]
                    seen_b.add(b_m)
                    if _popcount(a_m) + _popcount(b_m) >= min_clq:
                        found.add(a_m | b_m)
        e_seeds = [(_popcount(adj12[u] & adj12[v]), u, v) for u, v in edges if 2 + _popcount(adj12[u] & adj12[v]) >= min_clq]
        e_seeds.sort(key=lambda t: (-t[0], t[1], t[2]))
        for _, u, v in e_seeds[:48]:
            c3 = _greedy_g2_clique((1 << u) | (1 << v), adj12[u] & adj12[v], adj12, min_clq)
            if c3:
                found.add(c3)

        def split_join(cmask: int, v0c: int) -> tuple[int, int]:
            ca, q = 1 << v0c, [v0c]
            while q:
                nn = (cmask & ~ca) & ~adj1[q.pop()]
                if nn:
                    ca |= nn
                    q.extend(_iter_bits(nn))
            return ca, cmask & ~ca

        def emit_join_or(al: list[int], bl: list[int], need_yc: bool) -> list[int]:
            ya, yb = mk_or(al), mk_or(bl)
            for c in range(span):
                clauses.append([-ya[c], -yb[c + 1]])
                clauses.append([-yb[c], -ya[c + 1]])
            if not need_yc:
                for c in range(k):
                    clauses.append([ya[c], yb[c]])
                    clauses.append([-ya[c], -yb[c]])
                return []
            yc = [new_var() for _ in range(k)]
            for c in range(k):
                clauses.append([-yc[c], ya[c], yb[c]])
                clauses.append([-ya[c], yc[c]])
                clauses.append([-yb[c], yc[c]])
                clauses.append([-ya[c], -yb[c]])
            return yc

        kept_full, kept_near, cnt_k1, cnt_k2 = set(), [], 0, 0
        for sz, cmask in sorted(((_popcount(m), m) for m in found), key=lambda t: (-t[0], t[1])):
            if any((cmask & nh) == cmask for nh in handled_nh):
                continue
            verts = list(_iter_bits(cmask))
            ca, cb = split_join(cmask, verts[0])
            is_join = bool(cb and _popcount(ca) >= 2 and _popcount(cb) >= 2)
            if sz >= k:
                if is_join and k >= 4 and used_aux + 2 * k <= 55000:
                    al, bl = list(_iter_bits(ca)), list(_iter_bits(cb))
                    ta = min(len(al), k - 2)
                    al, bl = al[:ta], bl[: k - ta]
                    smask = sum(1 << u for u in al) | sum(1 << u for u in bl)
                    if smask in kept_full or len(kept_full) >= 12:
                        continue
                    kept_full.add(smask)
                    used_aux += 2 * k
                    emit_join_or(al, bl, False)
                else:
                    sub = verts[:k]
                    smask = sum(1 << u for u in sub)
                    if smask in kept_full or len(kept_full) >= 12:
                        continue
                    kept_full.add(smask)
                    for c in range(k):
                        clauses.append([x_vars[u][c] for u in sub])
            elif sz == k - 1 and sz >= 4 and cnt_k1 < 12:
                if any(_popcount(pm & cmask) >= sz - 1 for pm in kept_near) or used_aux + 3 * k > 55000:
                    continue
                cnt_k1 += 1
                kept_near.append(cmask)
                used_aux += 3 * k if is_join else k + (0 if k <= 8 else k)
                yc = emit_join_or(list(_iter_bits(ca)), list(_iter_bits(cb)), True) if is_join else mk_or(verts)
                _add_amo([-v for v in yc], clauses, new_var)
            elif sz == k - 2 and (sz >= 5 or (is_join and sz >= 4)) and cnt_k2 < 6:
                if any(_popcount(pm & cmask) >= sz - 1 for pm in kept_near) or used_aux + (4 if is_join else 3) * k > 55000:
                    continue
                used_aux += (4 if is_join else 3) * k
                cnt_k2 += 1
                kept_near.append(cmask)
                yc = emit_join_or(list(_iter_bits(ca)), list(_iter_bits(cb)), True) if is_join else mk_or(verts)
                _add_atmost([-v for v in yc], 2, clauses, new_var)

    # 6. Provably sound per-component symmetry breaking: label reversal + 2-level Stab(v0) chain + twins.
    seen, mid = [False] * n, span // 2
    for start in range(n):
        if seen[start] or deg[start] == 0:
            continue
        comp, seen[start], head = [start], True, 0
        while head < len(comp):
            for u in nbrs[comp[head]]:
                if not seen[u]:
                    seen[u] = True
                    comp.append(u)
            head += 1
        comp.sort()
        tw_groups: list[tuple[list[int], int]] = []
        t_of: dict[int, tuple[list[int], int]] = {}
        for step, key_fn in ((1, lambda v: adj1[v]), (2, lambda v: adj1[v] | (1 << v))):
            grps: dict[int, list[int]] = {}
            for v in comp:
                if v not in t_of:
                    grps.setdefault(key_fn(v), []).append(v)
            for grp in grps.values():
                if len(grp) >= 2:
                    tw_groups.append((grp, step))
                    for v in grp:
                        t_of[v] = (grp, step)
        for v in comp:
            if v not in t_of:
                t_of[v] = ([v], 1)
        v0 = max(comp, key=lambda v: (deg[v], sum(deg[u] for u in nbrs[v]), -v))
        t0, s0 = t_of[v0]
        if len(t0) >= 2:
            lim = (span - s0 * (len(t0) - 1)) // 2
            for c in range(max(0, lim + 1), k):
                clauses.append([-x_vars[t0[0]][c]])
            _add_lt(x_vars[t0[0]], x_vars[t0[-1]][::-1], clauses, new_var, 0)
        else:
            for c in range(mid + 1, k):
                clauses.append([-x_vars[v0][c]])
            non_tw = [u for u in nbrs[v0] if len(t_of[u][0]) == 1]
            v1 = max(non_tw or nbrs[v0], key=lambda u: (deg[u], sum(deg[z] for z in nbrs[u]), -u))
            orb0_sz = 1
            if 1 <= len(non_tw) <= 12 and len(comp) <= 256:
                loc = {v: i for i, v in enumerate(comp)}
                m = len(comp)
                lnbrs = [[loc[u] for u in nbrs[v]] for v in comp]
                ladj = [sum(1 << j for j in lnbrs[i]) for i in range(m)]
                fixed, prev_orbs, budget = [loc[v0]], [], [64]

                def run_orbits(cand: list[int], track_v1: bool) -> None:
                    nonlocal orb0_sz
                    while cand and budget[0] > 0:
                        ui = cand.pop(0)
                        gens, orb = [], {ui}
                        for wi in cand:
                            if wi not in orb and budget[0] > 0:
                                budget[0] -= 1
                                p = _find_aut(m, ladj, lnbrs, fixed, ui, wi, prev_orbs)
                                if p is not None:
                                    gens.append(p)
                                    q = list(orb)
                                    while q:
                                        cur = q.pop()
                                        for g in gens:
                                            nx = g[cur]
                                            if nx not in orb:
                                                orb.add(nx)
                                                q.append(nx)
                        if track_v1 and ui == loc[v1]:
                            orb0_sz = len(orb)
                            if span % 2 == 0 and deg[v0] < span - 1:
                                fixed.append(ui)
                        if len(orb) >= 2:
                            if ui not in fixed:
                                fixed.append(ui)
                            prev_orbs.append(orb)
                            gu = comp[ui]
                            for c in range(max(0, span - len(orb) + 2), k):
                                clauses.append([-x_vars[gu][c]])
                            for wi in sorted(orb):
                                if wi != ui:
                                    gw = comp[wi]
                                    _add_lt(x_vars[gu], x_vars[gw], clauses, new_var, 2 if (adj1[gu] >> gw) & 1 else 1)
                            cand = [x for x in cand if x in orb] + [x for x in cand if x not in orb]

                if len(non_tw) >= 2:
                    run_orbits([loc[v1]] + [loc[u] for u in non_tw if u != v1], True)
                if budget[0] > 0 and len(comp) <= 160:
                    for uf in [v1] + [u for u in non_tw if u != v1]:
                        luf = loc[uf]
                        if luf not in fixed:
                            fixed.append(luf)
                        cand2 = [loc[x] for x in nbrs[uf] if ((adj2[v0] >> x) & 1) and len(t_of[x][0]) == 1 and loc[x] not in fixed]
                        if 2 <= len(cand2) <= 10 and budget[0] > 0:
                            run_orbits(cand2, False)
            if span % 2 == 0 and deg[v0] < span - 1:
                if non_tw:
                    lim = (span - orb0_sz - 2) // 2
                    for c in range(max(0, lim + 1), k):
                        clauses.append([-x_vars[v0][mid], -x_vars[v1][c]])
                else:
                    t1, s1 = t_of[v1]
                    lim = (span - s1 * len(t1) - (2 if s1 == 1 else 0)) // 2
                    for c in range(max(0, lim + 1), k):
                        clauses.append([-x_vars[v0][mid], -x_vars[t1[0]][c]])
        for grp, step in tw_groups:
            kg = len(grp)
            for idx, u in enumerate(grp):
                xu = x_vars[u]
                for c in range(min(step * idx, k)):
                    clauses.append([-xu[c]])
                for c in range(max(0, span - step * (kg - 1 - idx) + 1), k):
                    clauses.append([-xu[c]])
            for idx in range(kg - 1):
                _add_lt(x_vars[grp[idx]], x_vars[grp[idx + 1]], clauses, new_var, step)
    return nvars, clauses, {"n": n, "span": span, "x_start": x_start}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    n = int(meta["n"])
    if n <= 0:
        return {"labeling": []}
    k, x_start = int(meta["span"]) + 1, meta["x_start"]
    true_vars = {lit for lit in model_lits if lit > 0}
    labeling = [0] * n
    for v in range(n):
        base = x_start[v]
        if base >= 0:
            for c in range(k):
                if (base + c) in true_vars:
                    labeling[v] = c
                    break
    return {"labeling": labeling}
