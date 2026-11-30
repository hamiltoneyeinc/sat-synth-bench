from collections import defaultdict, deque

_pop = int.bit_count if hasattr(int, "bit_count") else (lambda x: bin(x).count("1"))


def _bits(m: int):
    while m:
        lsb = m & -m
        yield lsb.bit_length() - 1
        m ^= lsb


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n: int = instance["n"]
    if n <= 0:
        return 0, [], {"n": 0, "v_info": []}
    lists = [sorted(set(lst)) for lst in instance["lists"]]
    if any(not lst for lst in lists) or any(u == v for u, v in instance["edges"]):
        return 1, [[1], [-1]], {"n": n, "v_info": []}
    edges = sorted({(u, v) if u < v else (v, u) for u, v in instance["edges"]})
    adj: list[list[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    c2i: dict[int, int] = {}
    i2c: list[int] = []
    eff_mask = [0] * n
    for v, lst in enumerate(lists):
        for c in lst:
            ci = c2i.setdefault(c, len(i2c))
            if ci == len(i2c):
                i2c.append(c)
            eff_mask[v] |= 1 << ci

    next_var, clauses, seen_small = 1, [], set()

    def new_var() -> int:
        nonlocal next_var
        v_id = next_var
        next_var += 1
        return v_id

    def add_clause(cl: list[int]) -> None:
        m = len(cl)
        if m <= 2:
            key = (cl[0],) if m == 1 else ((cl[0], cl[1]) if cl[0] < cl[1] else (cl[1], cl[0]))
            if key in seen_small:
                return
            seen_small.add(key)
        clauses.append(cl)

    def induced(nodes: list[int], lms: list[int], shared: bool) -> tuple[list[list[int]], list[int]]:
        pos = {v: i for i, v in enumerate(nodes)}
        al = [
            [j for u in adj[v] if (j := pos.get(u)) is not None and (not shared or (lms[i] & lms[j]))]
            for i, v in enumerate(nodes)
        ]
        return al, [sum(1 << j for j in a) for a in al]

    def peel(adj_l: list[list[int]], masks: list[int], dead: list[bool], orig: list[int]) -> None:
        q = deque(i for i in range(len(masks)) if not dead[i])
        in_q = [not d for d in dead]
        while q:
            i = q.popleft()
            in_q[i] = False
            if dead[i]:
                continue
            lm, nbr_u, edeg = masks[i], 0, 0
            for u in adj_l[i]:
                if not dead[u] and (inter := masks[u] & lm):
                    nbr_u |= inter
                    edeg += 1
            if priv := lm & ~nbr_u:
                dead[i] = True
                add_clause([lit_map[orig[i]][i2c[(priv & -priv).bit_length() - 1]]])
            elif edeg < _pop(lm):
                dead[i] = True
            else:
                continue
            for u in adj_l[i]:
                if not dead[u] and not in_q[u] and (masks[u] & lm):
                    in_q[u] = True
                    q.append(u)

    def apply_dominance(nodes: list[int], lms: list[int]) -> tuple[list[int], list[int]]:
        m = len(nodes)
        if m < 2:
            return nodes, lms
        al, am = induced(nodes, lms, True)
        deg, parent, twins = [len(a) for a in al], [-1] * m, defaultdict(list)
        for i in range(m):
            twins[(am[i], lms[i])].append(i)
        for grp in twins.values():
            for i in grp[1:]:
                parent[i] = grp[0]
        if m <= 2000:
            dk, checks = [(deg[i], -_pop(lms[i]), -i) for i in range(m)], 0
            for i in range(m):
                if checks >= 150000:
                    break
                if parent[i] != -1 or deg[i] == 0:
                    continue
                am_i, lm_i, dk_i = am[i], lms[i], dk[i]
                w = min(al[i], key=lambda x: ((lms[x] & lm_i) != lm_i, deg[x]))
                for u in al[w]:
                    checks += 1
                    if (
                        u != i
                        and dk[u] > dk_i
                        and not ((am_i >> u) & 1)
                        and (lms[u] & lm_i) == lms[u]
                        and not any(lms[x] & lms[u] for x in _bits(am_i & ~am[u]))
                    ):
                        parent[i] = u
                        break
                    if checks >= 150000:
                        break
        for i in range(m):
            r = i
            while parent[r] != -1:
                r = parent[r]
            if r != i:
                lu, lv = lit_map[nodes[r]], lit_map[nodes[i]]
                for ci in _bits(lms[r]):
                    c = i2c[ci]
                    add_clause([-lu[c], lv[c]])
                    add_clause([-lv[c], lu[c]])
                for ci in _bits(lms[i] & ~lms[r]):
                    add_clause([-lv[i2c[ci]]])
        keep_i = [i for i in range(m) if parent[i] == -1]
        return [nodes[i] for i in keep_i], [lms[i] for i in keep_i]

    # 1. Primary variables, ALO, and compact AMO
    lit_map: list[dict[int, int]] = [{} for _ in range(n)]
    v_info: list[list] = []
    for v, L in enumerate(lists):
        k = len(L)
        if k <= 2:
            var = new_var()
            lit_map[v] = {L[0]: var} if k == 1 else {L[0]: var, L[1]: -var}
            v_info.append([1, var, L[0]] if k == 1 else [2, var, L[0], L[1]])
            if k == 1:
                add_clause([var])
        else:
            start, next_var = next_var, next_var + k
            lits = list(range(start, next_var))
            lit_map[v] = dict(zip(L, lits))
            v_info.append([3, start, L])
            add_clause(lits)
            if k <= 6:
                for i in range(k):
                    for j in range(i + 1, k):
                        add_clause([-lits[i], -lits[j]])
            else:
                prev = lits[0]
                for li in lits[1:-2]:
                    s = new_var()
                    add_clause([-prev, s])
                    add_clause([-li, s])
                    add_clause([-prev, -li])
                    prev = s
                add_clause([-prev, -lits[-2]])
                add_clause([-prev, -lits[-1]])
                add_clause([-lits[-2], -lits[-1]])
    meta = {"n": n, "v_info": v_info}

    # 2. Edge conflict clauses
    for u, v in edges:
        lu, lv = (lit_map[u], lit_map[v]) if len(lit_map[u]) <= len(lit_map[v]) else (lit_map[v], lit_map[u])
        for c, lit_u in lu.items():
            if (lit_v := lv.get(c)) is not None:
                add_clause([-lit_u, -lit_v])

    # 3. Forced singleton propagation + iterative peeling
    in_F = [False] * n
    uq = deque(v for v in range(n) if _pop(eff_mask[v]) == 1)
    while uq:
        u = uq.popleft()
        if in_F[u]:
            continue
        if eff_mask[u] == 0:
            return next_var - 1, clauses, meta
        ci = eff_mask[u].bit_length() - 1
        c, in_F[u] = i2c[ci], True
        add_clause([lit_map[u][c]])
        for w in adj[u]:
            if (eff_mask[w] >> ci) & 1:
                add_clause([-lit_map[w][c]])
                eff_mask[w] ^= 1 << ci
                cnt = _pop(eff_mask[w])
                if cnt == 0:
                    return next_var - 1, clauses, meta
                if cnt == 1 and not in_F[w]:
                    uq.append(w)
    peel(adj, eff_mask, in_F, list(range(n)))
    rem_nodes = [v for v in range(n) if not in_F[v]]
    if not (R := len(rem_nodes)):
        return next_var - 1, clauses, meta

    # 4. Generalized non-adjacent vertex dominance on color-active G_rem
    core_nodes, core_lm = apply_dominance(rem_nodes, [eff_mask[v] for v in rem_nodes])
    if not (C := len(core_nodes)):
        return next_var - 1, clauses, meta
    core_adj, core_adj_mask = induced(core_nodes, core_lm, True)

    # 5. Hall-tight & almost-tight cliques + dynamic K2/K3 cascade + implied propagation
    col_mask: dict[int, int] = defaultdict(int)
    le3_mask = sum(1 << i for i in range(C) if _pop(core_lm[i]) <= 3)
    live_mask = (1 << C) - 1
    for i, m in enumerate(core_lm):
        for ci in _bits(m):
            col_mask[ci] |= 1 << i
    forced_core, prop_changed = [False] * C, False
    seen_clq, seen_almost, seen_aloc = set(), set(), set()
    tight_cnt = almost_cnt = 0

    def queue_tight(clq: list[int], forb: list[tuple[int, int]], forc: list[tuple[int, int]]) -> None:
        nonlocal tight_cnt
        cmask = 0
        for idx in clq:
            cmask |= core_lm[idx]
        cnt_c = _pop(cmask)
        if cnt_c > len(clq):
            return
        if cnt_c < len(clq):
            sub, sub_m = [], 0
            for idx in clq:
                sub.append(idx)
                sub_m |= core_lm[idx]
                if _pop(sub_m) == len(sub):
                    clq, cmask = sub, sub_m
                    break
            else:
                return
        key = tuple((i, core_lm[i]) for i in sorted(clq))
        if key in seen_clq:
            return
        seen_clq.add(key)
        tight_cnt += 1
        cm = sum(1 << idx for idx in clq)
        for ci in _bits(cmask):
            c = i2c[ci]
            members = [idx for idx in clq if (core_lm[idx] >> ci) & 1]
            if len(members) == 1:
                forc.append((members[0], ci))
            else:
                cl = [lit_map[core_nodes[idx]][c] for idx in members]
                if len(cl) <= 2:
                    add_clause(cl)
                else:
                    ak = tuple(sorted(cl))
                    if ak not in seen_aloc:
                        seen_aloc.add(ak)
                        add_clause(cl)
            common = col_mask[ci] & ~cm
            for idx in members:
                common &= core_adj_mask[idx]
            forb.extend((w, ci) for w in _bits(common))

    def emit_tight(clq: list[int]) -> bool:
        nonlocal prop_changed, le3_mask, live_mask
        forb: list[tuple[int, int]] = []
        forc: list[tuple[int, int]] = []
        queue_tight(clq, forb, forc)
        while forb or forc:
            while forc:
                u, ci = forc.pop()
                add_clause([lit_map[core_nodes[u]][i2c[ci]]])
                if not ((core_lm[u] >> ci) & 1):
                    return False
                if forced_core[u]:
                    continue
                forced_core[u] = prop_changed = True
                rem_c, core_lm[u], bit_u = core_lm[u] ^ (1 << ci), 1 << ci, 1 << u
                le3_mask &= ~bit_u
                live_mask &= ~bit_u
                for oc in _bits(rem_c):
                    col_mask[oc] &= ~bit_u
                forb.extend((w, ci) for w in core_adj[u] if (core_lm[w] >> ci) & 1)
            if forb:
                w, ci = forb.pop()
                if not ((core_lm[w] >> ci) & 1):
                    continue
                prop_changed = True
                add_clause([-lit_map[core_nodes[w]][i2c[ci]]])
                core_lm[w] ^= 1 << ci
                col_mask[ci] &= ~(1 << w)
                cnt = _pop(core_lm[w])
                if cnt == 0:
                    return False
                if cnt == 1:
                    le3_mask &= ~(1 << w)
                    forc.append((w, core_lm[w].bit_length() - 1))
                elif cnt <= 3:
                    le3_mask |= 1 << w
                    if tight_cnt < 2500:
                        if cnt == 2:
                            for u in core_adj[w]:
                                if not forced_core[u] and core_lm[u] == core_lm[w] and tight_cnt < 2500:
                                    queue_tight([u, w], forb, forc)
                        nbrs = core_adj_mask[w] & le3_mask
                        if _pop(nbrs) <= 24:
                            lmw = core_lm[w]
                            for u in _bits(nbrs):
                                if tight_cnt >= 2500:
                                    break
                                if _pop(lmuw := lmw | core_lm[u]) == 3:
                                    for d in _bits(nbrs & core_adj_mask[u]):
                                        if d > u and not (core_lm[d] & ~lmuw):
                                            queue_tight([w, u, d], forb, forc)
                                            if tight_cnt >= 2500:
                                                break
        return True

    def emit_almost(clq: list[int]) -> bool:
        nonlocal almost_cnt
        if almost_cnt >= 4000:
            return True
        s1 = s2 = 0
        for idx in clq:
            s2 |= s1 & core_lm[idx]
            s1 |= core_lm[idx]
        if _pop(s1) != len(clq) + 1:
            return True
        uniq = s1 & ~s2
        for idx in clq:
            if (u := core_lm[idx] & uniq) and (u & (u - 1)):
                return emit_tight([x for x in clq if x != idx])
        akey = tuple(sorted(clq))
        if akey in seen_almost:
            return True
        seen_almost.add(akey)
        cm = sum(1 << idx for idx in clq)
        groups: list[list[tuple[int, int]]] = []
        for ci in _bits(s1):
            c = i2c[ci]
            members = [idx for idx in clq if (core_lm[idx] >> ci) & 1]
            if len(members) == 1:
                idx = members[0]
                if not forced_core[idx]:
                    groups.append([(idx, lit_map[core_nodes[idx]][c])])
            else:
                common = col_mask[ci] & ~cm
                for idx in members:
                    common &= core_adj_mask[idx]
                if common:
                    gl = []
                    for w in _bits(common):
                        gl.append((w, -lit_map[core_nodes[w]][c]))
                        if len(gl) >= 6:
                            break
                    groups.append(gl)
        for i in range(len(groups)):
            for j in range(i + 1, len(groups)):
                for v1, l1 in groups[i]:
                    for v2, l2 in groups[j]:
                        if v1 != v2:
                            add_clause([l1, l2])
                            almost_cnt += 1
                            if almost_cnt >= 4000:
                                return True
        return True

    tri_checks = 0
    for a in range(C):
        if tight_cnt >= 2500 or not (2 <= _pop(core_lm[a]) <= 3):
            continue
        for b in core_adj[a]:
            if b <= a or tight_cnt >= 2500 or _pop(core_lm[b]) <= 1:
                continue
            cnt_ab = _pop(lmab := core_lm[a] | core_lm[b])
            if cnt_ab == 2:
                if not emit_tight([a, b]):
                    return next_var - 1, clauses, meta
                if _pop(core_lm[a]) <= 1:
                    break
                if _pop(core_lm[b]) <= 1:
                    continue
                cnt_ab = _pop(lmab := core_lm[a] | core_lm[b])
            if cnt_ab <= 3 and tri_checks < 100000 and tight_cnt < 2500:
                for off in _bits((core_adj_mask[a] & core_adj_mask[b] & le3_mask) >> (b + 1)):
                    d = b + 1 + off
                    tri_checks += 1
                    if _pop(core_lm[d]) >= 2 and (cabd := _pop(lmab | core_lm[d])) in (3, 4):
                        if not (emit_tight([a, b, d]) if cabd == 3 else emit_almost([a, b, d])):
                            return next_var - 1, clauses, meta
                        if _pop(core_lm[a]) <= 1 or _pop(core_lm[b]) <= 1 or _pop(lmab := core_lm[a] | core_lm[b]) > 3:
                            break
                    if tri_checks >= 100000 or tight_cnt >= 2500:
                        break
                if _pop(core_lm[a]) <= 1:
                    break

    clq_checks = 0
    for seed in sorted(range(C), key=lambda i: (_pop(core_lm[i]), -len(core_adj[i]), i))[:350]:
        if clq_checks >= 200000 or tight_cnt >= 2500 or _pop(core_lm[seed]) <= 1:
            continue
        used_nbrs = 0
        for _ in range(3):
            cands = core_adj_mask[seed] & live_mask & ~used_nbrs
            if not cands or clq_checks >= 200000 or tight_cnt >= 2500 or _pop(core_lm[seed]) <= 1:
                break
            K, cm = [seed], core_lm[seed]
            while cands and clq_checks < 200000 and _pop(cm) <= len(K) + _pop(cands):
                zmask, pool = 0, []
                for w in _bits(cands):
                    if not forced_core[w]:
                        pool.append(w)
                        if not (core_lm[w] & ~cm):
                            zmask |= 1 << w
                clq_checks += len(pool) + 1
                if not pool:
                    break
                if zmask:
                    bw = min(_bits(zmask), key=lambda w: (-_pop(core_adj_mask[w] & zmask), -_pop(core_adj_mask[w] & cands), w))
                else:
                    bw = min(pool, key=lambda w: (_pop(core_lm[w] & ~cm), -_pop(core_adj_mask[w] & cands), w))
                K.append(bw)
                cm |= core_lm[bw]
                cands &= core_adj_mask[bw] & live_mask
                if len(K) >= 2 and (ccm := _pop(cm)) <= len(K) + 1 and (ccm <= len(K) or len(K) <= 12):
                    if not (emit_tight(K) if ccm <= len(K) else emit_almost(K)):
                        return next_var - 1, clauses, meta
                    if tight_cnt >= 2500 or forced_core[seed]:
                        break
                    cm = 0
                    for idx in K:
                        cm |= core_lm[idx]
            if len(K) < 2:
                break
            for idx in K[1:]:
                used_nbrs |= 1 << idx

    core_dead = forced_core[:]
    if prop_changed or C < R:
        peel(core_adj, core_lm, core_dead, core_nodes)
    keep = [i for i in range(C) if not core_dead[i]]
    core_nodes, core_lm = [core_nodes[i] for i in keep], [core_lm[i] for i in keep]
    if prop_changed and len(core_nodes) >= 2:
        prev_c = len(core_nodes)
        core_nodes, core_lm = apply_dominance(core_nodes, core_lm)
        if len(core_nodes) < prev_c:
            dead2 = [False] * len(core_nodes)
            al2, _ = induced(core_nodes, core_lm, True)
            peel(al2, core_lm, dead2, core_nodes)
            keep2 = [i for i in range(len(core_nodes)) if not dead2[i]]
            core_nodes, core_lm = [core_nodes[i] for i in keep2], [core_lm[i] for i in keep2]

    # 6. Component-wise exact color-equivalence & compatible true-twin symmetry breaking
    C = len(core_nodes)
    sym_adj, sym_mask = induced(core_nodes, core_lm, True)
    visited = [False] * C
    for start in range(C):
        if visited[start]:
            continue
        comp, stack, visited[start] = [], [start], True
        while stack:
            x = stack.pop()
            comp.append(x)
            for y in sym_adj[x]:
                if not visited[y]:
                    visited[y] = True
                    stack.append(y)
        if len(comp) < 2:
            continue
        comp.sort()
        foot, eq_g = defaultdict(int), defaultdict(list)
        for idx in comp:
            for ci in _bits(core_lm[idx]):
                foot[ci] |= 1 << idx
        for ci, fm in foot.items():
            eq_g[fm].append(ci)
        classes = sorted(((sorted(cols), fm) for fm, cols in eq_g.items() if len(cols) >= 2), key=lambda x: x[0][0])
        touched: set[int] = set()
        for E, U_m in classes:
            m, U_i = len(E), list(_bits(U_m))
            s = len(U_i)
            deg_U = {i: _pop(sym_mask[i] & U_m) for i in U_i}
            extra = {i: _pop(core_lm[i]) - m for i in U_i}
            zU = sum(1 << i for i in U_i if extra[i] == 0)
            best_K, best_sc, seed_lim = [], (-1, -1, -1, -1), 25 if s <= 200 else 16
            for sd in sorted(U_i, key=lambda i: (extra[i], -_pop(sym_mask[i] & zU), -deg_U[i], i))[:seed_lim]:
                K, cands = [sd], sym_mask[sd] & U_m
                while cands:
                    cz = cands & zU
                    if cz:
                        bw = min(_bits(cz), key=lambda w: (-_pop(sym_mask[w] & cz), -_pop(sym_mask[w] & cands), -deg_U[w], w))
                    else:
                        bw = min(_bits(cands), key=lambda w: (extra[w], -_pop(sym_mask[w] & cands), -deg_U[w], w))
                    K.append(bw)
                    cands &= sym_mask[bw]
                ksc = (min(m + 1, sum(extra[i] == 0 for i in K)), min(m, len(K)), -sum(extra[i] for i in K[:m]), sum(deg_U[i] for i in K))
                if ksc > best_sc:
                    best_sc, best_K = ksc, K
            best_K.sort(key=lambda i: (extra[i], -deg_U[i], i))
            Km = sum(1 << i for i in best_K)
            rest = [i for i in U_i if not ((Km >> i) & 1)]
            U_ord, pm = list(best_K), Km
            lim_p = min(s, m, 32)
            while len(U_ord) < lim_p and rest:
                nxt = min(rest, key=lambda i: (extra[i], -_pop(sym_mask[i] & pm), -deg_U[i], i))
                U_ord.append(nxt)
                pm |= 1 << nxt
                rest.remove(nxt)
            rest.sort(key=lambda i: (extra[i], -_pop(sym_mask[i] & pm), -deg_U[i], i))
            U_ord.extend(rest)
            r = 0
            while r < min(len(best_K), m) and extra[best_K[r]] == 0:
                add_clause([lit_map[core_nodes[U_ord[r]]][i2c[E[r]]]])
                touched.add(U_ord[r])
                r += 1
            for i in range(r, min(s, m - 1)):
                lui = lit_map[core_nodes[U_ord[i]]]
                touched.add(U_ord[i])
                for j in range(i + 1, m):
                    add_clause([-lui[i2c[E[j]]]])
            if (rc := m - 1 - r) > 0:
                L = s if rc * s <= 3000 else min(s, max(3 * m, 32))
                for j in range(r + 1, min(m, L)):
                    cp, cc = i2c[E[j - 1]], i2c[E[j]]
                    touched.add(U_ord[j - 1])
                    prev = lit_map[core_nodes[U_ord[j - 1]]][cp]
                    for i in range(j, L):
                        ui = core_nodes[U_ord[i]]
                        touched.add(U_ord[i])
                        add_clause([-lit_map[ui][cc], prev])
                        if i + 1 < L:
                            y, lp = new_var(), lit_map[ui][cp]
                            add_clause([-prev, y])
                            add_clause([-lp, y])
                            add_clause([-y, prev, lp])
                            prev = y
        tt: dict[tuple[int, int], list[int]] = defaultdict(list)
        for idx in comp:
            if idx not in touched:
                tt[(sym_mask[idx] | (1 << idx), core_lm[idx])].append(idx)
        for grp in tt.values():
            if (t := len(grp)) < 2:
                continue
            L_cols = [i2c[ci] for ci in _bits(core_lm[grp[0]])]
            k = len(L_cols)
            if t >= k:
                for p, c in enumerate(L_cols):
                    if t == k:
                        add_clause([lit_map[core_nodes[grp[p]]][c]])
                    else:
                        add_clause([lit_map[core_nodes[idx]][c] for idx in grp[:k]])
                        add_clause([-lit_map[core_nodes[grp[k]]][c]])
                continue
            for p, idx in enumerate(grp):
                lv = lit_map[core_nodes[idx]]
                for a in (*range(p), *range(k - t + p + 1, k)):
                    add_clause([-lv[L_cols[a]]])
            for p in range(t - 1):
                lu, lv, hi = lit_map[core_nodes[grp[p]]], lit_map[core_nodes[grp[p + 1]]], k - t + p
                prev = lu[L_cols[hi]]
                for b in range(hi - 1, p, -1):
                    add_clause([-lv[L_cols[b]], -prev])
                    if b > p + 1:
                        g = new_var()
                        add_clause([-prev, g])
                        add_clause([-lu[L_cols[b]], g])
                        prev = g
    return next_var - 1, clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    pos = {lit for lit in model_lits if lit > 0}
    return {
        "coloring": [
            e[2] if e[0] == 1 else (e[2] if e[1] in pos else e[3]) if e[0] == 2 else next((c for i, c in enumerate(e[2]) if e[1] + i in pos), e[2][0])
            for e in meta["v_info"]
        ]
    }
