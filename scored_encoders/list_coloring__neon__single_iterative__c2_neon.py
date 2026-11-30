from collections import defaultdict, deque

_popcount = int.bit_count if hasattr(int, "bit_count") else (lambda x: bin(x).count("1"))


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n: int = instance["n"]
    if n <= 0:
        return 0, [], {"n": 0, "v_info": []}
    lists: list[list[int]] = [sorted(set(lst)) for lst in instance["lists"]]
    if any(not lst for lst in lists):
        return 1, [[1], [-1]], {"n": n, "v_info": []}
    edge_set: set[tuple[int, int]] = set()
    for u, v in instance["edges"]:
        if u == v:
            return 1, [[1], [-1]], {"n": n, "v_info": []}
        edge_set.add((u, v) if u < v else (v, u))
    edges = sorted(edge_set)
    adj: list[list[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    color_to_idx: dict[int, int] = {}
    idx_to_color: list[int] = []
    eff_mask: list[int] = [0] * n
    for v in range(n):
        m = 0
        for c in lists[v]:
            ci = color_to_idx.get(c)
            if ci is None:
                ci = len(idx_to_color)
                color_to_idx[c] = ci
                idx_to_color.append(c)
            m |= 1 << ci
        eff_mask[v] = m

    next_var = 1
    clauses: list[list[int]] = []
    seen_small: set[tuple[int, ...]] = set()

    def new_var() -> int:
        nonlocal next_var
        v = next_var
        next_var += 1
        return v

    def add_clause(cl: list[int]) -> None:
        m = len(cl)
        if m == 1:
            key: tuple[int, ...] = (cl[0],)
        elif m == 2:
            a, b = cl[0], cl[1]
            key = (a, b) if a < b else (b, a)
        else:
            clauses.append(cl)
            return
        if key not in seen_small:
            seen_small.add(key)
            clauses.append(cl)

    # 1. Primary variables, ALO, and compact AMO (1-var binary for size-2 lists)
    lit_map: list[dict[int, int]] = [{} for _ in range(n)]
    v_info: list[list] = []
    for v, L in enumerate(lists):
        k = len(L)
        if k == 1:
            var = new_var()
            lit_map[v][L[0]] = var
            v_info.append([1, var, L[0]])
            add_clause([var])
        elif k == 2:
            var = new_var()
            lit_map[v][L[0]] = var
            lit_map[v][L[1]] = -var
            v_info.append([2, var, L[0], L[1]])
        else:
            start = next_var
            next_var += k
            lits = [start + i for i in range(k)]
            lm_v = lit_map[v]
            for i, c in enumerate(L):
                lm_v[c] = start + i
            v_info.append([3, start, L])
            add_clause(lits)
            if k <= 6:
                for i in range(k):
                    li = -lits[i]
                    for j in range(i + 1, k):
                        add_clause([li, -lits[j]])
            else:
                prev = lits[0]
                for i in range(1, k - 2):
                    s = new_var()
                    li = lits[i]
                    add_clause([-prev, s])
                    add_clause([-li, s])
                    add_clause([-prev, -li])
                    prev = s
                add_clause([-prev, -lits[k - 2]])
                add_clause([-prev, -lits[k - 1]])
                add_clause([-lits[k - 2], -lits[k - 1]])

    # 2. Edge conflict clauses
    for u, v in edges:
        lu, lv = lit_map[u], lit_map[v]
        if len(lu) > len(lv):
            lu, lv = lv, lu
        for c, lit_u in lu.items():
            lit_v = lv.get(c)
            if lit_v is not None:
                add_clause([-lit_u, -lit_v])

    # 3a. Forced singleton-list unit propagation on eff_mask
    in_F = [False] * n
    uq = deque(v for v in range(n) if _popcount(eff_mask[v]) == 1)
    while uq:
        u = uq.popleft()
        if in_F[u]:
            continue
        if eff_mask[u] == 0:
            return next_var - 1, clauses, {"n": n, "v_info": v_info}
        ci = (eff_mask[u] & -eff_mask[u]).bit_length() - 1
        c = idx_to_color[ci]
        in_F[u] = True
        add_clause([lit_map[u][c]])
        for w in adj[u]:
            if (eff_mask[w] >> ci) & 1:
                add_clause([-lit_map[w][c]])
                eff_mask[w] ^= 1 << ci
                cnt = _popcount(eff_mask[w])
                if cnt == 0:
                    return next_var - 1, clauses, {"n": n, "v_info": v_info}
                if cnt == 1 and not in_F[w]:
                    uq.append(w)

    # 3b. Iterative private-color + low-degree peeling
    def peel_active(m_cnt: int, adj_l: list[list[int]], masks: list[int], dead: list[bool], to_orig) -> None:
        q = deque(i for i in range(m_cnt) if not dead[i])
        in_q = [not d for d in dead]
        while q:
            i = q.popleft()
            in_q[i] = False
            if dead[i]:
                continue
            lm = masks[i]
            nbr_u = 0
            edeg = 0
            for u in adj_l[i]:
                if not dead[u]:
                    inter = masks[u] & lm
                    if inter:
                        nbr_u |= inter
                        edeg += 1
            priv = lm & ~nbr_u
            if priv:
                dead[i] = True
                add_clause([lit_map[to_orig(i)][idx_to_color[(priv & -priv).bit_length() - 1]]])
            elif edeg < _popcount(lm):
                dead[i] = True
            else:
                continue
            for u in adj_l[i]:
                if not dead[u] and not in_q[u] and (masks[u] & lm):
                    in_q[u] = True
                    q.append(u)

    peel_active(n, adj, eff_mask, in_F, lambda i: i)
    rem_nodes = [v for v in range(n) if not in_F[v]]
    R = len(rem_nodes)
    if R == 0:
        return next_var - 1, clauses, {"n": n, "v_info": v_info}

    # 4. Generalized non-adjacent vertex dominance on color-active G_rem
    rem_pos = {v: i for i, v in enumerate(rem_nodes)}
    rem_lm = [eff_mask[v] for v in rem_nodes]
    adj_rem: list[list[int]] = [[] for _ in range(R)]
    adj_rem_mask = [0] * R
    for i, v in enumerate(rem_nodes):
        m = 0
        ai = adj_rem[i]
        lmi = rem_lm[i]
        for u in adj[v]:
            j = rem_pos.get(u)
            if j is not None and (lmi & rem_lm[j]):
                ai.append(j)
                m |= 1 << j
        adj_rem_mask[i] = m
    deg_rem = [len(a) for a in adj_rem]
    parent = [-1] * R
    twin_groups: dict[tuple[int, int], list[int]] = defaultdict(list)
    for i in range(R):
        twin_groups[(adj_rem_mask[i], rem_lm[i])].append(i)
    for grp in twin_groups.values():
        if len(grp) >= 2:
            root = grp[0]
            for i in grp[1:]:
                parent[i] = root
    if R <= 2000:
        dom_key = [(deg_rem[i], -_popcount(rem_lm[i]), -i) for i in range(R)]
        checks = 0
        for i in range(R):
            if parent[i] != -1 or deg_rem[i] == 0:
                continue
            w = min(adj_rem[i], key=lambda x: deg_rem[x])
            am_i, lm_i, dk_i = adj_rem_mask[i], rem_lm[i], dom_key[i]
            for u in adj_rem[w]:
                checks += 1
                if u == i or dom_key[u] <= dk_i or ((am_i >> u) & 1):
                    continue
                lm_u = rem_lm[u]
                if (lm_u & lm_i) == lm_u:
                    diff = am_i & ~adj_rem_mask[u]
                    ok = True
                    while diff:
                        lsb = diff & -diff
                        if rem_lm[lsb.bit_length() - 1] & lm_u:
                            ok = False
                            break
                        diff ^= lsb
                    if ok:
                        parent[i] = u
                        break
                if checks >= 150000:
                    break
            if checks >= 150000:
                break
    for i in range(R):
        r = i
        while parent[r] != -1:
            r = parent[r]
        if r != i:
            lu, lv = lit_map[rem_nodes[r]], lit_map[rem_nodes[i]]
            tmp = rem_lm[r]
            while tmp:
                lsb = tmp & -tmp
                c = idx_to_color[lsb.bit_length() - 1]
                add_clause([-lu[c], lv[c]])
                add_clause([-lv[c], lu[c]])
                tmp ^= lsb
            tmp = rem_lm[i] & ~rem_lm[r]
            while tmp:
                lsb = tmp & -tmp
                add_clause([-lv[idx_to_color[lsb.bit_length() - 1]]])
                tmp ^= lsb

    core_nodes = [rem_nodes[i] for i in range(R) if parent[i] == -1]
    C = len(core_nodes)
    if C == 0:
        return next_var - 1, clauses, {"n": n, "v_info": v_info}
    core_pos = {v: i for i, v in enumerate(core_nodes)}
    core_adj: list[list[int]] = [[] for _ in range(C)]
    core_adj_mask = [0] * C
    core_lm = [eff_mask[v] for v in core_nodes]
    color_core_mask: dict[int, int] = defaultdict(int)
    le3_mask = 0
    for i, v in enumerate(core_nodes):
        m = 0
        for u in adj[v]:
            j = core_pos.get(u)
            if j is not None:
                core_adj[i].append(j)
                m |= 1 << j
        core_adj_mask[i] = m
        bit = 1 << i
        if _popcount(core_lm[i]) <= 3:
            le3_mask |= bit
        tmp = core_lm[i]
        while tmp:
            lsb = tmp & -tmp
            color_core_mask[lsb.bit_length() - 1] |= bit
            tmp ^= lsb

    # 5. Hall-tight cliques + common-neighbor pruning + implied propagation
    forced_core = [False] * C
    prop_changed = False
    seen_cliques: set[frozenset[int]] = set()
    seen_aloc: set[tuple[int, ...]] = set()
    tight_count = 0

    def propagate_core(forb: list[tuple[int, int]], forc: list[tuple[int, int]]) -> bool:
        nonlocal prop_changed, le3_mask
        while forb or forc:
            while forc:
                u, ci = forc.pop()
                add_clause([lit_map[core_nodes[u]][idx_to_color[ci]]])
                if not ((core_lm[u] >> ci) & 1):
                    return False
                if forced_core[u]:
                    continue
                forced_core[u] = True
                prop_changed = True
                rem_c = core_lm[u] ^ (1 << ci)
                core_lm[u] = 1 << ci
                bit_u = 1 << u
                le3_mask &= ~bit_u
                while rem_c:
                    lsb = rem_c & -rem_c
                    color_core_mask[lsb.bit_length() - 1] &= ~bit_u
                    rem_c ^= lsb
                for w in core_adj[u]:
                    if (core_lm[w] >> ci) & 1:
                        forb.append((w, ci))
            if forb:
                w, ci = forb.pop()
                if not ((core_lm[w] >> ci) & 1):
                    continue
                prop_changed = True
                add_clause([-lit_map[core_nodes[w]][idx_to_color[ci]]])
                core_lm[w] ^= 1 << ci
                color_core_mask[ci] &= ~(1 << w)
                cnt = _popcount(core_lm[w])
                if cnt == 0:
                    return False
                if cnt == 1:
                    forc.append((w, (core_lm[w] & -core_lm[w]).bit_length() - 1))
                elif cnt <= 3:
                    le3_mask |= 1 << w
        return True

    def emit_tight_clique(clq: list[int]) -> bool:
        nonlocal tight_count
        key = frozenset(clq)
        if key in seen_cliques:
            return True
        cmask = 0
        cm = 0
        for idx in clq:
            cmask |= core_lm[idx]
            cm |= 1 << idx
        if _popcount(cmask) != len(clq):
            return True
        seen_cliques.add(key)
        tight_count += 1
        forb: list[tuple[int, int]] = []
        forc: list[tuple[int, int]] = []
        tmp = cmask
        while tmp:
            lsb = tmp & -tmp
            ci = lsb.bit_length() - 1
            tmp ^= lsb
            c = idx_to_color[ci]
            members = [idx for idx in clq if (core_lm[idx] >> ci) & 1]
            if len(members) == 1:
                forc.append((members[0], ci))
            else:
                cl = [lit_map[core_nodes[idx]][c] for idx in members]
                if len(cl) <= 2:
                    add_clause(cl)
                else:
                    akey = tuple(sorted(cl))
                    if akey not in seen_aloc:
                        seen_aloc.add(akey)
                        add_clause(cl)
            common = color_core_mask[ci] & ~cm
            for idx in members:
                common &= core_adj_mask[idx]
                if not common:
                    break
            while common:
                wlsb = common & -common
                forb.append((wlsb.bit_length() - 1, ci))
                common ^= wlsb
        return propagate_core(forb, forc)

    tri_checks = 0
    for a in range(C):
        if tight_count >= 2000:
            break
        lma = core_lm[a]
        cnt_a = _popcount(lma)
        if cnt_a <= 1 or cnt_a > 3:
            continue
        ama = core_adj_mask[a]
        for b in core_adj[a]:
            if b <= a or tight_count >= 2000 or _popcount(core_lm[b]) <= 1:
                continue
            lmab = lma | core_lm[b]
            cnt_ab = _popcount(lmab)
            if cnt_ab == 2:
                if not emit_tight_clique([a, b]):
                    return next_var - 1, clauses, {"n": n, "v_info": v_info}
                lma = core_lm[a]
                if _popcount(lma) <= 1:
                    break
                lmab = lma | core_lm[b]
                cnt_ab = _popcount(lmab)
            if cnt_ab <= 3 and tri_checks < 100000 and tight_count < 2000:
                tri = (ama & core_adj_mask[b] & le3_mask) >> (b + 1)
                while tri:
                    lsb = tri & -tri
                    d = b + lsb.bit_length()
                    tri ^= lsb
                    tri_checks += 1
                    if _popcount(core_lm[d]) >= 2 and _popcount(lmab | core_lm[d]) == 3:
                        if not emit_tight_clique([a, b, d]):
                            return next_var - 1, clauses, {"n": n, "v_info": v_info}
                        lma = core_lm[a]
                        if _popcount(lma) <= 1 or _popcount(core_lm[b]) <= 1:
                            break
                        lmab = lma | core_lm[b]
                        if _popcount(lmab) > 3:
                            break
                    if tri_checks >= 100000 or tight_count >= 2000:
                        break
                if _popcount(lma) <= 1:
                    break

    seed_order = sorted(range(C), key=lambda i: (_popcount(core_lm[i]), -len(core_adj[i]), i))
    clq_checks = 0
    for seed in seed_order[:300]:
        if clq_checks >= 150000 or tight_count >= 2000:
            break
        if _popcount(core_lm[seed]) <= 1:
            continue
        K = [seed]
        cands = core_adj_mask[seed]
        cm = core_lm[seed]
        while cands and clq_checks < 150000:
            if _popcount(cm) > len(K) + _popcount(cands):
                break
            zmask = 0
            tmp = cands
            while tmp:
                lsb = tmp & -tmp
                w = lsb.bit_length() - 1
                tmp ^= lsb
                clq_checks += 1
                if not (core_lm[w] & ~cm) and not forced_core[w]:
                    zmask |= lsb
                if clq_checks >= 150000:
                    break
            best_w = -1
            best_sc = None
            scan = zmask if zmask else cands
            while scan:
                lsb = scan & -scan
                w = lsb.bit_length() - 1
                scan ^= lsb
                if forced_core[w]:
                    continue
                clq_checks += 1
                sc = (
                    (-_popcount(core_adj_mask[w] & zmask), -_popcount(core_adj_mask[w] & cands), w)
                    if zmask else (_popcount(core_lm[w] & ~cm), -_popcount(core_adj_mask[w] & cands), w)
                )
                if best_sc is None or sc < best_sc:
                    best_sc = sc
                    best_w = w
                if clq_checks >= 150000:
                    break
            if best_w == -1:
                break
            K.append(best_w)
            cm |= core_lm[best_w]
            cands &= core_adj_mask[best_w]
            if len(K) >= 4 and _popcount(cm) == len(K):
                if not emit_tight_clique(K):
                    return next_var - 1, clauses, {"n": n, "v_info": v_info}
                if tight_count >= 2000:
                    break
                cm = 0
                for idx in K:
                    cm |= core_lm[idx]

    core_dead = forced_core[:]
    if prop_changed:
        peel_active(C, core_adj, core_lm, core_dead, lambda i: core_nodes[i])

    # 6. Component-wise exact color-equivalence & compatible true-twin symmetry breaking
    sym_adj: list[list[int]] = [[] for _ in range(C)]
    sym_adj_mask = [0] * C
    for i in range(C):
        if core_dead[i]:
            continue
        m = 0
        lmi = core_lm[i]
        for j in core_adj[i]:
            if not core_dead[j] and (lmi & core_lm[j]):
                sym_adj[i].append(j)
                m |= 1 << j
        sym_adj_mask[i] = m

    visited = core_dead[:]
    for start in range(C):
        if visited[start]:
            continue
        comp: list[int] = []
        stack = [start]
        visited[start] = True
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
        foot: dict[int, int] = defaultdict(int)
        for idx in comp:
            bit = 1 << idx
            tmp = core_lm[idx]
            while tmp:
                lsb = tmp & -tmp
                foot[lsb.bit_length() - 1] |= bit
                tmp ^= lsb
        eq_groups: dict[int, list[int]] = defaultdict(list)
        for ci, fmask in foot.items():
            eq_groups[fmask].append(ci)
        classes = [(sorted(cols), fmask) for fmask, cols in eq_groups.items() if len(cols) >= 2]
        classes.sort(key=lambda item: item[0][0])

        touched_6a: set[int] = set()
        for E, U_mask in classes:
            m = len(E)
            U_idxs = [i for i in comp if (U_mask >> i) & 1]
            s = len(U_idxs)
            deg_U = {i: _popcount(sym_adj_mask[i] & U_mask) for i in U_idxs}
            extra = {i: _popcount(core_lm[i]) - m for i in U_idxs}
            zU = 0
            for i in U_idxs:
                if extra[i] == 0:
                    zU |= 1 << i
            cand_seeds = sorted(U_idxs, key=lambda i: (extra[i], -_popcount(sym_adj_mask[i] & zU), -deg_U[i], i))[:25]
            best_K: list[int] = []
            best_K_sc = (-1, -1, -1, -1)
            for sd in cand_seeds:
                K = [sd]
                cands = sym_adj_mask[sd] & U_mask
                while cands:
                    tmp = cands
                    bw, bsc = -1, None
                    while tmp:
                        lsb = tmp & -tmp
                        w = lsb.bit_length() - 1
                        tmp ^= lsb
                        sc = (extra[w], -_popcount(sym_adj_mask[w] & cands & zU), -_popcount(sym_adj_mask[w] & cands), -deg_U[w], w)
                        if bsc is None or sc < bsc:
                            bsc, bw = sc, w
                    K.append(bw)
                    cands &= sym_adj_mask[bw]
                ksc = (min(m + 1, sum(1 for i in K if extra[i] == 0)), min(m, len(K)), -sum(extra[i] for i in K[:m]), sum(deg_U[i] for i in K))
                if ksc > best_K_sc:
                    best_K_sc, best_K = ksc, K
            best_K.sort(key=lambda i: (extra[i], -deg_U[i], i))
            K_mask = 0
            for i in best_K:
                K_mask |= 1 << i
            rest = sorted((i for i in U_idxs if not ((K_mask >> i) & 1)),
                          key=lambda i: (extra[i], -_popcount(sym_adj_mask[i] & K_mask), -deg_U[i], i))
            U_ord = best_K + rest
            r = 0
            while r < min(len(best_K), m) and extra[best_K[r]] == 0:
                r += 1
            for i in range(r):
                add_clause([lit_map[core_nodes[U_ord[i]]][idx_to_color[E[i]]]])
                touched_6a.add(U_ord[i])
            for i in range(r, min(s, m)):
                if i + 1 < m:
                    lui = lit_map[core_nodes[U_ord[i]]]
                    for j in range(i + 1, m):
                        add_clause([-lui[idx_to_color[E[j]]]])
                    touched_6a.add(U_ord[i])
            rem_chains = max(0, m - 1 - r)
            if rem_chains > 0:
                L = s if rem_chains * s <= 3000 else min(s, max(3 * m, 32))
                for j in range(r + 1, min(m, L)):
                    c_prev, c_cur = idx_to_color[E[j - 1]], idx_to_color[E[j]]
                    touched_6a.add(U_ord[j - 1])
                    prev = lit_map[core_nodes[U_ord[j - 1]]][c_prev]
                    for i in range(j, L):
                        touched_6a.add(U_ord[i])
                        ui = core_nodes[U_ord[i]]
                        add_clause([-lit_map[ui][c_cur], prev])
                        if i + 1 < L:
                            y = new_var()
                            lp = lit_map[ui][c_prev]
                            add_clause([-prev, y])
                            add_clause([-lp, y])
                            add_clause([-y, prev, lp])
                            prev = y

        tt_groups: dict[tuple[int, int], list[int]] = defaultdict(list)
        for idx in comp:
            if idx not in touched_6a:
                tt_groups[(sym_adj_mask[idx] | (1 << idx), core_lm[idx])].append(idx)
        for grp in tt_groups.values():
            t = len(grp)
            if t < 2:
                continue
            L_cols: list[int] = []
            tmp = core_lm[grp[0]]
            while tmp:
                lsb = tmp & -tmp
                L_cols.append(idx_to_color[lsb.bit_length() - 1])
                tmp ^= lsb
            k = len(L_cols)
            if t > k:
                continue
            if t == k:
                for p, idx in enumerate(grp):
                    add_clause([lit_map[core_nodes[idx]][L_cols[p]]])
                continue
            for p, idx in enumerate(grp):
                lv = lit_map[core_nodes[idx]]
                for a in range(p):
                    add_clause([-lv[L_cols[a]]])
                for a in range(k - t + p + 1, k):
                    add_clause([-lv[L_cols[a]]])
            for p in range(t - 1):
                lu, lv = lit_map[core_nodes[grp[p]]], lit_map[core_nodes[grp[p + 1]]]
                hi = k - t + p
                if k - t <= 6:
                    for a in range(p + 1, hi + 1):
                        for b in range(p + 1, a):
                            add_clause([-lu[L_cols[a]], -lv[L_cols[b]]])
                else:
                    prev = lu[L_cols[hi]]
                    for b in range(hi - 1, p, -1):
                        add_clause([-lv[L_cols[b]], -prev])
                        if b > p + 1:
                            g = new_var()
                            add_clause([-prev, g])
                            add_clause([-lu[L_cols[b]], g])
                            prev = g

    return next_var - 1, clauses, {"n": n, "v_info": v_info}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    pos = {lit for lit in model_lits if lit > 0}
    coloring: list[int] = []
    for entry in meta["v_info"]:
        kind = entry[0]
        if kind == 1:
            coloring.append(entry[2])
        elif kind == 2:
            coloring.append(entry[2] if entry[1] in pos else entry[3])
        else:
            start, colors = entry[1], entry[2]
            chosen = colors[0]
            for idx, col in enumerate(colors):
                if (start + idx) in pos:
                    chosen = col
                    break
            coloring.append(chosen)
    return {"coloring": coloring}
