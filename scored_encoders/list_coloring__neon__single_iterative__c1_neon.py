from collections import defaultdict

if hasattr(int, "bit_count"):
    _popcount = int.bit_count
else:
    def _popcount(x: int) -> int:
        return bin(x).count("1")


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n: int = instance["n"]
    if n <= 0:
        return 0, [], {"n": 0, "v_info": []}

    raw_lists = instance["lists"]
    lists: list[list[int]] = [sorted(set(lst)) for lst in raw_lists]
    for lst in lists:
        if not lst:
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

    next_var = 1

    def new_var() -> int:
        nonlocal next_var
        v = next_var
        next_var += 1
        return v

    clauses: list[list[int]] = []
    seen_small: set[tuple[int, ...]] = set()

    def add_clause(cl: list[int]) -> None:
        m = len(cl)
        if m == 1:
            key = (cl[0],)
            if key in seen_small:
                return
            seen_small.add(key)
        elif m == 2:
            a, b = cl[0], cl[1]
            key = (a, b) if a < b else (b, a)
            if key in seen_small:
                return
            seen_small.add(key)
        clauses.append(cl)

    # 1. Primary variables, ALO, and compact AMO (1-var binary for size-2 lists)
    lit_map: list[dict[int, int]] = [{} for _ in range(n)]
    v_info: list[list] = []
    for v in range(n):
        L = lists[v]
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
        if len(lu) <= len(lv):
            for c, lit_u in lu.items():
                lit_v = lv.get(c)
                if lit_v is not None:
                    add_clause([-lit_u, -lit_v])
        else:
            for c, lit_v in lv.items():
                lit_u = lu.get(c)
                if lit_u is not None:
                    add_clause([-lit_u, -lit_v])

    # Compress active colors to dense indices for fast bitmask reasoning
    color_to_idx: dict[int, int] = {}
    idx_to_color: list[int] = []
    list_mask: list[int] = [0] * n
    for v in range(n):
        mask = 0
        for c in lists[v]:
            ci = color_to_idx.get(c)
            if ci is None:
                ci = len(idx_to_color)
                color_to_idx[c] = ci
                idx_to_color.append(c)
            mask |= 1 << ci
        list_mask[v] = mask

    # 3. Provably sound private-color dominance (bounded sweeps)
    in_F = [False] * n
    for _ in range(4):
        changed = False
        for v in range(n):
            if in_F[v]:
                continue
            nbr_union = 0
            for u in adj[v]:
                if not in_F[u]:
                    nbr_union |= list_mask[u]
            priv = list_mask[v] & ~nbr_union
            if priv:
                ci = (priv & -priv).bit_length() - 1
                in_F[v] = True
                add_clause([lit_map[v][idx_to_color[ci]]])
                changed = True
        if not changed:
            break

    rem_nodes = [v for v in range(n) if not in_F[v]]
    R = len(rem_nodes)
    if R == 0:
        return next_var - 1, clauses, {"n": n, "v_info": v_info}

    # 4. Provably sound non-adjacent vertex dominance on G_rem = G \ F
    rem_pos = {v: i for i, v in enumerate(rem_nodes)}
    adj_rem: list[list[int]] = [[] for _ in range(R)]
    adj_rem_mask: list[int] = [0] * R
    for i, v in enumerate(rem_nodes):
        m = 0
        ai = adj_rem[i]
        for u in adj[v]:
            j = rem_pos.get(u)
            if j is not None:
                ai.append(j)
                m |= 1 << j
        adj_rem_mask[i] = m
    deg_rem = [len(a) for a in adj_rem]

    parent: list[int] = [-1] * R
    # 4a. Exact false twins in O(R + m)
    twin_groups: dict[tuple[int, int], list[int]] = defaultdict(list)
    for i, v in enumerate(rem_nodes):
        twin_groups[(adj_rem_mask[i], list_mask[v])].append(i)
    for grp in twin_groups.values():
        if len(grp) >= 2:
            root = grp[0]
            for i in grp[1:]:
                parent[i] = root

    # 4b. Generalized non-adjacent dominance: N(v) <= N(u) and lists[u] <= lists[v]
    if R <= 1500:
        dom_key = [(deg_rem[i], -len(lists[rem_nodes[i]]), -i) for i in range(R)]
        checks = 0
        for i in range(R):
            if parent[i] != -1 or deg_rem[i] == 0:
                continue
            w = min(adj_rem[i], key=lambda x: deg_rem[x])
            am_i = adj_rem_mask[i]
            lm_i = list_mask[rem_nodes[i]]
            dk_i = dom_key[i]
            for u in adj_rem[w]:
                checks += 1
                if u == i or dom_key[u] <= dk_i or ((am_i >> u) & 1):
                    continue
                if (am_i & adj_rem_mask[u]) == am_i:
                    lm_u = list_mask[rem_nodes[u]]
                    if (lm_u & lm_i) == lm_u:
                        parent[i] = u
                        break
                if checks >= 120000:
                    break
            if checks >= 120000:
                break

    rep = [-1] * R
    for i in range(R):
        r = i
        while parent[r] != -1:
            r = parent[r]
        rep[i] = r
        if r != i:
            v = rem_nodes[i]
            u = rem_nodes[r]
            lu, lv = lit_map[u], lit_map[v]
            for c, lit_u in lu.items():
                lit_v = lv[c]
                add_clause([-lit_u, lit_v])
                add_clause([-lit_v, lit_u])
            for c, lit_v in lv.items():
                if c not in lu:
                    add_clause([-lit_v])

    core_nodes = [rem_nodes[i] for i in range(R) if parent[i] == -1]
    C = len(core_nodes)
    if C == 0:
        return next_var - 1, clauses, {"n": n, "v_info": v_info}

    core_pos = {v: i for i, v in enumerate(core_nodes)}
    core_adj: list[list[int]] = [[] for _ in range(C)]
    core_adj_mask: list[int] = [0] * C
    core_lm: list[int] = [list_mask[v] for v in core_nodes]
    color_core_mask: dict[int, int] = defaultdict(int)
    for i, v in enumerate(core_nodes):
        m = 0
        ci_list = core_adj[i]
        for u in adj[v]:
            j = core_pos.get(u)
            if j is not None:
                ci_list.append(j)
                m |= 1 << j
        core_adj_mask[i] = m
        bit = 1 << i
        tmp = core_lm[i]
        while tmp:
            lsb = tmp & -tmp
            color_core_mask[lsb.bit_length() - 1] |= bit
            tmp ^= lsb

    # 5. Hall-tight cliques (|Union lists| == |K|) -> ALOC + common-neighbor pruning
    seen_cliques: set[frozenset[int]] = set()
    seen_aloc: set[tuple[int, ...]] = set()
    tight_count = 0

    def emit_tight_clique(clq: list[int], cmask: int) -> None:
        nonlocal tight_count
        key = frozenset(clq)
        if key in seen_cliques:
            return
        seen_cliques.add(key)
        tight_count += 1
        cm = 0
        for idx in clq:
            cm |= 1 << idx
        klen = len(clq)
        tmp = cmask
        while tmp:
            lsb = tmp & -tmp
            ci = lsb.bit_length() - 1
            tmp ^= lsb
            c = idx_to_color[ci]
            members = [idx for idx in clq if (core_lm[idx] >> ci) & 1]
            if klen >= 3 or len(members) == 1:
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
                w = wlsb.bit_length() - 1
                common ^= wlsb
                add_clause([-lit_map[core_nodes[w]][c]])

    # 5a. Tight edges + 5b. Tight triangles
    tri_checks = 0
    for a in range(C):
        if tight_count >= 1500:
            break
        lma = core_lm[a]
        ama = core_adj_mask[a]
        for b in core_adj[a]:
            if b <= a:
                continue
            lmab = lma | core_lm[b]
            if _popcount(lmab) == 2:
                emit_tight_clique([a, b], lmab)
            if tri_checks < 80000 and tight_count < 1500:
                tri = (ama & core_adj_mask[b]) >> (b + 1)
                while tri:
                    lsb = tri & -tri
                    d = b + lsb.bit_length()
                    tri ^= lsb
                    tri_checks += 1
                    cm = lmab | core_lm[d]
                    if _popcount(cm) == 3:
                        emit_tight_clique([a, b, d], cm)
                    if tri_checks >= 80000 or tight_count >= 1500:
                        break

    # 5c. Greedy larger tight cliques (|K| >= 4)
    seed_order = sorted(range(C), key=lambda i: (len(lists[core_nodes[i]]), -len(core_adj[i]), i))
    clq_checks = 0
    for seed in seed_order[:250]:
        if clq_checks >= 120000 or tight_count >= 1500:
            break
        K = [seed]
        cands = core_adj_mask[seed]
        cm = core_lm[seed]
        while cands and clq_checks < 120000:
            if _popcount(cm) > len(K) + _popcount(cands):
                break
            tmp = cands
            best_w = -1
            best_sc = None
            while tmp:
                lsb = tmp & -tmp
                w = lsb.bit_length() - 1
                tmp ^= lsb
                clq_checks += 1
                sc = (_popcount(core_lm[w] & ~cm), -_popcount(core_adj_mask[w] & cands), w)
                if best_sc is None or sc < best_sc:
                    best_sc = sc
                    best_w = w
                if clq_checks >= 120000:
                    break
            if best_w == -1:
                break
            K.append(best_w)
            cm |= core_lm[best_w]
            cands &= core_adj_mask[best_w]
            if len(K) >= 4 and _popcount(cm) == len(K):
                emit_tight_clique(K, cm)
                if tight_count >= 1500:
                    break

    # 6. Component-wise exact color-equivalence & compatible true-twin symmetry breaking
    visited = [False] * C
    for start in range(C):
        if visited[start]:
            continue
        comp: list[int] = []
        stack = [start]
        visited[start] = True
        while stack:
            x = stack.pop()
            comp.append(x)
            for y in core_adj[x]:
                if not visited[y]:
                    visited[y] = True
                    stack.append(y)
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

        singleton_colors: set[int] = set()
        classes: list[tuple[list[int], int]] = []
        for fmask, cols in eq_groups.items():
            cols.sort()
            if len(cols) == 1:
                singleton_colors.add(cols[0])
            else:
                classes.append((cols, fmask))
        classes.sort(key=lambda item: item[0][0])

        # 6a. Exact color-equivalence Value Precedence
        for E, U_mask in classes:
            m = len(E)
            U_idxs = [i for i in comp if (U_mask >> i) & 1]
            s = len(U_idxs)
            deg_U = {i: _popcount(core_adj_mask[i] & U_mask) for i in U_idxs}
            extra = {i: _popcount(core_lm[i]) - m for i in U_idxs}

            cand_seeds = sorted(U_idxs, key=lambda i: (extra[i], -deg_U[i], i))[:25]
            best_K: list[int] = []
            best_K_score = (-1, -1, -1)
            for sd in cand_seeds:
                K = [sd]
                cands = core_adj_mask[sd] & U_mask
                while cands:
                    tmp = cands
                    bw = -1
                    bsc = None
                    while tmp:
                        lsb = tmp & -tmp
                        w = lsb.bit_length() - 1
                        tmp ^= lsb
                        sc = (extra[w], -_popcount(core_adj_mask[w] & cands), -deg_U[w], w)
                        if bsc is None or sc < bsc:
                            bsc = sc
                            bw = w
                    K.append(bw)
                    cands &= core_adj_mask[bw]
                ksc = (sum(1 for i in K if extra[i] == 0), len(K), sum(deg_U[i] for i in K))
                if ksc > best_K_score:
                    best_K_score = ksc
                    best_K = K

            best_K.sort(key=lambda i: (extra[i], -deg_U[i], i))
            K_mask = 0
            for i in best_K:
                K_mask |= 1 << i
            rest = [i for i in U_idxs if not ((K_mask >> i) & 1)]
            rest.sort(key=lambda i: (extra[i], -_popcount(core_adj_mask[i] & K_mask), -deg_U[i], i))
            U_ord = best_K + rest

            r = 0
            limit_r = min(len(best_K), m)
            while r < limit_r and extra[best_K[r]] == 0:
                r += 1

            for i in range(min(s, m)):
                ui = core_nodes[U_ord[i]]
                lui = lit_map[ui]
                for j in range(i + 1, m):
                    add_clause([-lui[idx_to_color[E[j]]]])

            rem_chains = max(0, m - 1 - r)
            if rem_chains > 0:
                L = s if rem_chains * s <= 3000 else min(s, max(3 * m, 32))
                for j in range(r + 1, min(m, L)):
                    c_prev = idx_to_color[E[j - 1]]
                    c_cur = idx_to_color[E[j]]
                    prev = lit_map[core_nodes[U_ord[j - 1]]][c_prev]
                    for i in range(j, L):
                        ui = core_nodes[U_ord[i]]
                        add_clause([-lit_map[ui][c_cur], prev])
                        if i + 1 < L:
                            y = new_var()
                            lp = lit_map[ui][c_prev]
                            add_clause([-prev, y])
                            add_clause([-lp, y])
                            add_clause([-y, prev, lp])
                            prev = y

        # 6b. True-twin ordering when all colors in list have singleton color classes
        tt_groups: dict[tuple[int, int], list[int]] = defaultdict(list)
        for idx in comp:
            tt_groups[(core_adj_mask[idx] | (1 << idx), core_lm[idx])].append(idx)
        for grp in tt_groups.values():
            t = len(grp)
            if t < 2:
                continue
            L_cols = lists[core_nodes[grp[0]]]
            if not all(color_to_idx[c] in singleton_colors for c in L_cols):
                continue
            k = len(L_cols)
            if t > k:
                continue
            for p, idx in enumerate(grp):
                lv = lit_map[core_nodes[idx]]
                for a in range(p):
                    add_clause([-lv[L_cols[a]]])
                for a in range(k - t + p + 1, k):
                    add_clause([-lv[L_cols[a]]])
            if t < k:
                for p in range(t - 1):
                    lu = lit_map[core_nodes[grp[p]]]
                    lv = lit_map[core_nodes[grp[p + 1]]]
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
