"""High-performance, sound SAT encoder for Graph L(2,1)-Labeling."""


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    """Encode L(2,1)-labeling as an equisatisfiable CNF."""
    n = int(instance["n"])
    span = int(instance["span"])
    if n == 0:
        return 1, [[1]], {"n": 0, "L": 0}
    if span < 0:
        return 1, [[1], [-1]], {"n": n, "L": 0}

    L = span + 1
    adj_sets = [set() for _ in range(n)]
    for u, v in instance["edges"]:
        if u != v:
            adj_sets[u].add(v)
            adj_sets[v].add(u)
    adj = [sorted(s) for s in adj_sets]
    deg = [len(a) for a in adj]

    adj_mask = [0] * n
    for v in range(n):
        m = 0
        for u in adj[v]:
            m |= 1 << u
        adj_mask[v] = m
    closed_adj_mask = [adj_mask[v] | (1 << v) for v in range(n)]

    g2_mask = [0] * n
    for v in range(n):
        m = adj_mask[v]
        for u in adj[v]:
            m |= adj_mask[u]
        g2_mask[v] = m & ~(1 << v)
    g2_deg = [m.bit_count() for m in g2_mask]

    nvars = n * L
    clauses: list[list[int]] = []
    x = [[v * L + c + 1 for c in range(L)] for v in range(n)]

    def new_var() -> int:
        nonlocal nvars
        nvars += 1
        return nvars

    def encode_at_most(k: int, lits: list[int]) -> None:
        m = len(lits)
        if k >= m:
            return
        if k <= 0:
            for lit in lits:
                clauses.append([-lit])
            return
        if k == 1:
            if m <= 6:
                for i in range(m):
                    li = -lits[i]
                    for j in range(i + 1, m):
                        clauses.append([li, -lits[j]])
            else:
                prev = lits[0]
                for i in range(1, m - 1):
                    cur = new_var()
                    li = lits[i]
                    clauses.append([-li, cur])
                    clauses.append([-prev, cur])
                    clauses.append([-prev, -li])
                    prev = cur
                clauses.append([-prev, -lits[-1]])
            return
        prev_row: dict[int, int] = {0: lits[0]}
        for i in range(1, m - 1):
            li = lits[i]
            if (k - 1) in prev_row:
                clauses.append([-prev_row[k - 1], -li])
            j_lo = max(0, k + i + 1 - m)
            j_hi = min(i, k - 1)
            cur_row: dict[int, int] = {}
            for j in range(j_lo, j_hi + 1):
                sv = new_var()
                cur_row[j] = sv
                if j == 0:
                    clauses.append([-li, sv])
                    clauses.append([-prev_row[0], sv])
                else:
                    if j in prev_row:
                        clauses.append([-prev_row[j], sv])
                    clauses.append([-li, -prev_row[j - 1], sv])
            prev_row = cur_row
        clauses.append([-prev_row[k - 1], -lits[-1]])

    emitted_neq_pairs: set[tuple[int, int]] = set()

    def encode_group_amo_occ(verts: list[int]) -> list[int]:
        d = len(verts)
        if d == 1:
            return x[verts[0]][:]
        occ: list[int] = []
        if d <= 8:
            new_pairs: list[tuple[int, int]] = []
            for i in range(d):
                u = verts[i]
                for j in range(i + 1, d):
                    w = verts[j]
                    pair = (u, w) if u < w else (w, u)
                    if pair not in emitted_neq_pairs:
                        emitted_neq_pairs.add(pair)
                        new_pairs.append(pair)
            for c in range(L):
                for u, w in new_pairs:
                    clauses.append([-x[u][c], -x[w][c]])
                oc = new_var()
                occ.append(oc)
                lits = [x[u][c] for u in verts]
                for lit in lits:
                    clauses.append([-lit, oc])
                clauses.append([-oc] + lits)
        else:
            for c in range(L):
                lits = [x[u][c] for u in verts]
                prev = lits[0]
                for i in range(1, d - 1):
                    cur = new_var()
                    li = lits[i]
                    clauses.append([-li, cur])
                    clauses.append([-prev, cur])
                    clauses.append([-prev, -li])
                    prev = cur
                oc = new_var()
                occ.append(oc)
                last = lits[-1]
                clauses.append([-last, oc])
                clauses.append([-prev, oc])
                clauses.append([-prev, -last])
                clauses.append([-oc] + lits)
        return occ

    # Connected components of non-isolated vertices.
    visited = [False] * n
    components: list[list[int]] = []
    for start in range(n):
        if deg[start] > 0 and not visited[start]:
            comp: list[int] = []
            stack = [start]
            visited[start] = True
            while stack:
                u = stack.pop()
                comp.append(u)
                for w in adj[u]:
                    if not visited[w]:
                        visited[w] = True
                        stack.append(w)
            comp.sort()
            components.append(comp)

    # Disjoint twin classes (false twins: gap=1; true twins: gap=2).
    false_groups: dict[int, list[int]] = {}
    for v in range(n):
        if deg[v] > 0:
            false_groups.setdefault(adj_mask[v], []).append(v)

    twin_classes: list[tuple[list[int], int]] = []
    twin_info: dict[int, tuple[list[int], int]] = {}
    for grp in false_groups.values():
        if len(grp) >= 2:
            twin_classes.append((grp, 1))
            for v in grp:
                twin_info[v] = (grp, 1)

    true_groups: dict[int, list[int]] = {}
    for v in range(n):
        if deg[v] > 0 and v not in twin_info:
            true_groups.setdefault(closed_adj_mask[v], []).append(v)
    for grp in true_groups.values():
        if len(grp) >= 2:
            twin_classes.append((grp, 2))
            for v in grp:
                twin_info[v] = (grp, 2)

    # Vertex domain constraints (ALO + AMO / order channelling + degree bound).
    ge: dict[int, list[int]] = {}
    for v in range(n):
        if deg[v] == 0:
            clauses.append([x[v][0]])
            continue
        use_ge = (v in twin_info) or (L > 12)
        if not (use_ge and span == 2):
            clauses.append(x[v][:])
        if use_ge:
            if span == 1:
                ge[v] = [0, x[v][1]]
                clauses.append([-x[v][0], -x[v][1]])
            elif span >= 2:
                gv = [0] * L
                gv[1] = -x[v][0]
                gv[span] = x[v][span]
                for c in range(2, span):
                    gv[c] = new_var()
                for c in range(1, span):
                    clauses.append([-gv[c + 1], gv[c]])
                    clauses.append([-x[v][c], gv[c]])
                    clauses.append([-x[v][c], -gv[c + 1]])
                    clauses.append([-gv[c], gv[c + 1], x[v][c]])
                ge[v] = gv
        else:
            xv = x[v]
            for c1 in range(L):
                xc1 = -xv[c1]
                for c2 in range(c1 + 1, L):
                    clauses.append([xc1, -xv[c2]])
        if span >= 2 and deg[v] > span - 2:
            for c in range(1, span):
                clauses.append([-x[v][c]])

    # Sound symmetry breaking: ascending order within each twin class.
    for verts, gap in twin_classes:
        for idx in range(len(verts) - 1):
            u, w = verts[idx], verts[idx + 1]
            for c in range(max(0, L - gap), L):
                clauses.append([-x[u][c]])
            for c in range(0, min(gap, L)):
                clauses.append([-x[w][c]])
            for c in range(1, L - gap):
                clauses.append([-ge[u][c], ge[w][c + gap]])

    # Sound symmetry breaking: per-component label reversal (commutes with twins).
    for comp in components:
        v0 = max(comp, key=lambda v: (deg[v], g2_deg[v], -v))
        if v0 in twin_info:
            verts, gap = twin_info[v0]
            t = len(verts)
            if gap * (t - 1) <= span:
                ub = (span - gap * (t - 1)) // 2
                u0 = verts[0]
                for c in range(ub + 1, L):
                    clauses.append([-x[u0][c]])
        else:
            ub = span // 2
            for c in range(ub + 1, L):
                clauses.append([-x[v0][c]])
            if span >= 2 and span % 2 == 0:
                s_nbrs = [u for u in adj[v0] if u not in twin_info]
                if s_nbrs:
                    v1 = max(s_nbrs, key=lambda u: (deg[u], g2_deg[u], -u))
                    xv0_ub = -x[v0][ub]
                    for c in range(ub, L):
                        clauses.append([xv0_ub, -x[v1][c]])

    # Star neighborhood constraints (deduplicated by neighborhood mask).
    star_groups: dict[int, list[int]] = {}
    for v in range(n):
        if deg[v] >= 2:
            star_groups.setdefault(adj_mask[v], []).append(v)

    for centers in star_groups.values():
        nbrs = adj[centers[0]]
        d = len(nbrs)
        occ = encode_group_amo_occ(nbrs)
        for v in centers:
            xv = x[v]
            for c in range(L):
                neg_oc = -occ[c]
                clauses.append([-xv[c], neg_oc])
                if c > 0:
                    clauses.append([-xv[c - 1], neg_oc])
                if c + 1 < L:
                    clauses.append([-xv[c + 1], neg_oc])
        slack = L - d
        if slack <= 4 or (slack <= 6 and d >= 3 and n * L <= 15000):
            encode_at_most(max(0, slack), [-oc for oc in occ])

    # Direct distance-1 constraints for isolated K2 edges.
    for u in range(n):
        if deg[u] == 1:
            v = adj[u][0]
            if u < v and deg[v] == 1:
                xu, xv = x[u], x[v]
                for c in range(L):
                    clauses.append([-xu[c], -xv[c]])
                    if c + 1 < L:
                        clauses.append([-xu[c], -xv[c + 1]])
                        clauses.append([-xu[c + 1], -xv[c]])

    # Extra tight G^2-clique cardinality constraints to eliminate PHP blowups.
    if 4 <= n <= 500 and L >= 2:
        order = sorted(range(n), key=lambda v: (-g2_deg[v], -deg[v], v))
        cand_cliques: list[tuple[int, list[int]]] = []
        seen_masks: set[int] = set()
        for seed in order[:48]:
            if g2_deg[seed] < 3:
                break
            q = [seed]
            cand = g2_mask[seed]
            while cand:
                if cand.bit_count() <= 64:
                    best_u = -1
                    best_key = (-1, -1, 0)
                    m = cand
                    while m:
                        lsb = m & -m
                        u = lsb.bit_length() - 1
                        m ^= lsb
                        key = ((cand & g2_mask[u]).bit_count(), g2_deg[u], -u)
                        if key > best_key:
                            best_key = key
                            best_u = u
                else:
                    best_u = -1
                    for u in order:
                        if (cand >> u) & 1:
                            best_u = u
                            break
                q.append(best_u)
                cand &= g2_mask[best_u]
            ql = len(q)
            if ql < 4:
                continue
            if L - ql > 4 and not (L - ql == 5 and ql >= 5 and n * L <= 8000):
                continue
            q.sort()
            qm = 0
            for u in q:
                qm |= 1 << u
            if qm in seen_masks:
                continue
            seen_masks.add(qm)
            common = adj_mask[q[0]]
            for u in q[1:]:
                common &= adj_mask[u]
                if not common:
                    break
            if common:
                continue
            if any((qm & closed_adj_mask[u]) == qm for u in q):
                continue
            cand_cliques.append((qm, q))

        cand_cliques.sort(key=lambda item: (-len(item[1]), item[1]))
        kept_masks: list[int] = []
        for qm, q in cand_cliques:
            if len(kept_masks) >= 15:
                break
            if any((qm & pm) == qm for pm in kept_masks):
                continue
            kept_masks.append(qm)
            k = min(len(q), L)
            occ_q = encode_group_amo_occ(q[:k])
            for u in q[k:]:
                xu = x[u]
                for c in range(L):
                    clauses.append([-occ_q[c], -xu[c]])
            encode_at_most(L - k, [-oc for oc in occ_q])

    return nvars, clauses, {"n": n, "L": L}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    """Decode a SAT model into an L(2,1)-labeling."""
    n = meta["n"]
    L = meta["L"]
    if n == 0:
        return {"labeling": []}
    pos = {lit for lit in model_lits if lit > 0}
    labeling = [0] * n
    for v in range(n):
        base = v * L + 1
        for c in range(L):
            if (base + c) in pos:
                labeling[v] = c
                break
    return {"labeling": labeling}
