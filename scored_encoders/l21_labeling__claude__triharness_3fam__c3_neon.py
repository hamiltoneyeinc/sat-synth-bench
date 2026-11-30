from collections import defaultdict, deque

_popcount = int.bit_count if hasattr(int, "bit_count") else (lambda x: bin(x).count("1"))


def _iter_bits(mask: int):
    while mask:
        lsb = mask & -mask
        yield lsb.bit_length() - 1
        mask ^= lsb


def _add_amk(clauses: list[list[int]], lits: list[int], k: int, alloc) -> None:
    m = len(lits)
    if m <= k:
        return
    if k == 0:
        for lit in lits:
            clauses.append([-lit])
        return
    if k == 1:
        if m <= 6:
            for i in range(m):
                li = -lits[i]
                for j in range(i + 1, m):
                    clauses.append([li, -lits[j]])
            return
        prev = alloc()
        clauses.append([-lits[0], prev])
        for i in range(1, m - 1):
            curr = alloc()
            li = -lits[i]
            clauses.append([li, curr])
            clauses.append([-prev, curr])
            clauses.append([li, -prev])
            prev = curr
        clauses.append([-lits[m - 1], -prev])
        return
    # Triangular Sinz sequential counter for sum(lits) <= k (k >= 2, m > k)
    prev_row = [alloc()]
    clauses.append([-lits[0], prev_row[0]])
    for i in range(1, m - 1):
        width = i + 1 if i + 1 < k else k
        curr_row = [alloc() for _ in range(width)]
        li = -lits[i]
        clauses.append([li, curr_row[0]])
        clauses.append([-prev_row[0], curr_row[0]])
        for j in range(1, width):
            if j < len(prev_row):
                clauses.append([-prev_row[j], curr_row[j]])
            clauses.append([li, -prev_row[j - 1], curr_row[j]])
        if i >= k:
            clauses.append([li, -prev_row[k - 1]])
        prev_row = curr_row
    clauses.append([-lits[m - 1], -prev_row[k - 1]])


def _find_g2_cliques(
    n: int, adj_mask: list[int], g2_mask: list[int], deg: list[int]
) -> list[tuple[int, list[int]]]:
    g2_deg = [_popcount(g2_mask[v]) for v in range(n)]
    order = sorted(range(n), key=lambda v: (-g2_deg[v], -deg[v], v))
    seeds = order[:250]
    seen: set[int] = set()
    cliques: list[tuple[int, list[int]]] = []

    def extend_seed(init_mask: int, cand: int) -> None:
        q_mask = init_mask
        while cand:
            best_w = -1
            best_score = -1
            for w in _iter_bits(cand):
                score = _popcount(cand & g2_mask[w])
                if score > best_score:
                    best_score = score
                    best_w = w
            q_mask |= 1 << best_w
            cand &= g2_mask[best_w]
        if q_mask not in seen:
            seen.add(q_mask)
            cliques.append((q_mask, list(_iter_bits(q_mask))))

    for v in seeds:
        if g2_deg[v] < 3:
            continue
        # Seed 1: closed neighborhood N[v] (already a clique in G^2)
        closed = adj_mask[v] | (1 << v)
        cand = g2_mask[v] & ~closed
        if cand:
            for u in _iter_bits(adj_mask[v]):
                cand &= g2_mask[u]
                if not cand:
                    break
        extend_seed(closed, cand)
        # Seed 2: singleton {v} to find cliques not containing a full star
        extend_seed(1 << v, g2_mask[v])

    cliques.sort(key=lambda item: (-len(item[1]), item[0]))
    return cliques


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = int(instance["n"])
    span = int(instance["span"])
    meta = {"n": n, "span": span}
    if n == 0:
        return 0, [], meta
    if span < 0:
        return 1, [[1], [-1]], meta

    adj_mask = [0] * n
    for u, v in instance["edges"]:
        if u != v:
            adj_mask[u] |= 1 << v
            adj_mask[v] |= 1 << u

    nbrs = [list(_iter_bits(adj_mask[v])) for v in range(n)]
    deg = [len(nbrs[v]) for v in range(n)]

    g2_mask = [0] * n
    dist2_mask = [0] * n
    for u in range(n):
        m2 = adj_mask[u]
        for w in nbrs[u]:
            m2 |= adj_mask[w]
        m2 &= ~(1 << u)
        g2_mask[u] = m2
        dist2_mask[u] = m2 & ~adj_mask[u]

    k = span + 1
    o_base = n * k + 1
    nv = [n * k + (n * (span - 2) if span >= 3 else 0)]

    def alloc() -> int:
        nv[0] += 1
        return nv[0]

    def x(v: int, c: int) -> int:
        return 1 + v * k + c

    def o_lit(v: int, c: int) -> int:
        if c == 0:
            return 1 + v * k
        if c == span - 1:
            return -(1 + v * k + span)
        return o_base + v * (span - 2) + (c - 1)

    clauses: list[list[int]] = []

    # 1. Vertex domain: Exactly-One direct + Order encoding channeling
    for v in range(n):
        if span == 0:
            clauses.append([x(v, 0)])
        elif span == 1:
            clauses.append([x(v, 0), x(v, 1)])
            clauses.append([-x(v, 0), -x(v, 1)])
        else:
            if span >= 3:
                clauses.append([x(v, c) for c in range(k)])
            for c in range(span - 1):
                clauses.append([-o_lit(v, c), o_lit(v, c + 1)])
            for c in range(1, span):
                xc = x(v, c)
                oc = o_lit(v, c)
                op = o_lit(v, c - 1)
                clauses.append([-xc, oc])
                clauses.append([-xc, -op])
                clauses.append([-oc, op, xc])

    # 2. Distance-1 edge constraints: |f(u) - f(v)| >= 2
    m_edges = sum(deg) // 2
    emit_order_edge = span >= 4 and m_edges * span <= 150_000
    for u in range(n):
        for v in nbrs[u]:
            if v <= u:
                continue
            if span <= 2:
                for a in range(k):
                    for b in range(max(0, a - 1), min(span, a + 1) + 1):
                        clauses.append([-x(u, a), -x(v, b)])
            else:
                # Boundary order-direct binary clauses dominate boundary direct clauses
                clauses.append([-x(u, 0), -o_lit(v, 1)])
                clauses.append([-x(v, 0), -o_lit(u, 1)])
                clauses.append([-x(u, 1), -o_lit(v, 2)])
                clauses.append([-x(v, 1), -o_lit(u, 2)])
                clauses.append([-x(u, span - 1), o_lit(v, span - 3)])
                clauses.append([-x(v, span - 1), o_lit(u, span - 3)])
                clauses.append([-x(u, span), o_lit(v, span - 2)])
                clauses.append([-x(v, span), o_lit(u, span - 2)])
                for c in range(2, span - 1):
                    clauses.append([-x(u, c), -x(v, c)])
                    if c < span - 2:
                        clauses.append([-x(u, c), -x(v, c + 1)])
                        clauses.append([-x(u, c + 1), -x(v, c)])
                    if emit_order_edge:
                        clauses.append([-x(u, c), o_lit(v, c - 2), -o_lit(v, c + 1)])
                        clauses.append([-x(v, c), o_lit(u, c - 2), -o_lit(u, c + 1)])

    # 3. Star degree-span domain pruning & tight-star surjectivity / unused-color AMK
    for v in range(n):
        dv = deg[v]
        if dv == 0:
            continue
        for c in range(k):
            lo = c - 1 if c > 0 else 0
            hi = c + 1 if c < span else span
            if dv > k - (hi - lo + 1):
                clauses.append([-x(v, c)])
        if span >= 2:
            if dv == span - 1:
                nu = nbrs[v]
                for c in range(2, span - 1):
                    clauses.append([x(u, c) for u in nu])
                for c in range(max(2, span - 1), span + 1):
                    clauses.append([-x(v, 0)] + [x(u, c) for u in nu])
                for c in range(0, min(1, span - 2) + 1):
                    clauses.append([-x(v, span)] + [x(u, c) for u in nu])
            elif dv >= 2 and 2 <= span - dv <= 3 and n * k <= 12_000:
                closed = [v] + nbrs[v]
                y = [alloc() for _ in range(k)]
                for c in range(k):
                    yc = y[c]
                    clauses.append([-yc] + [x(u, c) for u in closed])
                    for u in closed:
                        clauses.append([-x(u, c), yc])
                for c in range(k):
                    if c > 0:
                        clauses.append([-x(v, c), -y[c - 1]])
                    if c < span:
                        clauses.append([-x(v, c), -y[c + 1]])
                _add_amk(clauses, [-yc for yc in y], span - dv, alloc)

    # 4. Maximal G^2 cliques: distance-2 AMO cover + non-star tight clique counting
    cliques = _find_g2_cliques(n, adj_mask, g2_mask, deg) if (n >= 4 and span >= 2) else []
    uncov = list(dist2_mask)
    amo_cands: list[tuple[int, list[int]]] = []
    amo_seen: set[int] = set()
    for q_mask, q_verts in cliques:
        if len(q_verts) >= 10 and q_mask not in amo_seen:
            amo_seen.add(q_mask)
            amo_cands.append((q_mask, q_verts))
    for v in range(n):
        if deg[v] >= 10 and adj_mask[v] not in amo_seen:
            amo_seen.add(adj_mask[v])
            amo_cands.append((adj_mask[v], nbrs[v]))
    amo_cands.sort(key=lambda item: (-len(item[1]), item[0]))
    for q_mask, q_verts in amo_cands:
        edges_in_q = sum(_popcount(uncov[u] & q_mask) for u in q_verts) // 2
        if edges_in_q > 3 * len(q_verts) + 15:
            for c in range(k):
                _add_amk(clauses, [x(u, c) for u in q_verts], 1, alloc)
            for u in q_verts:
                uncov[u] &= ~q_mask
    for u in range(n):
        for w in _iter_bits(uncov[u]):
            if w > u:
                for c in range(k):
                    clauses.append([-x(u, c), -x(w, c)])

    star_masks = {adj_mask[v] | (1 << v) for v in range(n)}
    exact_cnt = 0
    near_cnt = 0
    used_near: list[int] = []
    for q_mask, q_verts in cliques:
        if q_mask in star_masks:
            continue
        qlen = len(q_verts)
        if qlen >= k:
            if exact_cnt < 2 * n:
                q0 = q_verts[:k]
                for c in range(k):
                    clauses.append([x(u, c) for u in q0])
                exact_cnt += 1
        elif qlen >= 4 and 1 <= k - qlen <= 3 and near_cnt < min(n, 40):
            if any((q_mask & prev_m) == q_mask for prev_m in used_near):
                continue
            used_near.append(q_mask)
            near_cnt += 1
            y = [alloc() for _ in range(k)]
            for c in range(k):
                yc = y[c]
                clauses.append([-yc] + [x(u, c) for u in q_verts])
                if qlen <= 20:
                    for u in q_verts:
                        clauses.append([-x(u, c), yc])
            _add_amk(clauses, [-yc for yc in y], k - qlen, alloc)

    # 5. Sound symmetry breaking per connected component: Shift-to-0 + Reversal + Twins
    visited = [False] * n
    for start in range(n):
        if visited[start]:
            continue
        comp: list[int] = []
        dq = deque([start])
        visited[start] = True
        while dq:
            u = dq.popleft()
            comp.append(u)
            for w in nbrs[u]:
                if not visited[w]:
                    visited[w] = True
                    dq.append(w)
        comp.sort()
        if len(comp) == 1:
            if span >= 1:
                clauses.append([x(comp[0], 0)])
            continue
        if span == 0:
            continue

        clauses.append([x(v, 0) for v in comp])

        false_groups: dict[int, list[int]] = defaultdict(list)
        true_groups: dict[int, list[int]] = defaultdict(list)
        for v in comp:
            false_groups[adj_mask[v]].append(v)
            true_groups[adj_mask[v] | (1 << v)].append(v)

        twin_classes: list[tuple[bool, list[int]]] = []
        twin_of: dict[int, int] = {}
        for is_true, groups in ((False, false_groups), (True, true_groups)):
            for key in sorted(groups):
                grp = groups[key]
                if len(grp) >= 2:
                    idx = len(twin_classes)
                    twin_classes.append((is_true, grp))
                    for v in grp:
                        twin_of[v] = idx

        p = max(comp, key=lambda v: (deg[v], sum(deg[u] for u in nbrs[v]), -v))
        if p in twin_of:
            is_true, grp = twin_classes[twin_of[p]]
            twin_classes[twin_of[p]] = (is_true, [p] + [v for v in grp if v != p])
            clauses.append([o_lit(p, (span - 1) // 2)])
        else:
            clauses.append([o_lit(p, span // 2)])
            if span >= 4 and span % 2 == 0:
                h = span // 2
                q = max(nbrs[p], key=lambda u: (deg[u], -u))
                if q in twin_of:
                    is_true, grp = twin_classes[twin_of[q]]
                    twin_classes[twin_of[q]] = (is_true, [q] + [v for v in grp if v != q])
                clauses.append([-x(p, h), o_lit(q, h - 2)])

        for is_true, grp in twin_classes:
            if not is_true:
                for i in range(len(grp) - 1):
                    a, b = grp[i], grp[i + 1]
                    clauses.append([-o_lit(b, 0)])
                    clauses.append([o_lit(a, span - 1)])
                    for c in range(1, span):
                        clauses.append([-o_lit(b, c), o_lit(a, c - 1)])
            elif span >= 2:
                for i in range(len(grp) - 1):
                    a, b = grp[i], grp[i + 1]
                    clauses.append([-o_lit(b, 1)])
                    clauses.append([o_lit(a, span - 2)])
                    for c in range(2, span):
                        clauses.append([-o_lit(b, c), o_lit(a, c - 2)])

    return nv[0], clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    n = meta["n"]
    if n == 0:
        return {"labeling": []}
    k = meta["span"] + 1
    max_x = n * k
    labeling = [0] * n
    for lit in model_lits:
        if 0 < lit <= max_x:
            v, c = divmod(lit - 1, k)
            labeling[v] = c
    return {"labeling": labeling}
