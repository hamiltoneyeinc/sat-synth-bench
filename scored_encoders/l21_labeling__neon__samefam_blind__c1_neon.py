import math


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = int(instance["n"])
    span = int(instance["span"])
    raw_edges = instance["edges"]

    if n == 0:
        return 1, [[1]], {"n": 0, "k": 0}
    if span < 0:
        return 1, [[1], [-1]], {"n": n, "k": 0}

    k = span + 1
    adj = [0] * n
    edge_set: set[tuple[int, int]] = set()
    for e in raw_edges:
        u, v = int(e[0]), int(e[1])
        if u == v:
            continue
        if u > v:
            u, v = v, u
        if (u, v) not in edge_set:
            edge_set.add((u, v))
            adj[u] |= 1 << v
            adj[v] |= 1 << u

    edges = sorted(edge_set)
    deg = [m.bit_count() for m in adj]
    nbrs: list[list[int]] = []
    for v in range(n):
        lst: list[int] = []
        m = adj[v]
        while m:
            lsb = m & -m
            lst.append(lsb.bit_length() - 1)
            m ^= lsb
        nbrs.append(lst)

    adj2 = [0] * n
    for v in range(n):
        m2 = adj[v]
        for u in nbrs[v]:
            m2 |= adj[u]
        adj2[v] = m2 & ~(1 << v)
    deg2 = [m.bit_count() for m in adj2]

    nvars = n * k
    clauses: list[list[int]] = []

    def new_var() -> int:
        nonlocal nvars
        nvars += 1
        return nvars

    def x(v: int, c: int) -> int:
        return 1 + v * k + c

    def encode_amo(lits: list[int]) -> None:
        m = len(lits)
        if m <= 1:
            return
        if m <= 7:
            for i in range(m):
                li = -lits[i]
                for j in range(i + 1, m):
                    clauses.append([li, -lits[j]])
            return
        p = math.isqrt(m)
        if p * p < m:
            p += 1
        q = (m + p - 1) // p
        rows = [new_var() for _ in range(p)]
        cols = [new_var() for _ in range(q)]
        for idx, lit in enumerate(lits):
            r, c_idx = divmod(idx, q)
            clauses.append([-lit, rows[r]])
            clauses.append([-lit, cols[c_idx]])
        encode_amo(rows)
        encode_amo(cols)

    def encode_amk(lits: list[int], bound: int) -> None:
        m = len(lits)
        if bound >= m:
            return
        if bound <= 0:
            for lit in lits:
                clauses.append([-lit])
            return
        if bound == 1:
            encode_amo(lits)
            return
        prev: list[int] = []
        for i in range(m - 1):
            li = lits[i]
            cols = min(i + 1, bound)
            curr = [new_var() for _ in range(cols)]
            clauses.append([-li, curr[0]])
            if i > 0:
                clauses.append([-prev[0], curr[0]])
                for j in range(1, cols):
                    clauses.append([-li, -prev[j - 1], curr[j]])
                    if j < len(prev):
                        clauses.append([-prev[j], curr[j]])
                if i >= bound:
                    clauses.append([-li, -prev[bound - 1]])
            prev = curr
        clauses.append([-lits[m - 1], -prev[bound - 1]])

    # Vertex ALO, AMO, and sound degree-based domain pruning
    for v in range(n):
        v_lits = [x(v, c) for c in range(k)]
        clauses.append(v_lits)
        encode_amo(v_lits)
        d = deg[v]
        if d > 0:
            for c in range(k):
                forb = 1 + (1 if c > 0 else 0) + (1 if c < span else 0)
                if d > k - forb:
                    clauses.append([-x(v, c)])

    # Per-component sound twin-ordering + label-reversal symmetry breaking
    seen = [False] * n
    for start in range(n):
        if seen[start]:
            continue
        comp = [start]
        seen[start] = True
        head = 0
        while head < len(comp):
            u = comp[head]
            head += 1
            for w in nbrs[u]:
                if not seen[w]:
                    seen[w] = True
                    comp.append(w)
        comp.sort()
        if len(comp) == 1:
            clauses.append([x(comp[0], 0)])
            continue

        false_groups: dict[int, list[int]] = {}
        true_groups: dict[int, list[int]] = {}
        for v in comp:
            false_groups.setdefault(adj[v], []).append(v)
            true_groups.setdefault(adj[v] | (1 << v), []).append(v)

        twin_class: dict[int, tuple[list[int], int]] = {}
        for grp in false_groups.values():
            if len(grp) >= 2:
                for v in grp:
                    twin_class[v] = (grp, 1)
        for grp in true_groups.values():
            if len(grp) >= 2:
                for v in grp:
                    twin_class[v] = (grp, 2)
        for v in comp:
            if v not in twin_class:
                twin_class[v] = ([v], 1)

        done_reps: set[int] = set()
        for v in comp:
            grp, gap = twin_class[v]
            rep = grp[0]
            if len(grp) < 2 or rep in done_reps:
                continue
            done_reps.add(rep)
            t = len(grp)
            for j, u in enumerate(grp):
                lo = gap * j
                hi = span - gap * (t - 1 - j)
                for c in range(min(lo, k)):
                    clauses.append([-x(u, c)])
                for c in range(max(hi + 1, 0), k):
                    clauses.append([-x(u, c)])
            if span >= 1:
                for j in range(t - 1):
                    u1, u2 = grp[j], grp[j + 1]
                    ge = [0] * k
                    ge[span] = new_var()
                    clauses.append([-x(u1, span), ge[span]])
                    for c in range(span - 1, 0, -1):
                        gv = new_var()
                        ge[c] = gv
                        clauses.append([-x(u1, c), gv])
                        clauses.append([-ge[c + 1], gv])
                    if gap == 1:
                        for c in range(1, k):
                            clauses.append([-x(u2, c), -ge[c]])
                    else:
                        for c in range(2, k):
                            clauses.append([-x(u2, c), -ge[c - 1]])

        v0 = min(comp, key=lambda v: (-deg[v], v))
        grp0, gap0 = twin_class[v0]
        t0 = len(grp0)
        max_v0 = (span - gap0 * (t0 - 1)) // 2
        for c in range(max(max_v0 + 1, 0), k):
            clauses.append([-x(v0, c)])
        if t0 == 1 and span % 2 == 0 and span >= 2:
            mid = span // 2
            w = min(nbrs[v0], key=lambda u: (-deg[u], u))
            v1 = twin_class[w][0][0]
            for c in range(mid + 1, k):
                clauses.append([-x(v0, mid), -x(v1, c)])

    # Polynomial-time G^2 maximal cliques for compact AMO and Hall surjectivity
    order_g2 = sorted(range(n), key=lambda v: (-deg2[v], v))
    use_dyn = n <= 80

    def extend_clique(cm: int, common: int) -> int:
        if use_dyn:
            while common:
                best_w = -1
                best_sc = -1
                tmp = common
                while tmp:
                    lsb = tmp & -tmp
                    w = lsb.bit_length() - 1
                    tmp ^= lsb
                    sc = (adj2[w] & common).bit_count()
                    if sc > best_sc:
                        best_sc = sc
                        best_w = w
                cm |= 1 << best_w
                common &= adj2[best_w]
        else:
            for w in order_g2:
                if (common >> w) & 1:
                    cm |= 1 << w
                    common &= adj2[w]
                    if not common:
                        break
        return cm

    raw_cliques: set[int] = set()
    seen_seeds: set[int] = set()
    for v in range(n):
        if deg[v] >= 2:
            seed = adj[v] | (1 << v)
            if seed in seen_seeds:
                continue
            seen_seeds.add(seed)
            common = adj2[v]
            for u in nbrs[v]:
                common &= adj2[u]
            raw_cliques.add(extend_clique(seed, common))
    for v in order_g2[:min(n, 48)]:
        if deg2[v] >= 2:
            raw_cliques.add(extend_clique(1 << v, adj2[v]))

    sorted_cm = sorted(raw_cliques, key=lambda cm: (-cm.bit_count(), cm))
    cliques: list[tuple[int, list[int]]] = []
    kept_masks: list[int] = []
    for cm in sorted_cm:
        if any((km & cm) == cm for km in kept_masks):
            continue
        kept_masks.append(cm)
        verts: list[int] = []
        tmp = cm
        while tmp:
            lsb = tmp & -tmp
            verts.append(lsb.bit_length() - 1)
            tmp ^= lsb
        cliques.append((cm, verts))

    covered = [0] * n
    over_k_emitted = False
    eq_k_count = 0
    near_k_count = 0

    for cm, verts in cliques:
        sz = len(verts)
        if sz >= 8:
            uncov = 0
            for u in verts:
                uncov += ((cm & ~covered[u]) & ~((1 << (u + 1)) - 1)).bit_count()
            if uncov > 3 * sz:
                for c in range(k):
                    encode_amo([x(u, c) for u in verts])
                for u in verts:
                    covered[u] |= cm & ~(1 << u)

        if sz > k:
            if not over_k_emitted:
                over_k_emitted = True
                sub = verts[:k]
                for c in range(k):
                    clauses.append([x(u, c) for u in sub])
        elif sz == k:
            if eq_k_count < 16:
                eq_k_count += 1
                for c in range(k):
                    clauses.append([x(u, c) for u in verts])
        elif sz == k - 1 and sz >= 4 and near_k_count < 8 and n * k <= 6000:
            if not any((cm & ~(adj[u] | (1 << u))) == 0 for u in verts):
                near_k_count += 1
                z_neg: list[int] = []
                for c in range(k):
                    zv = new_var()
                    z_neg.append(-zv)
                    for u in verts:
                        clauses.append([-x(u, c), zv])
                    clauses.append([-zv] + [x(u, c) for u in verts])
                encode_amo(z_neg)

    # Distance-1 constraints (|f(u) - f(v)| >= 2)
    if span >= 2 and len(edges) > 3 * n:
        p_vars: list[list[int]] = [[] for _ in range(n)]
        for v in range(n):
            if deg[v] > 0:
                pv = [new_var() for _ in range(span)]
                p_vars[v] = pv
                for c in range(span):
                    clauses.append([-x(v, c), pv[c]])
                    clauses.append([-x(v, c + 1), pv[c]])
        for u, v in edges:
            pu, pv = p_vars[u], p_vars[v]
            for c in range(span):
                clauses.append([-pu[c], -pv[c]])
            covered[u] |= 1 << v
            covered[v] |= 1 << u
    else:
        for u, v in edges:
            if not ((covered[u] >> v) & 1):
                for c in range(k):
                    clauses.append([-x(u, c), -x(v, c)])
                covered[u] |= 1 << v
                covered[v] |= 1 << u
            for c in range(span):
                clauses.append([-x(u, c), -x(v, c + 1)])
                clauses.append([-x(u, c + 1), -x(v, c)])

    # Remaining uncovered distance-2 pairs (f(u) != f(v))
    for u in range(n):
        rem = adj2[u] & ~covered[u] & ~((1 << (u + 1)) - 1)
        while rem:
            lsb = rem & -rem
            v = lsb.bit_length() - 1
            rem ^= lsb
            for c in range(k):
                clauses.append([-x(u, c), -x(v, c)])

    # Tight neighborhood occupancy and cardinality constraints
    y_cache: dict[int, list[int]] = {}
    amk_done: set[int] = set()
    for v in range(n):
        d = deg[v]
        slack = k - d
        if d < 2 or slack < 2 or slack > 4:
            continue
        if slack == 4 and n * k > 4000:
            continue
        if slack == 3 and n * k > 8000:
            continue
        mask = adj[v]
        yv = y_cache.get(mask)
        if yv is None:
            yv = [new_var() for _ in range(k)]
            y_cache[mask] = yv
            nv = nbrs[v]
            for c in range(k):
                yc = yv[c]
                for u in nv:
                    clauses.append([-x(u, c), yc])
                clauses.append([-yc] + [x(u, c) for u in nv])
        for c in range(k):
            xv = -x(v, c)
            clauses.append([xv, -yv[c]])
            if c > 0:
                clauses.append([xv, -yv[c - 1]])
            if c < span:
                clauses.append([xv, -yv[c + 1]])
        if slack == 2:
            for a in range(2, k):
                clauses.append([-x(v, 0), yv[a]])
            for a in range(span - 1):
                clauses.append([-x(v, span), yv[a]])
        else:
            if slack == 3 and span <= 12:
                for c in range(1, span):
                    xv = -x(v, c)
                    for a in range(k):
                        if abs(a - c) >= 2:
                            clauses.append([xv, yv[a]])
            if mask not in amk_done:
                amk_done.add(mask)
                encode_amk([-yc for yc in yv], slack)

    return nvars, clauses, {"n": n, "k": k}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    n = int(meta["n"])
    k = int(meta["k"])
    if n == 0 or k == 0:
        return {"labeling": []}
    pos = {lit for lit in model_lits if lit > 0}
    labeling: list[int] = []
    for v in range(n):
        base = 1 + v * k
        val = 0
        for c in range(k):
            if (base + c) in pos:
                val = c
                break
        labeling.append(val)
    return {"labeling": labeling}
