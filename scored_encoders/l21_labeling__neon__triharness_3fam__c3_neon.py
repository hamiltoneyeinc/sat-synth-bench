"""SAT encoder and decoder for Non-Triangular Graph L(2,1)-Labeling."""

from __future__ import annotations

_popcount = (
    int.bit_count
    if hasattr(int, "bit_count")
    else (lambda m: bin(m).count("1"))
)


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    """Encode L(2,1)-labeling as an equisatisfiable CNF."""
    n = int(instance["n"])
    span = int(instance["span"])
    raw_edges = instance["edges"]

    if n == 0:
        return 0, [], {"n": 0, "span": span}
    if span < 0:
        return 1, [[1], [-1]], {"n": n, "span": span}

    k = span + 1
    adj_sets = [set() for _ in range(n)]
    for e in raw_edges:
        u, v = int(e[0]), int(e[1])
        if u != v:
            adj_sets[u].add(v)
            adj_sets[v].add(u)
    adj = [sorted(s) for s in adj_sets]
    deg = [len(a) for a in adj]

    nvars = 0
    clauses: list[list[int]] = []
    add = clauses.append

    def new_var() -> int:
        nonlocal nvars
        nvars += 1
        return nvars

    def encode_tree_amo_or(lits: list[int], root: int) -> None:
        cur = list(lits)
        while len(cur) > 2:
            nxt = []
            i = 0
            m = len(cur)
            while i + 1 < m:
                a, b = cur[i], cur[i + 1]
                p = new_var()
                add([-a, p])
                add([-b, p])
                add([-a, -b])
                add([-p, a, b])
                nxt.append(p)
                i += 2
            if i < m:
                nxt.append(cur[i])
            cur = nxt
        a, b = cur[0], cur[1]
        add([-a, root])
        add([-b, root])
        add([-a, -b])
        add([-root, a, b])

    def encode_amk(lits: list[int], bound: int) -> None:
        m = len(lits)
        if bound >= m:
            return
        if bound <= 0:
            for lit in lits:
                add([-lit])
            return
        if bound == 1 and m <= 5:
            for i in range(m):
                li = lits[i]
                for j in range(i + 1, m):
                    add([-li, -lits[j]])
            return
        prev = [lits[0]]
        for i in range(1, m - 1):
            lim = i + 1 if i + 1 < bound else bound
            curr = [new_var() for _ in range(lim)]
            li = lits[i]
            add([-li, curr[0]])
            add([-prev[0], curr[0]])
            for j in range(1, lim):
                if j < len(prev):
                    add([-prev[j], curr[j]])
                add([-li, -prev[j - 1], curr[j]])
            if len(prev) == bound:
                add([-li, -prev[bound - 1]])
            prev = curr
        add([-lits[m - 1], -prev[bound - 1]])

    # Primary direct variables x[v][c] == v * k + c + 1 meaning f(v) == c
    x = [[new_var() for _ in range(k)] for _ in range(n)]

    # Ladder / order variables o[v][c] meaning f(v) <= c (for 0 <= c <= span - 1)
    o: list[list[int]] = []
    if span == 0:
        for v in range(n):
            add([x[v][0]])
    elif span == 1:
        for v in range(n):
            add([x[v][0], x[v][1]])
            add([-x[v][0], -x[v][1]])
            o.append([x[v][0]])
    else:
        for v in range(n):
            xv = x[v]
            ov = [xv[0]] + [new_var() for _ in range(span - 2)] + [-xv[span]]
            o.append(ov)
            for c in range(1, span):
                add([-ov[c - 1], ov[c]])
                add([-xv[c], ov[c]])
                add([-xv[c], -ov[c - 1]])
                add([-ov[c], ov[c - 1], xv[c]])

    # Neighborhood hub variables y[w][c] <-> OR_{u in N(w)} x[u][c] + AMO + edge rules
    y: list[list[int] | None] = [None] * n
    emitted_d2: set[tuple[int, int]] = set()
    for w in range(n):
        d = deg[w]
        if d < 2:
            continue
        yw = [new_var() for _ in range(k)]
        y[w] = yw
        nw = adj[w]
        if d <= 6:
            for c in range(k):
                yc = yw[c]
                for u in nw:
                    add([-x[u][c], yc])
                add([-yc] + [x[u][c] for u in nw])
            for i in range(d):
                u = nw[i]
                for j in range(i + 1, d):
                    v = nw[j]
                    pair = (u, v)
                    if pair not in emitted_d2:
                        emitted_d2.add(pair)
                        xu, xv = x[u], x[v]
                        for c in range(k):
                            add([-xu[c], -xv[c]])
        else:
            for c in range(k):
                encode_tree_amo_or([x[u][c] for u in nw], yw[c])

        xw = x[w]
        for c in range(k):
            yc = yw[c]
            add([-xw[c], -yc])
            if c > 0:
                add([-xw[c - 1], -yc])
            if c < span:
                add([-xw[c + 1], -yc])

        if span >= 2:
            ow = o[w]
            add([-ow[1], -yw[0]])
            add([-ow[1], -yw[1]])
            add([ow[span - 2], -yw[span - 1]])
            add([ow[span - 2], -yw[span]])
            for c in range(1, span - 1):
                add([-ow[c + 1], ow[c - 1], -yw[c]])
                add([-ow[c + 1], ow[c - 1], -yw[c + 1]])

    # Direct edge constraints for isolated edges (both endpoints of degree 1)
    for u in range(n):
        if deg[u] == 1:
            v = adj[u][0]
            if u < v and deg[v] == 1:
                xu, xv = x[u], x[v]
                for c in range(k):
                    add([-xu[c], -xv[c]])
                    if c < span:
                        add([-xu[c], -xv[c + 1]])
                        add([-xu[c + 1], -xv[c]])

    # Provably sound interior-label pruning when deg(w) == span - 1
    if span >= 2:
        for w in range(n):
            if deg[w] == span - 1:
                xw = x[w]
                for c in range(1, span):
                    add([-xw[c]])

    # Neighborhood cardinality bounds: sum_c (-y[w][c]) <= k - deg(w)
    amk_candidates: list[tuple[int, int, int]] = []
    for w in range(n):
        d = deg[w]
        if d < 2:
            continue
        b = k - d
        yw = y[w]
        assert yw is not None
        if b <= 2:
            encode_amk([-yc for yc in yw], b)
        elif b <= 5 and d >= 3 and b * k <= 160:
            amk_candidates.append((b, -d, w))
    amk_candidates.sort()
    amk_budget = 15000
    for b, _, w in amk_candidates:
        est = b * (k - 1)
        if est <= amk_budget:
            yw = y[w]
            assert yw is not None
            encode_amk([-yc for yc in yw], b)
            amk_budget -= est

    # Bitmask G^2 construction and polynomial-time greedy extra-clique discovery
    adj_mask = [0] * n
    for u in range(n):
        m = 0
        for v in adj[u]:
            m |= 1 << v
        adj_mask[u] = m
    g2_mask = [0] * n
    for u in range(n):
        acc = adj_mask[u]
        for w in adj[u]:
            acc |= adj_mask[w]
        g2_mask[u] = acc & ~(1 << u)
    g2_deg = [_popcount(m) for m in g2_mask]

    nw_masks = {adj_mask[w] | (1 << w) for w in range(n) if deg[w] >= 2}
    order_g2 = sorted(range(n), key=lambda v: (-g2_deg[v], -deg[v], v))
    found_masks: set[int] = set()
    for w in order_g2[: min(n, 200)]:
        if deg[w] >= 2:
            cm = adj_mask[w] | (1 << w)
            cand = g2_mask[w] & ~cm
            for u in adj[w]:
                cand &= g2_mask[u]
                if not cand:
                    break
            if cand:
                for u in order_g2:
                    if (cand >> u) & 1:
                        cm |= 1 << u
                        cand &= g2_mask[u]
                        if not cand:
                            break
                if cm not in nw_masks:
                    found_masks.add(cm)
        if g2_deg[w] >= 3:
            cm = 1 << w
            cand = g2_mask[w]
            for u in order_g2:
                if (cand >> u) & 1:
                    cm |= 1 << u
                    cand &= g2_mask[u]
                    if not cand:
                        break
            if cm not in nw_masks:
                found_masks.add(cm)

    extra_cliques: list[tuple[int, list[int], int]] = []
    for cm in found_masks:
        verts = []
        tmp = cm
        while tmp:
            lsb = tmp & -tmp
            verts.append(lsb.bit_length() - 1)
            tmp ^= lsb
        extra_cliques.append((len(verts), verts, cm))
    extra_cliques.sort(key=lambda t: (-t[0], t[1]))

    kept_masks: list[int] = []
    kept_gt_k = False
    eq_k_count = 0
    tight_count = 0
    for sz, verts, cm in extra_cliques:
        if any((cm & km) == cm for km in kept_masks):
            continue
        if sz > k:
            if kept_gt_k:
                continue
            kept_gt_k = True
            kept_masks.append(cm)
            c_prime = verts[:k]
            v_star = verts[k]
            for c in range(k):
                yc = new_var()
                for u in c_prime:
                    add([-x[u][c], yc])
                add([-yc] + [x[u][c] for u in c_prime])
                add([yc])
                add([-x[v_star][c], -yc])
        elif sz == k:
            if eq_k_count >= 25:
                continue
            eq_k_count += 1
            kept_masks.append(cm)
            for c in range(k):
                add([x[u][c] for u in verts])
        elif sz >= 4 and (k - sz) <= 3 and sz <= 40 and tight_count < 20:
            if any((cm & nwm) == cm for nwm in nw_masks):
                continue
            est = (k - sz) * (k - 1)
            if est <= amk_budget:
                tight_count += 1
                kept_masks.append(cm)
                yc_list = [new_var() for _ in range(k)]
                for c in range(k):
                    encode_tree_amo_or([x[u][c] for u in verts], yc_list[c])
                encode_amk([-yc for yc in yc_list], k - sz)
                amk_budget -= est

    # Connected-component symmetry breaking: isolated fix, label reflection, twins
    if span >= 1:
        comp_id = [-1] * n
        components: list[list[int]] = []
        for start in range(n):
            if comp_id[start] != -1:
                continue
            cid = len(components)
            comp_id[start] = cid
            queue = [start]
            qi = 0
            while qi < len(queue):
                u = queue[qi]
                qi += 1
                for v in adj[u]:
                    if comp_id[v] == -1:
                        comp_id[v] = cid
                        queue.append(v)
            queue.sort()
            components.append(queue)

        false_groups: dict[tuple[int, ...], list[int]] = {}
        true_groups: dict[tuple[int, ...], list[int]] = {}
        for v in range(n):
            if deg[v] >= 1:
                false_groups.setdefault(tuple(adj[v]), []).append(v)
                true_groups.setdefault(tuple(sorted(adj[v] + [v])), []).append(v)

        twin_class_of: dict[int, int] = {}
        twin_classes: list[list[int]] = []
        for grp in list(false_groups.values()) + list(true_groups.values()):
            if len(grp) >= 2:
                grp.sort()
                idx = len(twin_classes)
                twin_classes.append(grp)
                for v in grp:
                    twin_class_of[v] = idx

        excluded_from_twins: set[int] = set()
        for comp in components:
            if len(comp) == 1:
                add([x[comp[0]][0]])
                continue
            v0 = min(comp, key=lambda v: (-deg[v], -g2_deg[v], v))
            if v0 in twin_class_of:
                add([o[v0][(span - 1) // 2]])
            else:
                half = span // 2
                add([o[v0][half]])
                if span >= 2 and span % 2 == 0:
                    v1 = min(
                        adj[v0],
                        key=lambda v: (
                            1 if v in twin_class_of else 0,
                            -deg[v],
                            -g2_deg[v],
                            v,
                        ),
                    )
                    add([-x[v0][half], o[v1][half - 1]])
                    excluded_from_twins.add(v1)

        for grp in twin_classes:
            filtered = [v for v in grp if v not in excluded_from_twins]
            for i in range(len(filtered) - 1):
                ou, ov = o[filtered[i]], o[filtered[i + 1]]
                add([-ov[0]])
                for c in range(1, span):
                    add([-ov[c], ou[c - 1]])
                add([ou[span - 1]])

    return nvars, clauses, {"n": n, "span": span}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    """Decode a SAT model into an L(2,1)-labeling witness."""
    n = meta["n"]
    if n == 0:
        return {"labeling": []}
    k = meta["span"] + 1
    limit = n * k
    labeling = [0] * n
    for lit in model_lits:
        if 1 <= lit <= limit:
            idx = lit - 1
            labeling[idx // k] = idx % k
    return {"labeling": labeling}
