def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = int(instance["n"])
    span = int(instance["span"])
    edges_raw = instance["edges"]

    if n == 0:
        return 1, [[1]], {"n": 0, "span": span, "x_base": []}
    if span < 0:
        return 1, [[1], [-1]], {"n": n, "span": span, "x_base": []}

    K = span + 1
    adj_mask = [0] * n
    edge_list: list[tuple[int, int]] = []
    for e in edges_raw:
        u, v = int(e[0]), int(e[1])
        if u == v:
            continue
        if u > v:
            u, v = v, u
        if not ((adj_mask[u] >> v) & 1):
            adj_mask[u] |= 1 << v
            adj_mask[v] |= 1 << u
            edge_list.append((u, v))
    edge_list.sort()

    adj: list[list[int]] = [[] for _ in range(n)]
    for u, v in edge_list:
        adj[u].append(v)
        adj[v].append(u)
    deg = [len(adj[u]) for u in range(n)]

    if not edge_list:
        return n, [[i + 1] for i in range(n)], {"n": n, "span": span, "x_base": [0] * n}

    g2_mask = [0] * n
    for u in range(n):
        if deg[u] == 0:
            continue
        m = adj_mask[u]
        for v in adj[u]:
            m |= adj_mask[v]
        g2_mask[u] = m & ~(1 << u)
    g2_deg = [m.bit_count() for m in g2_mask]

    visited = [False] * n
    sym_v0: list[int] = []
    sym_v1: list[tuple[int, int]] = []
    twin_classes: list[list[int]] = []
    for start in range(n):
        if visited[start] or deg[start] == 0:
            continue
        comp: list[int] = []
        stack = [start]
        visited[start] = True
        while stack:
            u = stack.pop()
            comp.append(u)
            for v in adj[u]:
                if not visited[v]:
                    visited[v] = True
                    stack.append(v)
        comp.sort()
        v0 = max(comp, key=lambda u: (deg[u], g2_deg[u], -u))
        sym_v0.append(v0)
        excl = {v0}
        if span % 2 == 0:
            v1 = max(adj[v0], key=lambda u: (deg[u], g2_deg[u], -u))
            sym_v1.append((v0, v1))
            excl.add(v1)
        ft_map: dict[int, list[int]] = {}
        tt_map: dict[int, list[int]] = {}
        for u in comp:
            if u in excl:
                continue
            ft_map.setdefault(adj_mask[u], []).append(u)
            tt_map.setdefault(adj_mask[u] | (1 << u), []).append(u)
        used_t: set[int] = set()
        for grp in ft_map.values():
            if len(grp) >= 2:
                twin_classes.append(grp)
                used_t.update(grp)
        for grp in tt_map.values():
            if len(grp) >= 2:
                rem = [u for u in grp if u not in used_t]
                if len(rem) >= 2:
                    twin_classes.append(rem)
                    used_t.update(rem)

    twin_verts = {u for grp in twin_classes for u in grp}

    nvars = 0
    clauses: list[list[int]] = []
    add = clauses.append

    def new_var() -> int:
        nonlocal nvars
        nvars += 1
        return nvars

    def emit_amo(lits: list[int]) -> None:
        m = len(lits)
        if m <= 1:
            return
        if m <= 5:
            for i in range(m):
                li = -lits[i]
                for j in range(i + 1, m):
                    add([li, -lits[j]])
            return
        s = lits[0]
        for i in range(1, m - 1):
            ns = new_var()
            li = lits[i]
            add([-li, ns])
            add([-s, ns])
            add([-s, -li])
            s = ns
        add([-s, -lits[m - 1]])

    def emit_amo_with_or(lits: list[int], emit_pairwise: bool = True) -> int:
        m = len(lits)
        if m == 1:
            return lits[0]
        if m <= 4:
            u = new_var()
            for l in lits:
                add([-l, u])
            add([-u] + lits)
            if emit_pairwise:
                for i in range(m):
                    li = -lits[i]
                    for j in range(i + 1, m):
                        add([li, -lits[j]])
            return u
        s = lits[0]
        for i in range(1, m):
            ns = new_var()
            li = lits[i]
            add([-li, ns])
            add([-s, ns])
            add([-s, -li])
            s = ns
        add([-s] + lits)
        return s

    def emit_at_most_k(lits: list[int], k: int) -> None:
        m = len(lits)
        if k >= m:
            return
        if k <= 0:
            for l in lits:
                add([-l])
            return
        if k == 1:
            emit_amo(lits)
            return
        prev = [lits[0]]
        for i in range(1, m - 1):
            lim = i + 1 if i + 1 < k else k
            cur = [new_var() for _ in range(lim)]
            li = lits[i]
            add([-li, cur[0]])
            add([-prev[0], cur[0]])
            plen = len(prev)
            for j in range(1, lim):
                if j < plen:
                    add([-prev[j], cur[j]])
                add([-li, -prev[j - 1], cur[j]])
            if i >= k:
                add([-li, -prev[k - 1]])
            prev = cur
        add([-lits[m - 1], -prev[k - 1]])

    x_base = [0] * n
    for v in range(n):
        if deg[v] > 0:
            x_base[v] = nvars + 1
            nvars += K

    le_vars: dict[int, list[int]] = {}
    for v in range(n):
        if deg[v] == 0:
            continue
        bv = x_base[v]
        xv = [bv + c for c in range(K)]
        add(xv)
        if v in twin_verts and K >= 6:
            le = [0] * span
            le[0] = xv[0]
            for c in range(1, span):
                nc = new_var()
                le[c] = nc
                add([-xv[c], nc])
                add([-le[c - 1], nc])
                add([-le[c - 1], -xv[c]])
                add([-nc, le[c - 1], xv[c]])
            add([-le[span - 1], -xv[span]])
            le_vars[v] = le
        else:
            emit_amo(xv)
        d = deg[v]
        for c in range(K):
            avail = (c - 1 if c > 1 else 0) + (span - c - 1 if span - c > 1 else 0)
            if avail < d:
                add([-(bv + c)])

    mid = span // 2
    for v0 in sym_v0:
        b0 = x_base[v0]
        for c in range(mid + 1, K):
            add([-(b0 + c)])
    for v0, v1 in sym_v1:
        l0 = -(x_base[v0] + mid)
        b1 = x_base[v1]
        for c in range(mid + 1, K):
            add([l0, -(b1 + c)])
    for grp in twin_classes:
        for i in range(len(grp) - 1):
            u, v = grp[i], grp[i + 1]
            if K <= 5:
                bu, bv = x_base[u], x_base[v]
                for c1 in range(K):
                    for c2 in range(c1 + 1):
                        add([-(bu + c1), -(bv + c2)])
            else:
                add([-x_base[v]])
                add([-(x_base[u] + span)])
                lu, lv = le_vars[u], le_vars[v]
                for c in range(1, span):
                    add([-lv[c], lu[c - 1]])

    uncovered_g2 = g2_mask[:]
    covered_edge: set[tuple[int, int]] = set()
    used_n_cache: dict[int, list[int]] = {}
    tight_star_masks: set[int] = set()

    def link_star(w: int, used_n: list[int], r: int) -> None:
        bw = x_base[w]
        for c in range(K):
            add([-(bw + c), -used_n[c]])
        for c in range(span):
            add([-(bw + c), -used_n[c + 1]])
            add([-(bw + c + 1), -used_n[c]])
        if r == 2 and span >= 3:
            add([-bw, used_n[span - 1]])
            add([-bw, used_n[span]])
            add([-(bw + span), used_n[0]])
            add([-(bw + span), used_n[1]])
        for u in adj[w]:
            covered_edge.add((w, u) if w < u else (u, w))
            uncovered_g2[u] &= ~(1 << w)
        uncovered_g2[w] &= ~adj_mask[w]

    for w in range(n):
        d = deg[w]
        r = K - d
        if d < 2 or r < 2 or r > 4:
            continue
        am = adj_mask[w]
        if am not in used_n_cache:
            nw = adj[w]
            if d >= 5:
                used_n = [emit_amo_with_or([x_base[u] + c for u in nw], True) for c in range(K)]
                for u in nw:
                    uncovered_g2[u] &= ~(am ^ (1 << u))
            else:
                used_n = [emit_amo_with_or([x_base[u] + c for u in nw], False) for c in range(K)]
            used_n_cache[am] = used_n
            if r == 2 and span >= 3:
                for c in range(2, span - 1):
                    add([used_n[c]])
            else:
                emit_at_most_k([-u for u in used_n], r)
        link_star(w, used_n_cache[am], r)
        tight_star_masks.add(am)
        tight_star_masks.add(am | (1 << w))

    order_g2 = sorted((u for u in range(n) if deg[u] > 0), key=lambda u: (-g2_deg[u], u))
    order_deg = sorted((u for u in range(n) if deg[u] > 0), key=lambda u: (-deg[u], -g2_deg[u], u))

    def grow_g2_clique(seed: list[int], cand: int) -> tuple[list[int], int]:
        clq = list(seed)
        cmask = 0
        for v in clq:
            cmask |= 1 << v
        if n <= 350:
            while cand:
                best_v = -1
                best_s = -1
                tmp = cand
                while tmp:
                    lsb = tmp & -tmp
                    v = lsb.bit_length() - 1
                    tmp ^= lsb
                    sc = (cand & g2_mask[v]).bit_count()
                    if sc > best_s or (sc == best_s and v < best_v):
                        best_s = sc
                        best_v = v
                clq.append(best_v)
                cmask |= 1 << best_v
                cand &= g2_mask[best_v]
        else:
            for v in order_g2:
                if (cand >> v) & 1:
                    clq.append(v)
                    cmask |= 1 << v
                    cand &= g2_mask[v]
                    if not cand:
                        break
        return clq, cmask

    min_interest = min(6, max(3, K - 4))
    cand_cliques: dict[int, list[int]] = {}
    for u in order_g2[:48]:
        if g2_deg[u] + 1 < min_interest:
            break
        clq, cmask = grow_g2_clique([u], g2_mask[u])
        if len(clq) >= min_interest and cmask not in cand_cliques:
            cand_cliques[cmask] = clq
    for w in order_deg[:24]:
        if deg[w] < 2:
            break
        seed = [w] + adj[w]
        cand = g2_mask[w]
        for u in adj[w]:
            cand &= g2_mask[u]
        clq, cmask = grow_g2_clique(seed, cand)
        if len(clq) >= min_interest and cmask not in cand_cliques:
            cand_cliques[cmask] = clq

    sorted_cliques = sorted(cand_cliques.items(), key=lambda kv: (-len(kv[1]), kv[0]))
    card_masks: list[int] = []
    for cmask, clq in sorted_cliques:
        q = len(clq)
        uncov = sum((uncovered_g2[u] & cmask).bit_count() for u in clq) // 2
        is_sub = any((cmask & pm) == cmask for pm in card_masks)
        need_card = q >= 3 and K - q <= 4 and cmask not in tight_star_masks and not is_sub and len(card_masks) < 64
        need_comp = q >= 6 and uncov >= 3 * q
        if not need_card and not need_comp:
            continue
        if need_card:
            card_masks.append(cmask)
            if q >= K:
                pref, rest = clq[:K], clq[K:]
                for c in range(K):
                    up = emit_amo_with_or([x_base[v] + c for v in pref], True)
                    add([up])
                    if rest:
                        emit_amo([up] + [x_base[v] + c for v in rest])
            else:
                used_c = [emit_amo_with_or([x_base[v] + c for v in clq], True) for c in range(K)]
                emit_at_most_k([-u for u in used_c], K - q)
        else:
            for c in range(K):
                emit_amo([x_base[v] + c for v in clq])
        for u in clq:
            uncovered_g2[u] &= ~(cmask ^ (1 << u))

    for w in order_deg:
        d = deg[w]
        if d < 6:
            break
        am = adj_mask[w]
        nw = adj[w]
        uncov = sum((uncovered_g2[u] & am).bit_count() for u in nw) // 2
        if uncov >= 3 * d:
            if am not in used_n_cache:
                used_n_cache[am] = [emit_amo_with_or([x_base[u] + c for u in nw], True) for c in range(K)]
                for u in nw:
                    uncovered_g2[u] &= ~(am ^ (1 << u))
            link_star(w, used_n_cache[am], K - d)

    for u in range(n):
        m = uncovered_g2[u] >> (u + 1)
        if not m:
            continue
        bu = x_base[u]
        base_v = u + 1
        while m:
            lsb = m & -m
            bv = x_base[base_v + lsb.bit_length() - 1]
            for c in range(K):
                add([-(bu + c), -(bv + c)])
            m ^= lsb

    for u, v in edge_list:
        if (u, v) in covered_edge:
            continue
        bu, bv = x_base[u], x_base[v]
        for c in range(span):
            add([-(bu + c), -(bv + c + 1)])
            add([-(bu + c + 1), -(bv + c)])

    return nvars, clauses, {"n": n, "span": span, "x_base": x_base}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    n = meta["n"]
    span = meta["span"]
    x_base = meta["x_base"]
    pos = {lit for lit in model_lits if lit > 0}
    labeling = [0] * n
    for v in range(n):
        base = x_base[v]
        if base == 0:
            continue
        for c in range(span + 1):
            if (base + c) in pos:
                labeling[v] = c
                break
    return {"labeling": labeling}
