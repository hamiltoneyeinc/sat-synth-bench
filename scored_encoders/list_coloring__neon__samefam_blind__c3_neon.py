"""Sound, high-performance SAT encoder for list_coloring (CaDiCaL 3.1.0 + LRAT)."""

from collections import defaultdict


def _iter_bits(mask: int):
    while mask:
        lsb = mask & -mask
        yield lsb.bit_length() - 1
        mask ^= lsb


def _add_amo(lits: list[int], clauses: list[list[int]], new_var) -> None:
    k = len(lits)
    if k <= 1:
        return
    if k <= 6:
        for i in range(k):
            li = lits[i]
            for j in range(i + 1, k):
                lj = lits[j]
                if li != -lj:
                    clauses.append([-li, -lj])
        return
    if lits[0] != -lits[1]:
        clauses.append([-lits[0], -lits[1]])
    s = new_var()
    clauses.append([-lits[0], s])
    clauses.append([-lits[1], s])
    for i in range(2, k - 1):
        li = lits[i]
        ns = new_var()
        clauses.append([-s, -li])
        clauses.append([-s, ns])
        clauses.append([-li, ns])
        s = ns
    clauses.append([-s, -lits[k - 1]])


def _emit_twin_order(
    twins: list[int],
    c_idxs: list[int],
    lit_map: list[dict[int, int]],
    clauses: list[list[int]],
    add_unit,
    new_var,
) -> None:
    q = len(twins)
    k = len(c_idxs)
    for i, v in enumerate(twins):
        lm = lit_map[v]
        for r in range(i):
            add_unit(-lm[c_idxs[r]])
        for r in range(k - q + i + 1, k):
            add_unit(-lm[c_idxs[r]])
    span = k - q + 1
    if span <= 1:
        return
    for i in range(q - 1):
        lu = lit_map[twins[i]]
        lv = lit_map[twins[i + 1]]
        hi = k - q + i
        if span <= 10:
            for r0 in range(i + 2, hi + 1):
                c0 = c_idxs[r0]
                for r1 in range(i + 1, r0):
                    clauses.append([-lu[c0], -lv[c_idxs[r1]]])
        else:
            prev_g = lu[c_idxs[i]]
            for r in range(i + 1, hi + 1):
                cr = c_idxs[r]
                clauses.append([-lv[cr], prev_g])
                if r < hi:
                    cur_g = new_var()
                    clauses.append([-cur_g, prev_g, lu[cr]])
                    prev_g = cur_g


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = int(instance["n"])
    if n == 0:
        return 1, [[1]], {"n": 0, "lists": [], "vars": []}

    raw_lists = instance["lists"]
    lists = [sorted(set(int(c) for c in raw_lists[v])) for v in range(n)]
    for v in range(n):
        if not lists[v]:
            return 1, [[1], [-1]], {"n": n, "lists": lists, "vars": []}

    edge_set: set[tuple[int, int]] = set()
    for e in instance["edges"]:
        u, v = int(e[0]), int(e[1])
        if u == v:
            return 1, [[1], [-1]], {"n": n, "lists": lists, "vars": []}
        edge_set.add((u, v) if u < v else (v, u))
    edges = sorted(edge_set)

    all_colors = sorted({c for lv in lists for c in lv})
    c_to_i = {c: i for i, c in enumerate(all_colors)}
    num_colors = len(all_colors)
    c_lists = [[c_to_i[c] for c in lists[v]] for v in range(n)]

    adj = [[] for _ in range(n)]
    adj_mask = [0] * n
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
        adj_mask[u] |= 1 << v
        adj_mask[v] |= 1 << u

    list_mask = [0] * n
    color_mask = [0] * num_colors
    for v in range(n):
        m = 0
        bit_v = 1 << v
        for ci in c_lists[v]:
            m |= 1 << ci
            color_mask[ci] |= bit_v
        list_mask[v] = m

    nvars = 0

    def new_var() -> int:
        nonlocal nvars
        nvars += 1
        return nvars

    clauses: list[list[int]] = []
    unit_seen: set[int] = set()
    cover_seen: set[tuple[int, ...]] = set()

    def add_unit(lit: int) -> None:
        if lit not in unit_seen:
            unit_seen.add(lit)
            clauses.append([lit])

    def add_cover(lits: list[int]) -> None:
        if len(lits) == 1:
            add_unit(lits[0])
            return
        key = tuple(sorted(lits))
        if key not in cover_seen:
            cover_seen.add(key)
            clauses.append(lits)

    lit_map: list[dict[int, int]] = [{} for _ in range(n)]
    meta_vars: list[list[int]] = []
    for v in range(n):
        cl = c_lists[v]
        k = len(cl)
        if k == 1:
            x = new_var()
            lit_map[v][cl[0]] = x
            add_unit(x)
            meta_vars.append([x])
        elif k == 2:
            z = new_var()
            lit_map[v][cl[0]] = z
            lit_map[v][cl[1]] = -z
            meta_vars.append([z])
        else:
            vs = [new_var() for _ in range(k)]
            lm = lit_map[v]
            for ci, x in zip(cl, vs):
                lm[ci] = x
            clauses.append(vs)
            _add_amo(vs, clauses, new_var)
            meta_vars.append(vs)

    for u, v in edges:
        common = list_mask[u] & list_mask[v]
        if common:
            lu, lv = lit_map[u], lit_map[v]
            for ci in _iter_bits(common):
                clauses.append([-lu[ci], -lv[ci]])

    # Layer 1: Free-color vertex decoupling (100% sound, preserves full base CNF).
    free_set: set[int] = set()
    for v in range(n):
        am = adj_mask[v]
        for ci in c_lists[v]:
            if (color_mask[ci] & am) == 0:
                free_set.add(v)
                add_unit(lit_map[v][ci])
                break

    active = [v for v in range(n) if v not in free_set]
    active_mask = 0
    for v in active:
        active_mask |= 1 << v

    # Layer 2: Mutually-compatible symmetry breaking on G[active].
    sup_groups: dict[int, list[int]] = defaultdict(list)
    for ci in range(num_colors):
        cm = color_mask[ci] & active_mask
        if cm:
            sup_groups[cm].append(ci)

    sym_color_mask = 0
    for grp in sup_groups.values():
        if len(grp) >= 2:
            for ci in grp:
                sym_color_mask |= 1 << ci

    # 2A: True-twin clique ordering (only where colors have no color-equiv symmetry).
    twin_groups: dict[tuple[int, int], list[int]] = defaultdict(list)
    for v in active:
        if (list_mask[v] & sym_color_mask) == 0:
            key = ((adj_mask[v] | (1 << v)) & active_mask, list_mask[v])
            twin_groups[key].append(v)

    twin_verts: set[int] = set()
    for twins in twin_groups.values():
        if len(twins) >= 2:
            c_idxs = c_lists[twins[0]]
            if len(twins) <= len(c_idxs):
                twin_verts.update(twins)
                _emit_twin_order(twins, c_idxs, lit_map, clauses, add_unit, new_var)

    # 2B: Dominated-vertex symmetry breaking on G[active].
    deg_act = [0] * n
    act_adj_mask = [0] * n
    for v in active:
        am = adj_mask[v] & active_mask
        act_adj_mask[v] = am
        deg_act[v] = am.bit_count()

    ord_key = [(deg_act[v], -len(c_lists[v]), -v) for v in range(n)]
    for v in active:
        if v in twin_verts or deg_act[v] == 0:
            continue
        am_v = act_adj_mask[v]
        best_w = -1
        best_d = n + 1
        for w in _iter_bits(am_v):
            dw = deg_act[w]
            if dw < best_d:
                best_d = dw
                best_w = w
        if best_w < 0 or best_d > 256:
            continue
        cand = act_adj_mask[best_w] & ~(am_v | (1 << v))
        kv = ord_key[v]
        lm_v = list_mask[v]
        for u in _iter_bits(cand):
            if ord_key[u] > kv and (am_v & ~act_adj_mask[u]) == 0 and (list_mask[u] & ~lm_v) == 0:
                lu, lv = lit_map[u], lit_map[v]
                lm_u = list_mask[u]
                for ci in c_lists[u]:
                    clauses.append([-lu[ci], lv[ci]])
                for ci in _iter_bits(lm_v & ~lm_u):
                    add_unit(-lv[ci])
                break

    # 2C: Color-equivalence first-occurrence symmetry breaking on G[active].
    for sup_mask, s_cols in sorted(sup_groups.items(), key=lambda kv: (-len(kv[1]), kv[1][0])):
        m = len(s_cols)
        if m < 2:
            continue
        s_mask = 0
        for ci in s_cols:
            s_mask |= 1 << ci
        sup_vs = list(_iter_bits(sup_mask))
        sup_deg = {v: (adj_mask[v] & sup_mask).bit_count() for v in sup_vs}

        # Greedy clique inside sup_mask prioritizing vertices with L(v) <= S.
        seed = min(sup_vs, key=lambda v: ((list_mask[v] & ~s_mask) != 0, -sup_deg[v], len(c_lists[v]), v))
        clique_q = [seed]
        cand = adj_mask[seed] & sup_mask
        while cand:
            w = min(
                _iter_bits(cand),
                key=lambda x: ((list_mask[x] & ~s_mask) != 0, -(cand & adj_mask[x]).bit_count(), len(c_lists[x]), x),
            )
            clique_q.append(w)
            cand &= adj_mask[w]
        clique_q.sort(key=lambda v: ((list_mask[v] & ~s_mask) != 0, len(c_lists[v]), -sup_deg[v], v))

        r_sym = min(len(sup_vs), max(len(clique_q) + 16, 2 * m, 32), 64)
        ordered_vs = list(clique_q[:r_sym])
        chosen_mask = 0
        for v in ordered_vs:
            chosen_mask |= 1 << v
        rem_mask = sup_mask & ~chosen_mask
        while len(ordered_vs) < r_sym and rem_mask:
            best_v = min(
                _iter_bits(rem_mask),
                key=lambda v: (
                    -(adj_mask[v] & chosen_mask).bit_count(),
                    (list_mask[v] & ~s_mask) != 0,
                    len(c_lists[v]),
                    -sup_deg[v],
                    v,
                ),
            )
            ordered_vs.append(best_v)
            bit_b = 1 << best_v
            chosen_mask |= bit_b
            rem_mask ^= bit_b

        r_len = len(ordered_vs)
        for i in range(min(r_len, m - 1)):
            li = lit_map[ordered_vs[i]]
            for j in range(i + 1, m):
                add_unit(-li[s_cols[j]])
        for j in range(m - 1):
            if j + 1 >= r_len:
                break
            cj, cj1 = s_cols[j], s_cols[j + 1]
            prev_p = lit_map[ordered_vs[j]][cj]
            for i in range(j + 1, r_len):
                li = lit_map[ordered_vs[i]]
                clauses.append([-li[cj1], prev_p])
                if i + 1 < r_len:
                    cur_p = new_var()
                    clauses.append([-cur_p, prev_p, li[cj]])
                    prev_p = cur_p

    # Layer 3: Tight-clique & slack-1 clique implied constraints.
    tight_seen: set[frozenset[int]] = set()

    def emit_tight_clique(clq: list[int], u_mask: int) -> None:
        key = frozenset(clq)
        if key in tight_seen:
            return
        tight_seen.add(key)
        if u_mask.bit_count() < len(clq):
            once = 0
            twice = 0
            for v in clq:
                lm = list_mask[v]
                twice |= once & lm
                once |= lm
            for v in clq:
                if (list_mask[v] & ~twice) == 0:
                    clq = [x for x in clq if x != v]
                    break
        clq_mask = 0
        for v in clq:
            clq_mask |= 1 << v
        for ci in _iter_bits(u_mask):
            cc = [v for v in clq if (list_mask[v] >> ci) & 1]
            if not cc:
                continue
            add_cover([lit_map[v][ci] for v in cc])
            common = color_mask[ci] & ~clq_mask
            for v in cc:
                common &= adj_mask[v]
                if not common:
                    break
            for w in _iter_bits(common):
                add_unit(-lit_map[w][ci])

    # 3A: All tight edges (K2 with |L(u) U L(v)| <= 2).
    for u, v in edges:
        um = list_mask[u] | list_mask[v]
        if um.bit_count() <= 2:
            emit_tight_clique([u, v], um)

    # 3B: Edge-cover greedy min-slack clique discovery.
    edge_order = sorted(
        edges,
        key=lambda e: (
            (list_mask[e[0]] | list_mask[e[1]]).bit_count(),
            -(adj_mask[e[0]] & adj_mask[e[1]]).bit_count(),
            e[0],
            e[1],
        ),
    )
    covered_adj = [0] * n
    slack1_cliques: dict[frozenset[int], tuple[list[int], int]] = {}
    cliques_found = 0
    ops = 0

    for u, v in edge_order:
        if cliques_found >= 400 or ops >= 150000:
            break
        if (covered_adj[u] >> v) & 1:
            continue
        clq = [u, v]
        u_mask = list_mask[u] | list_mask[v]
        cand = adj_mask[u] & adj_mask[v]
        while cand and ops < 150000:
            best_w = -1
            best_score = None
            for w in _iter_bits(cand):
                ops += 1
                sc = ((u_mask | list_mask[w]).bit_count(), -(cand & adj_mask[w]).bit_count(), len(c_lists[w]), w)
                if best_score is None or sc < best_score:
                    best_score = sc
                    best_w = w
                if ops >= 150000:
                    break
            if best_w < 0:
                break
            clq.append(best_w)
            u_mask |= list_mask[best_w]
            cand &= adj_mask[best_w]
            if u_mask.bit_count() <= len(clq):
                emit_tight_clique(list(clq), u_mask)
        cliques_found += 1
        clq_mask = 0
        for x in clq:
            clq_mask |= 1 << x
        for x in clq:
            covered_adj[x] |= clq_mask
        if len(clq) >= 3:
            slack = u_mask.bit_count() - len(clq)
            if slack == 1:
                slack1_cliques[frozenset(clq)] = (clq, u_mask)
            elif slack > 0:
                v0 = min(clq, key=lambda x: (len(c_lists[x]), x))
                sub = [v0]
                su = list_mask[v0]
                rem = [x for x in clq if x != v0]
                while rem:
                    nxt = min(rem, key=lambda x: ((su | list_mask[x]).bit_count(), len(c_lists[x]), x))
                    sub.append(nxt)
                    su |= list_mask[nxt]
                    rem.remove(nxt)
                    if su.bit_count() <= len(sub):
                        emit_tight_clique(list(sub), su)

    # 3C: Slack-1 clique AMO constraints (capped to prevent bloat).
    s1_sorted = sorted(slack1_cliques.values(), key=lambda cu: (-len(cu[0]), tuple(sorted(cu[0]))))
    for clq, u_mask in s1_sorted[:48]:
        ys: list[int] = []
        for ci in _iter_bits(u_mask):
            cc = [v for v in clq if (list_mask[v] >> ci) & 1]
            if len(cc) == 1:
                ys.append(lit_map[cc[0]][ci])
            else:
                y = new_var()
                clauses.append([-y] + [lit_map[v][ci] for v in cc])
                ys.append(y)
        _add_amo([-y for y in ys], clauses, new_var)

    return nvars, clauses, {"n": n, "lists": lists, "vars": meta_vars}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    n = meta["n"]
    lists = meta["lists"]
    meta_vars = meta["vars"]
    pos = {lit for lit in model_lits if lit > 0}
    coloring = [0] * n
    for v in range(n):
        lv = lists[v]
        k = len(lv)
        if k == 1:
            coloring[v] = lv[0]
        elif k == 2:
            coloring[v] = lv[0] if meta_vars[v][0] in pos else lv[1]
        else:
            chosen = lv[0]
            for c, var in zip(lv, meta_vars[v]):
                if var in pos:
                    chosen = c
                    break
            coloring[v] = chosen
    return {"coloring": coloring}
