from math import gcd


def _normalize_rules(N: int, k: int, rules: list[dict]) -> list[tuple[tuple[tuple[int, int, int, bool], ...], int]]:
    eqs: list[set[tuple[int, int, int, bool]]] = [set() for _ in range(k)]
    min_ap: list[int] = [0] * k
    for rule in rules:
        c = rule.get("color")
        if c is None or not (0 <= c < k):
            continue
        dist = bool(rule.get("distinct", False))
        eq = rule.get("eq")
        if eq and len(eq) == 3:
            a, b, cc = int(eq[0]), int(eq[1]), int(eq[2])
            if a > 0 and b > 0 and cc > 0:
                g = gcd(gcd(a, b), cc)
                a, b, cc = a // g, b // g, cc // g
                if a > b:
                    a, b = b, a
                if dist and a == 1 and b == 1 and cc == 2:
                    if N >= 3 and (min_ap[c] == 0 or 3 < min_ap[c]):
                        min_ap[c] = 3
                else:
                    eqs[c].add((a, b, cc, dist))
        ap_len = rule.get("ap_len")
        if ap_len is not None:
            L = int(ap_len)
            if 3 <= L <= N and (min_ap[c] == 0 or L < min_ap[c]):
                min_ap[c] = L
    return [(tuple(sorted(eqs[c])), min_ap[c]) for c in range(k)]


def _build_sig_constraints(
    N: int,
    eq_tuple: tuple[tuple[int, int, int, bool], ...],
    min_ap: int,
) -> tuple[list[int], list[tuple[int, int]], list[tuple[int, int, int]], list[tuple[int, ...]], bool, bool]:
    for a, b, cc, dist in eq_tuple:
        if not dist and a + b == cc:
            return list(range(1, N + 1)), [], [], [], True, False

    units_set: set[int] = set()
    pairs_set: set[tuple[int, int]] = set()
    triples_set: set[tuple[int, int, int]] = set()
    nonrev = False

    for a, b, cc, dist in eq_tuple:
        g_b = gcd(b, cc)
        b_p = b // g_b
        cc_p = cc // g_b
        inv = pow(b_p, -1, cc_p) if cc_p > 1 else 0
        max_x = (cc * N - b) // a
        if max_x > N:
            max_x = N
        same_ab = a == b
        found = False
        for x in range(1, max_x + 1):
            ax = a * x
            if ax % g_b:
                continue
            y_max = (cc * N - ax) // b
            if y_max > N:
                y_max = N
            y_min = (x + 1 if dist else x) if same_ab else 1
            if y_min > y_max:
                continue
            y0 = (-(ax // g_b) * inv) % cc_p
            y_start = y_min + (y0 - y_min) % cc_p
            for y in range(y_start, y_max + 1, cc_p):
                z = (ax + b * y) // cc
                if dist:
                    if x == y or x == z or y == z:
                        continue
                    u, v, w = x, y, z
                    if u > v:
                        u, v = v, u
                    if v > w:
                        v, w = w, v
                        if u > v:
                            u, v = v, u
                    triples_set.add((u, v, w))
                    found = True
                else:
                    found = True
                    if x == y:
                        if x == z:
                            units_set.add(x)
                        else:
                            pairs_set.add((x, z) if x < z else (z, x))
                    elif x == z or y == z:
                        pairs_set.add((x, y) if x < y else (y, x))
                    else:
                        u, v, w = x, y, z
                        if u > v:
                            u, v = v, u
                        if v > w:
                            v, w = w, v
                            if u > v:
                                u, v = v, u
                        triples_set.add((u, v, w))
        if found and a + b != cc:
            nonrev = True

    if min_ap == 3:
        for d in range(1, (N - 1) // 2 + 1):
            d2 = 2 * d
            for s in range(1, N - d2 + 1):
                triples_set.add((s, s + d, s + d2))

    if units_set:
        pairs_set = {p for p in pairs_set if p[0] not in units_set and p[1] not in units_set}
        triples_set = {
            t for t in triples_set
            if t[0] not in units_set and t[1] not in units_set and t[2] not in units_set
        }
    if pairs_set:
        triples_set = {
            t for t in triples_set
            if (t[0], t[1]) not in pairs_set
            and (t[0], t[2]) not in pairs_set
            and (t[1], t[2]) not in pairs_set
        }

    aps: list[tuple[int, ...]] = []
    if min_ap >= 4:
        L = min_ap
        check_u = bool(units_set)
        check_p = bool(pairs_set)
        check_t = bool(triples_set) and L <= 6
        for d in range(1, (N - 1) // (L - 1) + 1):
            for s in range(1, N - (L - 1) * d + 1):
                ap = tuple(s + j * d for j in range(L))
                if check_u and any(x in units_set for x in ap):
                    continue
                if check_p:
                    sub = False
                    for i in range(L - 1):
                        ai = ap[i]
                        for j in range(i + 1, L):
                            if (ai, ap[j]) in pairs_set:
                                sub = True
                                break
                        if sub:
                            break
                    if sub:
                        continue
                if check_t:
                    sub = False
                    for i in range(L - 2):
                        ai = ap[i]
                        for j in range(i + 1, L - 1):
                            aj = ap[j]
                            for r in range(j + 1, L):
                                if (ai, aj, ap[r]) in triples_set:
                                    sub = True
                                    break
                            if sub:
                                break
                        if sub:
                            break
                    if sub:
                        continue
                aps.append(ap)

    return sorted(units_set), sorted(pairs_set), sorted(triples_set), aps, False, nonrev


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    N = int(instance.get("N", 0))
    k = int(instance.get("k", 0))
    rules = instance.get("rules", [])
    meta = {"N": N, "k": k}

    if k < 0 or (N > 0 and k <= 0):
        return 1, [[1], [-1]], meta
    if N <= 0:
        return 0, [], meta

    sigs = _normalize_rules(N, k, rules)
    cache: dict[tuple, tuple] = {}
    color_data = []
    rev_sym = True
    for sig in sigs:
        if sig not in cache:
            cache[sig] = _build_sig_constraints(N, sig[0], sig[1])
        data = cache[sig]
        color_data.append(data)
        if data[5]:
            rev_sym = False

    if k == 1:
        units, pairs, triples, aps, _, _ = color_data[0]
        clauses: list[list[int]] = [[x] for x in range(1, N + 1)]
        for x in units:
            clauses.append([-x])
        for u, v in pairs:
            clauses.append([-u, -v])
        for u, v, w in triples:
            clauses.append([-u, -v, -w])
        for ap in aps:
            clauses.append([-x for x in ap])
        return N, clauses, meta

    nvars = N if k == 2 else N * k
    clauses = []

    def lit(x: int, c: int) -> int:
        if k == 2:
            return x if c == 1 else -x
        return (x - 1) * k + c + 1

    # 1. Unit clauses from equations with a + b == cc (distinct=False)
    for c in range(k):
        for x in color_data[c][0]:
            clauses.append([-lit(x, c)])

    # 2. ALO + AMO for k >= 3
    if k >= 3:
        for x in range(1, N + 1):
            base = (x - 1) * k + 1
            clauses.append([base + c for c in range(k)])
            if k <= 7:
                for c1 in range(k - 1):
                    v1 = -(base + c1)
                    for c2 in range(c1 + 1, k):
                        clauses.append([v1, -(base + c2)])
            else:
                s_base = nvars + 1
                nvars += k - 1
                clauses.append([-base, s_base])
                clauses.append([-(base + k - 1), -(s_base + k - 2)])
                for i in range(1, k - 1):
                    vi = -(base + i)
                    si = s_base + i
                    sp = s_base + i - 1
                    clauses.append([vi, si])
                    clauses.append([-sp, si])
                    clauses.append([vi, -sp])

    # 3. Color symmetry groups (non-dead colors with identical constraint sets)
    grp_map: dict[object, list[int]] = {}
    for c in range(k):
        u_c, p_c, t_c, a_c, is_dead, _ = color_data[c]
        if is_dead:
            continue
        key: object = "EMPTY" if not (u_c or p_c or t_c or a_c) else sigs[c]
        grp_map.setdefault(key, []).append(c)
    groups = [g for g in grp_map.values() if len(g) >= 2]

    # 4. Palindromic center-out ordering (for reversal-invariant instances)
    pal_order: list[int] = []
    if rev_sym:
        if N % 2 == 1:
            m = (N + 1) // 2
            pal_order.append(m)
            for t in range(1, m):
                pal_order.append(m - t)
                pal_order.append(m + t)
        else:
            m = N // 2
            for t in range(m):
                pal_order.append(m - t)
                pal_order.append(m + 1 + t)

    # 5. First-occurrence color symmetry breaking
    for grp in groups:
        if rev_sym:
            order = pal_order
        else:
            u_c, p_c, t_c, a_c, _, _ = color_data[grp[0]]
            deg = [0] * (N + 1)
            for u, v in p_c:
                deg[u] += 4
                deg[v] += 4
            for u, v, w in t_c:
                deg[u] += 2
                deg[v] += 2
                deg[w] += 2
            for ap in a_c:
                for x in ap:
                    deg[x] += 1
            for x in u_c:
                deg[x] = -1
            order = sorted(range(1, N + 1), key=lambda x: (-deg[x], x))

        full = len(grp) == k
        if full:
            clauses.append([lit(order[0], grp[0])])
            if k >= 3:
                clauses.append([-lit(order[0], grp[1])])
            j_start = 2
        else:
            j_start = 1

        for j in range(j_start, len(grp)):
            cj = grp[j]
            cprev = grp[j - 1]
            for idx in range(min(j, N)):
                clauses.append([-lit(order[idx], cj)])
            if N > j:
                prev_seen = lit(order[j - 1], cprev)
                for idx in range(j, N):
                    clauses.append([-lit(order[idx], cj), prev_seen])
                    if idx + 1 < N:
                        nvars += 1
                        cur_seen = nvars
                        clauses.append([-cur_seen, lit(order[idx], cprev), prev_seen])
                        prev_seen = cur_seen

    # 6. Reversal lex-leader symmetry breaking (provably compatible with Step 5)
    if rev_sym and N >= 2:
        if k == 2:
            def add_lex_bool(a_lits: list[int], b_lits: list[int], guard: int | None) -> None:
                nonlocal nvars
                h = len(a_lits)
                active = guard
                for t in range(h):
                    a_l, b_l = a_lits[t], b_lits[t]
                    if active is None:
                        clauses.append([-a_l, b_l])
                        if t + 1 < h:
                            nvars += 1
                            nxt = nvars
                            clauses.append([-a_l, nxt])
                            clauses.append([b_l, nxt])
                            active = nxt
                    else:
                        clauses.append([-active, -a_l, b_l])
                        if t + 1 < h:
                            nvars += 1
                            nxt = nvars
                            clauses.append([-active, -a_l, nxt])
                            clauses.append([-active, b_l, nxt])
                            active = nxt

            sym2 = len(groups) == 1 and len(groups[0]) == 2
            if N % 2 == 1:
                m = (N + 1) // 2
                add_lex_bool([m - t for t in range(1, m)], [m + t for t in range(1, m)], None)
            else:
                m = N // 2
                if sym2:
                    a_lits = [m - t for t in range(1, m)]
                    b_lits = [m + 1 + t for t in range(1, m)]
                    add_lex_bool(a_lits, b_lits, -(m + 1))
                    add_lex_bool(a_lits, [-v for v in b_lits], m + 1)
                else:
                    add_lex_bool([m - t for t in range(m)], [m + 1 + t for t in range(m)], None)
        else:
            if N % 2 == 1:
                m = (N + 1) // 2
                rev_pairs = [(m - t, m + t) for t in range(1, m)]
            else:
                m = N // 2
                rev_pairs = [(m - t, m + 1 + t) for t in range(m)]
            limit = len(rev_pairs) if k <= 6 else min(len(rev_pairs), max(4, 200 // k))
            active_oh: int | None = None
            for t in range(limit):
                p, q = rev_pairs[t]
                for c1 in range(1, k):
                    lp = lit(p, c1)
                    for c2 in range(c1):
                        lq = lit(q, c2)
                        if active_oh is None:
                            clauses.append([-lp, -lq])
                        else:
                            clauses.append([-active_oh, -lp, -lq])
                if t + 1 < limit:
                    nvars += 1
                    nxt = nvars
                    for c in range(k):
                        if active_oh is None:
                            clauses.append([-lit(p, c), -lit(q, c), nxt])
                        else:
                            clauses.append([-active_oh, -lit(p, c), -lit(q, c), nxt])
                    active_oh = nxt

    # 7. Problem constraint clauses (ordered shortest-first for propagation)
    for c in range(k):
        for u, v in color_data[c][1]:
            clauses.append([-lit(u, c), -lit(v, c)])
    for c in range(k):
        for u, v, w in color_data[c][2]:
            clauses.append([-lit(u, c), -lit(v, c), -lit(w, c)])
    for c in range(k):
        for ap in color_data[c][3]:
            clauses.append([-lit(x, c) for x in ap])

    return nvars, clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    N = int(meta.get("N", instance.get("N", 0)))
    k = int(meta.get("k", instance.get("k", 0)))
    if N <= 0:
        return {"coloring": []}
    if k == 1:
        return {"coloring": [0] * N}
    pos = {l for l in model_lits if l > 0}
    if k == 2:
        return {"coloring": [1 if x in pos else 0 for x in range(1, N + 1)]}
    coloring: list[int] = []
    for x in range(1, N + 1):
        base = (x - 1) * k + 1
        col = 0
        for c in range(k):
            if base + c in pos:
                col = c
                break
        coloring.append(col)
    return {"coloring": coloring}
