from math import gcd


def _normalize_rules(
    N: int, k: int, rules: list[dict]
) -> list[tuple[tuple[tuple[int, int, int, bool], ...], int]]:
    eqs: list[set[tuple[int, int, int, bool]]] = [set() for _ in range(k)]
    min_ap: list[int] = [0] * k
    for rule in rules:
        c = rule.get("color")
        if c is None or isinstance(c, bool):
            continue
        c = int(c)
        if not (0 <= c < k):
            continue
        dist = bool(rule.get("distinct", False))
        eq = rule.get("eq")
        if eq and len(eq) == 3:
            a, b, cc = int(eq[0]), int(eq[1]), int(eq[2])
            if a > 0 and b > 0 and cc > 0:
                g = gcd(gcd(a, b), cc)
                a //= g
                b //= g
                cc //= g
                if a > b:
                    a, b = b, a
                if dist and a == 1 and b == 1 and cc == 2:
                    if N >= 3 and (min_ap[c] == 0 or 3 < min_ap[c]):
                        min_ap[c] = 3
                else:
                    eqs[c].add((a, b, cc, dist))
        ap_len = rule.get("ap_len")
        if ap_len is not None and not isinstance(ap_len, bool):
            L = int(ap_len)
            if 3 <= L <= N and (min_ap[c] == 0 or L < min_ap[c]):
                min_ap[c] = L

    out: list[tuple[tuple[tuple[int, int, int, bool], ...], int]] = []
    for c in range(k):
        ec = eqs[c]
        if ec:
            ec = {e for e in ec if not (e[3] and (e[0], e[1], e[2], False) in ec)}
        out.append((tuple(sorted(ec)), min_ap[c]))
    return out


def _build_sig_constraints(
    N: int,
    eq_tuple: tuple[tuple[int, int, int, bool], ...],
    min_ap: int,
) -> tuple[bool, tuple[tuple[int, int], ...], tuple[tuple[int, int, int], ...], tuple[tuple[int, ...], ...], bool]:
    for a, b, cc, dist in eq_tuple:
        if not dist and a + b == cc:
            return True, (), (), (), False

    pairs_set: set[tuple[int, int]] = set()
    triples_set: set[tuple[int, int, int]] = set()
    nonrev = False

    for a, b, cc, dist in eq_tuple:
        d = gcd(b, cc)
        b1 = b // d
        m = cc // d
        inv_b = pow(b1, -1, m) if m > 1 else 0
        same_ab = a == b
        x_max = (cc * N - (a if dist else 0)) // (2 * a) if same_ab else (cc * N - b) // a
        if x_max > N:
            x_max = N
        found = False

        for x in range(d, x_max + 1, d):
            ax = a * x
            y_min = (x + 1 if dist else x) if same_ab else 1
            y_max = (cc * N - ax) // b
            if y_max > N:
                y_max = N
            if y_max < y_min:
                break
            if m == 1:
                y0 = y_min
            else:
                r = (-a * (x // d) * inv_b) % m
                y0 = y_min + (r - y_min) % m
                if y0 > y_max:
                    continue
            z = (ax + b * y0) // cc
            for y in range(y0, y_max + 1, m):
                if dist:
                    if x != y and x != z and y != z:
                        if x < y:
                            t = (x, y, z) if y < z else ((x, z, y) if x < z else (z, x, y))
                        else:
                            t = (y, x, z) if x < z else ((y, z, x) if y < z else (z, y, x))
                        triples_set.add(t)
                        found = True
                else:
                    found = True
                    if x == y:
                        pairs_set.add((x, z) if x < z else (z, x))
                    elif x == z or y == z:
                        pairs_set.add((x, y) if x < y else (y, x))
                    else:
                        if x < y:
                            t = (x, y, z) if y < z else ((x, z, y) if x < z else (z, x, y))
                        else:
                            t = (y, x, z) if x < z else ((y, z, x) if y < z else (z, y, x))
                        triples_set.add(t)
                z += b1
        if found and a + b != cc:
            nonrev = True

    if min_ap == 3:
        for d in range(1, (N - 1) // 2 + 1):
            d2 = 2 * d
            for s in range(1, N - d2 + 1):
                triples_set.add((s, s + d, s + d2))

    if pairs_set:
        triples_set = {
            t
            for t in triples_set
            if (t[0], t[1]) not in pairs_set
            and (t[0], t[2]) not in pairs_set
            and (t[1], t[2]) not in pairs_set
        }

    aps: list[tuple[int, ...]] = []
    if min_ap >= 4:
        L = min_ap
        check_p = bool(pairs_set)
        check_t = bool(triples_set) and L <= 6
        span = L - 1
        for d in range(1, (N - 1) // span + 1):
            for s in range(1, N - span * d + 1):
                ap = tuple(s + j * d for j in range(L))
                if check_p and any(
                    (ap[i], ap[j]) in pairs_set for i in range(L - 1) for j in range(i + 1, L)
                ):
                    continue
                if check_t and any(
                    (ap[i], ap[j], ap[r]) in triples_set
                    for i in range(L - 2)
                    for j in range(i + 1, L - 1)
                    for r in range(j + 1, L)
                ):
                    continue
                aps.append(ap)

    return False, tuple(sorted(pairs_set)), tuple(sorted(triples_set)), tuple(aps), nonrev


def _add_bool_lex(
    a_lits: list[int],
    b_lits: list[int],
    guard: int | None,
    clauses: list[list[int]],
    nvars: int,
) -> int:
    h = len(a_lits)
    active = guard
    for t in range(h):
        al, bl = a_lits[t], b_lits[t]
        if active is None:
            clauses.append([-al, bl])
            if t + 1 < h:
                nvars += 1
                clauses.append([-al, nvars])
                clauses.append([bl, nvars])
                active = nvars
        else:
            clauses.append([-active, -al, bl])
            if t + 1 < h:
                nvars += 1
                clauses.append([-active, -al, nvars])
                clauses.append([-active, bl, nvars])
                active = nvars
    return nvars


def _add_onehot_lex(
    rev_pairs: list[tuple[int, int]],
    k: int,
    lit,
    clauses: list[list[int]],
    nvars: int,
) -> int:
    limit = min(len(rev_pairs), 64)
    active: int | None = None
    for t in range(limit):
        p, q = rev_pairs[t]
        if k <= 6:
            for c1 in range(1, k):
                lp = -lit(p, c1)
                for c2 in range(c1):
                    lq = -lit(q, c2)
                    clauses.append([lp, lq] if active is None else [-active, lp, lq])
        else:
            ge = [0] * k
            ge[k - 1] = lit(q, k - 1)
            for c in range(k - 2, 0, -1):
                nvars += 1
                clauses.append([-nvars, lit(q, c), ge[c + 1]])
                ge[c] = nvars
            for c in range(1, k):
                lp = -lit(p, c)
                clauses.append([lp, ge[c]] if active is None else [-active, lp, ge[c]])
        if t + 1 < limit:
            nvars += 1
            nxt = nvars
            for c in range(k):
                lp, lq = -lit(p, c), -lit(q, c)
                clauses.append([lp, lq, nxt] if active is None else [-active, lp, lq, nxt])
            active = nxt
    return nvars


def _build_nonrev_order(
    N: int,
    pairs: tuple[tuple[int, int], ...],
    triples: tuple[tuple[int, int, int], ...],
    aps: tuple[tuple[int, ...], ...],
    max_prefix: int,
) -> list[int]:
    deg = [0] * (N + 1)
    for u, v in pairs:
        deg[u] += 4
        deg[v] += 4
    for u, v, w in triples:
        deg[u] += 2
        deg[v] += 2
        deg[w] += 2
    for ap in aps:
        for x in ap:
            deg[x] += 1

    base_order = sorted(range(1, N + 1), key=lambda x: (-deg[x], x))
    if not pairs or max_prefix <= 1:
        return base_order

    adj: list[list[int]] = [[] for _ in range(N + 1)]
    for u, v in pairs:
        adj[u].append(v)
        adj[v].append(u)

    prefix = [base_order[0]]
    used = [False] * (N + 1)
    used[prefix[0]] = True
    adj_cnt = [0] * (N + 1)
    for nb in adj[prefix[0]]:
        adj_cnt[nb] += 1

    for _ in range(min(max_prefix, N) - 1):
        best = 0
        best_key = (0, -1, 0)
        for x in range(1, N + 1):
            ac = adj_cnt[x]
            if not used[x] and ac > 0:
                key = (ac, deg[x], -x)
                if key > best_key:
                    best_key = key
                    best = x
        if best == 0:
            break
        prefix.append(best)
        used[best] = True
        for nb in adj[best]:
            adj_cnt[nb] += 1

    prefix.extend(x for x in base_order if not used[x])
    return prefix


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    N = int(instance.get("N", 0))
    k = int(instance.get("k", 0))
    rules = instance.get("rules", [])
    meta = {"N": N, "k": k}

    if k <= 0:
        return 1, [[1], [-1]], meta
    if N <= 0:
        return 1, [[1]], meta

    sigs = _normalize_rules(N, k, rules)
    cache: dict[tuple, tuple] = {}
    color_data = []
    rev_sym = True
    for sig in sigs:
        if sig not in cache:
            cache[sig] = _build_sig_constraints(N, sig[0], sig[1])
        data = cache[sig]
        color_data.append(data)
        if data[4]:
            rev_sym = False

    if k == 1:
        is_dead, pairs, triples, aps, _ = color_data[0]
        clauses: list[list[int]] = [[x] for x in range(1, N + 1)]
        if is_dead:
            clauses.extend([-x] for x in range(1, N + 1))
        else:
            clauses.extend([-u, -v] for u, v in pairs)
            clauses.extend([-u, -v, -w] for u, v, w in triples)
            clauses.extend([-x for x in ap] for ap in aps)
        return N, clauses, meta

    nvars = N if k == 2 else N * k
    clauses = []

    def lit(x: int, c: int) -> int:
        return (x if c == 1 else -x) if k == 2 else (x - 1) * k + c + 1

    # 1. Unit clauses for dead colors
    num_alive = 0
    for c in range(k):
        if color_data[c][0]:
            for x in range(1, N + 1):
                clauses.append([-lit(x, c)])
        else:
            num_alive += 1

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
                    sp = si - 1
                    clauses.append([vi, si])
                    clauses.append([-sp, si])
                    clauses.append([vi, -sp])

    # 3. Color symmetry groups on non-dead colors
    grp_map: dict[tuple, list[int]] = {}
    for c in range(k):
        is_dead, pairs_c, triples_c, aps_c, _ = color_data[c]
        if is_dead:
            continue
        key = (pairs_c, triples_c, sigs[c][1] if aps_c else 0)
        grp_map.setdefault(key, []).append(c)
    groups = [g for g in grp_map.values() if len(g) >= 2]

    # 4. Palindromic center-out ordering (for reversal-invariant instances)
    pal_order: list[int] = []
    rev_pairs: list[tuple[int, int]] = []
    if rev_sym:
        if N % 2 == 1:
            m = (N + 1) // 2
            pal_order.append(m)
            for t in range(1, m):
                rev_pairs.append((m - t, m + t))
                pal_order.append(m - t)
                pal_order.append(m + t)
        else:
            m = N // 2
            for t in range(m):
                rev_pairs.append((m - t, m + 1 + t))
                pal_order.append(m - t)
                pal_order.append(m + 1 + t)

    # 5. First-occurrence color symmetry breaking
    for grp in groups:
        if rev_sym:
            order = pal_order
        else:
            _, p_c, t_c, a_c, _ = color_data[grp[0]]
            order = _build_nonrev_order(N, p_c, t_c, a_c, len(grp))

        full = len(grp) == num_alive
        if full:
            clauses.append([lit(order[0], grp[0])])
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
                        clauses.append([-nvars, lit(order[idx], cprev), prev_seen])
                        prev_seen = nvars

    # 6. Reversal lex-leader symmetry breaking (compatible with Step 5)
    if rev_sym and N >= 2 and num_alive >= 2:
        if k == 2:
            sym2 = len(groups) == 1 and len(groups[0]) == 2
            if N % 2 == 1:
                m = (N + 1) // 2
                cap = min(m, 257)
                nvars = _add_bool_lex(
                    [m - t for t in range(1, cap)],
                    [m + t for t in range(1, cap)],
                    None,
                    clauses,
                    nvars,
                )
            else:
                m = N // 2
                if sym2:
                    cap = min(m, 257)
                    a_lits = [m - t for t in range(1, cap)]
                    b_lits = [m + 1 + t for t in range(1, cap)]
                    nvars = _add_bool_lex(a_lits, b_lits, -(m + 1), clauses, nvars)
                    nvars = _add_bool_lex(a_lits, [-v for v in b_lits], m + 1, clauses, nvars)
                else:
                    cap = min(m, 256)
                    nvars = _add_bool_lex(
                        [m - t for t in range(cap)],
                        [m + 1 + t for t in range(cap)],
                        None,
                        clauses,
                        nvars,
                    )
        else:
            nvars = _add_onehot_lex(rev_pairs, k, lit, clauses, nvars)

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
    pos = {v for v in model_lits if v > 0}
    if k == 2:
        return {"coloring": [1 if x in pos else 0 for x in range(1, N + 1)]}
    coloring = [0] * N
    for x in range(1, N + 1):
        base = (x - 1) * k + 1
        for c in range(k):
            if base + c in pos:
                coloring[x - 1] = c
                break
    return {"coloring": coloring}
