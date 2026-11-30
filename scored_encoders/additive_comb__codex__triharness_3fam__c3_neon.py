from math import gcd


def _parse_rules(k, rules):
    eqs = [set() for _ in range(k)]
    ap_len = [0] * k
    dead = [False] * k
    for rule in rules:
        c = rule.get("color")
        if not isinstance(c, int) or c < 0 or c >= k:
            continue
        distinct = bool(rule.get("distinct", False))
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
                if not distinct and a + b == cc:
                    dead[c] = True
                elif distinct and a == 1 and b == 1 and cc == 2:
                    ap_len[c] = 3 if ap_len[c] == 0 else min(ap_len[c], 3)
                else:
                    eqs[c].add((a, b, cc, distinct))
        L = rule.get("ap_len")
        if L is not None:
            L = int(L)
            if L >= 3:
                ap_len[c] = L if ap_len[c] == 0 else min(ap_len[c], L)

    for c in range(k):
        if dead[c]:
            eqs[c].clear()
            ap_len[c] = 0

    is_refl_sym = True
    for c in range(k):
        if dead[c]:
            continue
        for a, b, cc, _ in eqs[c]:
            if a + b != cc:
                is_refl_sym = False
                break
        if not is_refl_sym:
            break

    sigs = [(dead[c], frozenset(eqs[c]), ap_len[c]) for c in range(k)]
    return eqs, ap_len, dead, sigs, is_refl_sym


def _gen_color_tuples(N, eq_set, L):
    binaries = set()
    triples = set()
    aps = []

    for a, b, cc, distinct in sorted(eq_set):
        d = gcd(b, cc)
        bp = b // d
        cp = cc // d
        inv_b = 0 if cp == 1 else pow(bp, -1, cp)
        x_max = min(N, (cc * N - b) // a)
        same_ab = (a == b)
        for x in range(1, x_max + 1):
            ax = a * x
            if d > 1 and ax % d != 0:
                continue
            y_lo = 1 if ax >= cc else (cc - ax + b - 1) // b
            if same_ab:
                min_y = x + 1 if distinct else x
                if y_lo < min_y:
                    y_lo = min_y
            y_hi = min(N, (cc * N - ax) // b)
            if y_lo > y_hi:
                continue
            if cp == 1:
                y0 = y_lo
            else:
                y_rem = ((-(ax // d)) * inv_b) % cp
                y0 = y_lo + ((y_rem - y_lo) % cp)
            for y in range(y0, y_hi + 1, cp):
                z = (ax + b * y) // cc
                if distinct:
                    if x == y or x == z or y == z:
                        continue
                    u, v, w = x, y, z
                    if u > v:
                        u, v = v, u
                    if v > w:
                        v, w = w, v
                    if u > v:
                        u, v = v, u
                    triples.add((u, v, w))
                else:
                    if x == y:
                        if x != z:
                            binaries.add((x, z) if x < z else (z, x))
                    elif x == z:
                        binaries.add((x, y) if x < y else (y, x))
                    elif y == z:
                        binaries.add((x, y) if x < y else (y, x))
                    else:
                        u, v, w = x, y, z
                        if u > v:
                            u, v = v, u
                        if v > w:
                            v, w = w, v
                        if u > v:
                            u, v = v, u
                        triples.add((u, v, w))

    if binaries and triples:
        triples = {
            t for t in triples
            if (t[0], t[1]) not in binaries
            and (t[0], t[2]) not in binaries
            and (t[1], t[2]) not in binaries
        }

    if L == 3:
        max_d = (N - 1) // 2
        for d in range(1, max_d + 1):
            for s in range(1, N - 2 * d + 1):
                t = (s, s + d, s + 2 * d)
                if binaries and (
                    (t[0], t[1]) in binaries
                    or (t[0], t[2]) in binaries
                    or (t[1], t[2]) in binaries
                ):
                    continue
                triples.add(t)
    elif L >= 4:
        max_d = (N - 1) // (L - 1)
        for d in range(1, max_d + 1):
            for s in range(1, N - (L - 1) * d + 1):
                tup = tuple(s + j * d for j in range(L))
                if binaries:
                    subsumed = False
                    for i in range(L):
                        ti = tup[i]
                        for j in range(i + 1, L):
                            if (ti, tup[j]) in binaries:
                                subsumed = True
                                break
                        if subsumed:
                            break
                    if subsumed:
                        continue
                aps.append(tup)

    return sorted(binaries), sorted(triples), aps


def _add_amo(clauses, nvars, lits):
    m = len(lits)
    if m <= 5:
        for i in range(m):
            li = -lits[i]
            for j in range(i + 1, m):
                clauses.append([li, -lits[j]])
        return nvars
    s_prev = nvars + 1
    nvars += 1
    clauses.append([-lits[0], s_prev])
    for i in range(1, m - 1):
        nvars += 1
        s_curr = nvars
        clauses.append([-lits[i], s_curr])
        clauses.append([-s_prev, s_curr])
        clauses.append([-lits[i], -s_prev])
        s_prev = s_curr
    clauses.append([-lits[m - 1], -s_prev])
    return nvars


def _add_k2_lex(clauses, nvars, pairs, prev_eq, neg_b):
    m = len(pairs)
    for idx in range(m):
        a, b = pairs[idx]
        bl = -b if neg_b else b
        if prev_eq:
            clauses.append([-prev_eq, -a, bl])
        else:
            clauses.append([-a, bl])
        if idx < m - 1:
            nvars += 1
            eq = nvars
            if prev_eq:
                clauses.append([-prev_eq, -a, eq])
                clauses.append([-prev_eq, bl, eq])
                clauses.append([-eq, prev_eq])
            else:
                clauses.append([-a, eq])
                clauses.append([bl, eq])
            clauses.append([-eq, a, -bl])
            prev_eq = eq
    return nvars


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    N = int(instance["N"])
    k = int(instance["k"])
    rules = instance.get("rules", [])
    meta = {"N": N, "k": k}

    if k <= 0:
        return 1, [[1], [-1]], meta
    if N <= 0:
        return 1, [[1]], meta

    eqs, ap_len, dead, sigs, is_refl_sym = _parse_rules(k, rules)

    cache = {}
    color_data = [None] * k
    for c in range(k):
        if dead[c]:
            continue
        key = (sigs[c][1], sigs[c][2])
        if key not in cache:
            cache[key] = _gen_color_tuples(N, eqs[c], ap_len[c])
        color_data[c] = cache[key]

    clauses = []

    if k == 1:
        nvars = N
        for x in range(1, N + 1):
            clauses.append([x])
        if dead[0]:
            for x in range(1, N + 1):
                clauses.append([-x])
        else:
            binaries, triples, aps = color_data[0]
            for u, v in binaries:
                clauses.append([-u, -v])
            for u, v, w in triples:
                clauses.append([-u, -v, -w])
            for tup in aps:
                clauses.append([-x for x in tup])
        return nvars, clauses, meta

    if k == 2:
        nvars = N
        for c in (0, 1):
            sign = 1 if c == 0 else -1
            if dead[c]:
                for x in range(1, N + 1):
                    clauses.append([sign * x])
            else:
                binaries, triples, aps = color_data[c]
                for u, v in binaries:
                    clauses.append([sign * u, sign * v])
                for u, v, w in triples:
                    clauses.append([sign * u, sign * v, sign * w])
                for tup in aps:
                    clauses.append([sign * x for x in tup])

        if not dead[0] and not dead[1]:
            colors_sym = (sigs[0] == sigs[1])
            h = N // 2
            if is_refl_sym:
                if N % 2 == 1:
                    m = h + 1
                    if colors_sym:
                        clauses.append([-m])
                    pairs = [(m - t, m + t) for t in range(1, min(h, 128) + 1)]
                    if pairs:
                        nvars = _add_k2_lex(clauses, nvars, pairs, 0, False)
                else:
                    if colors_sym:
                        clauses.append([-h])
                        if h >= 2:
                            pairs = [(h + 1 - t, h + t) for t in range(2, min(h, 128) + 1)]
                            nvars = _add_k2_lex(clauses, nvars, pairs, -(h + 1), False)
                            nvars = _add_k2_lex(clauses, nvars, pairs, h + 1, True)
                    else:
                        pairs = [(h + 1 - t, h + t) for t in range(1, min(h, 128) + 1)]
                        if pairs:
                            nvars = _add_k2_lex(clauses, nvars, pairs, 0, False)
            elif colors_sym:
                weight = [0] * (N + 1)
                binaries, triples, aps = color_data[0]
                for u, v in binaries:
                    weight[u] += 10
                    weight[v] += 10
                for u, v, w in triples:
                    weight[u] += 3
                    weight[v] += 3
                    weight[w] += 3
                for tup in aps:
                    for x in tup:
                        weight[x] += 1
                best = max(range(1, N + 1), key=lambda x: (weight[x], -x))
                clauses.append([-best])

        return nvars, clauses, meta

    # k >= 3: one-hot encoding var(x, c) = (x - 1) * k + c + 1
    nvars = N * k

    def var(x, c):
        return (x - 1) * k + c + 1

    # Dead color units, ALO, and AMO
    for c in range(k):
        if dead[c]:
            for x in range(1, N + 1):
                clauses.append([-var(x, c)])

    for x in range(1, N + 1):
        base = (x - 1) * k + 1
        lits = [base + c for c in range(k)]
        clauses.append(lits)
        nvars = _add_amo(clauses, nvars, lits)

    # Symmetry breaking (Color-RGS + compatible Reflection lex-leader)
    alive_colors = [c for c in range(k) if not dead[c]]
    group_map = {}
    for c in alive_colors:
        group_map.setdefault(sigs[c], []).append(c)
    sym_groups = [g for g in group_map.values() if len(g) >= 2]

    h = N // 2
    if is_refl_sym:
        if N % 2 == 1:
            m = h + 1
            order = [m]
            pairs = [(m - t, m + t) for t in range(1, h + 1)]
        else:
            order = []
            pairs = [(h + 1 - t, h + t) for t in range(1, h + 1)]
        for a, b in pairs:
            order.append(a)
            order.append(b)
    else:
        pairs = []
        if sym_groups:
            weight = [0] * (N + 1)
            for c in alive_colors:
                binaries, triples, aps = color_data[c]
                for u, v in binaries:
                    weight[u] += 10
                    weight[v] += 10
                for u, v, w in triples:
                    weight[u] += 3
                    weight[v] += 3
                    weight[w] += 3
                for tup in aps:
                    for x in tup:
                        weight[x] += 1
            order = sorted(range(1, N + 1), key=lambda x: (-weight[x], x))
        else:
            order = []

    P = min(N, 256)
    if is_refl_sym and P < N:
        P = (N % 2) + 2 * ((P - (N % 2)) // 2)

    for grp in sym_groups:
        r = len(grp)
        is_all = (r == len(alive_colors))
        if is_all:
            clauses.append([var(order[0], grp[0])])
        for j in range(1, r):
            cj = grp[j]
            cprev = grp[j - 1]
            for p in range(min(j, P)):
                clauses.append([-var(order[p], cj)])
            if (j == 1 and is_all) or P <= j:
                continue
            u = var(order[j - 1], cprev)
            clauses.append([-var(order[j], cj), u])
            for p in range(j + 1, P):
                nvars += 1
                u_new = nvars
                vp = var(order[p - 1], cprev)
                clauses.append([-u_new, u, vp])
                clauses.append([-u, u_new])
                clauses.append([-vp, u_new])
                clauses.append([-var(order[p], cj), u_new])
                u = u_new

    if is_refl_sym and len(alive_colors) >= 2 and pairs:
        max_pairs = (P - (N % 2)) // 2
        h_sym = min(len(pairs), max_pairs, 64 if k <= 5 else 16)
        prev_eq = 0
        na = len(alive_colors)
        for idx in range(h_sym):
            a, b = pairs[idx]
            for i in range(1, na):
                va1 = var(a, alive_colors[i])
                for j in range(i):
                    vb2 = var(b, alive_colors[j])
                    if prev_eq:
                        clauses.append([-prev_eq, -va1, -vb2])
                    else:
                        clauses.append([-va1, -vb2])
            if idx < h_sym - 1:
                nvars += 1
                eq = nvars
                if prev_eq:
                    clauses.append([-eq, prev_eq])
                for i in range(na):
                    vai = var(a, alive_colors[i])
                    vbi = var(b, alive_colors[i])
                    if prev_eq:
                        clauses.append([-prev_eq, -vai, -vbi, eq])
                    else:
                        clauses.append([-vai, -vbi, eq])
                    for j in range(i + 1, na):
                        clauses.append([-eq, -vai, -var(b, alive_colors[j])])
                prev_eq = eq

    # Forbidden tuple clauses
    for c in alive_colors:
        binaries, triples, aps = color_data[c]
        for u, v in binaries:
            clauses.append([-var(u, c), -var(v, c)])
        for u, v, w in triples:
            clauses.append([-var(u, c), -var(v, c), -var(w, c)])
        for tup in aps:
            clauses.append([-var(x, c) for x in tup])

    return nvars, clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    N = int(meta.get("N", instance["N"]))
    k = int(meta.get("k", instance["k"]))
    if N <= 0:
        return {"coloring": []}
    if k == 1:
        return {"coloring": [0] * N}
    pos = {lit for lit in model_lits if lit > 0}
    if k == 2:
        return {"coloring": [1 if x in pos else 0 for x in range(1, N + 1)]}
    coloring = []
    for x in range(1, N + 1):
        base = (x - 1) * k + 1
        col = 0
        for c in range(k):
            if (base + c) in pos:
                col = c
                break
        coloring.append(col)
    return {"coloring": coloring}
