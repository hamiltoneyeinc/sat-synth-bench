import math


def _normalize_rules(N, k, rules):
    eq_sets = [set() for _ in range(k)]
    min_ap = [0] * k
    for rule in rules:
        c = int(rule["color"])
        if c < 0 or c >= k:
            continue
        eq = rule.get("eq")
        if eq is not None and len(eq) == 3:
            a, b, cc = int(eq[0]), int(eq[1]), int(eq[2])
            if a > 0 and b > 0 and cc > 0:
                g = math.gcd(a, math.gcd(b, cc))
                a //= g
                b //= g
                cc //= g
                if a < b:
                    a, b = b, a
                dist = bool(rule.get("distinct", False))
                if a == 1 and b == 1 and cc == 2 and dist:
                    min_ap[c] = 3 if min_ap[c] == 0 else min(min_ap[c], 3)
                else:
                    eq_sets[c].add((a, b, cc, dist))
        ap_len = rule.get("ap_len")
        if ap_len is not None:
            L = int(ap_len)
            if L >= 3:
                min_ap[c] = L if min_ap[c] == 0 else min(min_ap[c], L)

    sigs = []
    reflect_sym = N >= 2
    for c in range(k):
        es = eq_sets[c]
        if es:
            es = {
                item
                for item in es
                if not (item[3] and (item[0], item[1], item[2], False) in es)
            }
            if reflect_sym:
                for a, b, cc, _ in es:
                    if a + b != cc:
                        reflect_sym = False
                        break
        sigs.append((tuple(sorted(es)), min_ap[c]))
    return sigs, reflect_sym


def _build_sig_constraints(N, eq_tuple, min_ap):
    unit_set = set()
    bin_set = set()
    tri_set = set()

    for a, b, cc, dist in eq_tuple:
        if not dist and a + b == cc:
            return list(range(1, N + 1)), [], [], [], [0] * (N + 1)

        g_bc = math.gcd(b, cc)
        b_p = b // g_bc
        cc_p = cc // g_bc
        inv_b = pow(b_p, -1, cc_p) if cc_p > 1 else 0
        x_max = (cc * N - b) // a
        if x_max > N:
            x_max = N
        same_ab = a == b

        for x in range(g_bc, x_max + 1, g_bc):
            ax = a * x
            y_min = 1 if cc <= ax else (cc - ax + b - 1) // b
            if same_ab and y_min < x:
                y_min = x
            y_max = (cc * N - ax) // b
            if y_max > N:
                y_max = N
            if y_min > y_max:
                continue
            if cc_p == 1:
                y_start = y_min
            else:
                r = (-a * (x // g_bc) * inv_b) % cc_p
                y_start = y_min + (r - y_min) % cc_p

            for y in range(y_start, y_max + 1, cc_p):
                z = (ax + b * y) // cc
                if dist:
                    if x != y and x != z and y != z:
                        u, v, w = x, y, z
                        if u > v:
                            u, v = v, u
                        if v > w:
                            v, w = w, v
                        if u > v:
                            u, v = v, u
                        tri_set.add((u, v, w))
                else:
                    if x == y:
                        if x == z:
                            unit_set.add(x)
                        else:
                            bin_set.add((x, z) if x < z else (z, x))
                    elif x == z or y == z:
                        bin_set.add((x, y) if x < y else (y, x))
                    else:
                        u, v, w = x, y, z
                        if u > v:
                            u, v = v, u
                        if v > w:
                            v, w = w, v
                        if u > v:
                            u, v = v, u
                        tri_set.add((u, v, w))

    if len(unit_set) == N:
        return list(range(1, N + 1)), [], [], [], [0] * (N + 1)

    if min_ap == 3:
        for d in range(1, (N - 1) // 2 + 1):
            d2 = d * 2
            for s in range(1, N - d2 + 1):
                tri_set.add((s, s + d, s + d2))

    if unit_set:
        if bin_set:
            bin_set = {p for p in bin_set if p[0] not in unit_set and p[1] not in unit_set}
        if tri_set:
            tri_set = {
                t
                for t in tri_set
                if t[0] not in unit_set and t[1] not in unit_set and t[2] not in unit_set
            }

    if bin_set and tri_set:
        tri_set = {
            t
            for t in tri_set
            if (t[0], t[1]) not in bin_set
            and (t[0], t[2]) not in bin_set
            and (t[1], t[2]) not in bin_set
        }

    units = sorted(unit_set)
    bins = sorted(bin_set)
    tris = sorted(tri_set)
    deg = [0] * (N + 1)
    for u, v in bins:
        deg[u] += 4
        deg[v] += 4
    for u, v, w in tris:
        deg[u] += 2
        deg[v] += 2
        deg[w] += 2

    aps = []
    if min_ap >= 4 and min_ap <= N:
        has_u = bool(unit_set)
        has_b = bool(bin_set)
        has_t = bool(tri_set) and min_ap <= 8
        span = min_ap - 1
        for d in range(1, (N - 1) // span + 1):
            for s in range(1, N - span * d + 1):
                ap = tuple(s + j * d for j in range(min_ap))
                if has_u and any(t in unit_set for t in ap):
                    continue
                if has_b:
                    sub = False
                    for i in range(min_ap - 1):
                        ai = ap[i]
                        for j in range(i + 1, min_ap):
                            if (ai, ap[j]) in bin_set:
                                sub = True
                                break
                        if sub:
                            break
                    if sub:
                        continue
                if has_t:
                    sub = False
                    for i in range(min_ap - 2):
                        ai = ap[i]
                        for j in range(i + 1, min_ap - 1):
                            aj = ap[j]
                            for m in range(j + 1, min_ap):
                                if (ai, aj, ap[m]) in tri_set:
                                    sub = True
                                    break
                            if sub:
                                break
                        if sub:
                            break
                    if sub:
                        continue
                aps.append(ap)
                for t in ap:
                    deg[t] += 1

    return units, bins, tris, aps, deg


def _add_lex_ge(clauses, nvars, a_lits, b_lits, guard_lit=0):
    L = len(a_lits)
    e_prev = guard_lit
    for i in range(L):
        a = a_lits[i]
        b = b_lits[i]
        if e_prev == 0:
            clauses.append([a, -b])
        else:
            clauses.append([-e_prev, a, -b])
        if i + 1 < L:
            nvars += 1
            e_cur = nvars
            if e_prev == 0:
                clauses.append([-a, -b, e_cur])
                clauses.append([a, b, e_cur])
            else:
                clauses.append([-e_cur, e_prev])
                clauses.append([-e_prev, -a, -b, e_cur])
                clauses.append([-e_prev, a, b, e_cur])
            e_prev = e_cur
    return nvars


def _add_amo(clauses, nvars, lits):
    m = len(lits)
    if m <= 6:
        for i in range(m - 1):
            li = -lits[i]
            for j in range(i + 1, m):
                clauses.append([li, -lits[j]])
        return nvars
    clauses.append([-lits[0], -lits[1]])
    prev = lits[0]
    for j in range(1, m - 1):
        nvars += 1
        cur = nvars
        clauses.append([-prev, cur])
        clauses.append([-lits[j], cur])
        clauses.append([-cur, -lits[j + 1]])
        prev = cur
    return nvars


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    N = int(instance["N"])
    k = int(instance["k"])
    rules = instance.get("rules", [])
    meta = {"N": N, "k": k}

    if k <= 0:
        return 1, [[1], [-1]], meta
    if N <= 0:
        return 0, [], meta

    sigs, reflect_sym = _normalize_rules(N, k, rules)
    sig_cache = {}
    for sig in sigs:
        if sig not in sig_cache:
            sig_cache[sig] = _build_sig_constraints(N, sig[0], sig[1])

    clauses = []

    if k == 1:
        nvars = N
        for x in range(1, N + 1):
            clauses.append([x])
        units, bins, tris, aps, _ = sig_cache[sigs[0]]
        for x in units:
            clauses.append([-x])
        for u, v in bins:
            clauses.append([-u, -v])
        for u, v, w in tris:
            clauses.append([-u, -v, -w])
        for ap in aps:
            clauses.append([-t for t in ap])
        return nvars, clauses, meta

    if k == 2:
        nvars = N
        c0 = sig_cache[sigs[0]]
        c1 = sig_cache[sigs[1]]
        if sigs[0] == sigs[1]:
            if reflect_sym:
                if N % 2 == 1:
                    mid = (N + 1) // 2
                    clauses.append([mid])
                    t_len = min(mid - 1, 16)
                    if t_len > 0:
                        a_lits = [mid - 1 - i for i in range(t_len)]
                        b_lits = [mid + 1 + i for i in range(t_len)]
                        nvars = _add_lex_ge(clauses, nvars, a_lits, b_lits)
                else:
                    mid = N // 2
                    clauses.append([mid])
                    t_len = min(mid - 1, 12)
                    if t_len > 0:
                        a_lits = [mid - 1 - i for i in range(t_len)]
                        b_pos = [mid + 2 + i for i in range(t_len)]
                        b_neg = [-(mid + 2 + i) for i in range(t_len)]
                        nvars = _add_lex_ge(clauses, nvars, a_lits, b_pos, mid + 1)
                        nvars = _add_lex_ge(clauses, nvars, a_lits, b_neg, -(mid + 1))
            else:
                deg = c0[4]
                p0 = max(range(1, N + 1), key=lambda x: (deg[x], -x))
                clauses.append([p0])
        elif reflect_sym:
            half = N // 2
            t_len = min(half, 16)
            a_lits = [half - i for i in range(t_len)]
            b_lits = [N + 1 - (half - i) for i in range(t_len)]
            nvars = _add_lex_ge(clauses, nvars, a_lits, b_lits)

        for x in c0[0]:
            clauses.append([-x])
        for x in c1[0]:
            clauses.append([x])
        for u, v in c0[1]:
            clauses.append([-u, -v])
        for u, v in c1[1]:
            clauses.append([u, v])
        for u, v, w in c0[2]:
            clauses.append([-u, -v, -w])
        for u, v, w in c1[2]:
            clauses.append([u, v, w])
        for ap in c0[3]:
            clauses.append([-t for t in ap])
        for ap in c1[3]:
            clauses.append(list(ap))
        return nvars, clauses, meta

    nvars = N * k
    pos_lit = [[(x - 1) * k + c + 1 for x in range(N + 1)] for c in range(k)]
    neg_lit = [[-pos_lit[c][x] for x in range(N + 1)] for c in range(k)]

    class_map = {}
    classes = []
    for c in range(k):
        sig = sigs[c]
        if sig not in class_map:
            class_map[sig] = []
            classes.append(class_map[sig])
        class_map[sig].append(c)

    fixed_colors = [cls[0] for cls in classes if len(cls) == 1]
    sym_classes = [cls for cls in classes if len(cls) >= 2]

    all_one_class = len(sym_classes) == 1 and not fixed_colors
    if reflect_sym and fixed_colors:
        c_fix = max(fixed_colors, key=lambda c: (sum(sig_cache[sigs[c]][4]), -c))
        half = N // 2
        t_len = min(half, 12)
        a_lits = [pos_lit[c_fix][half - i] for i in range(t_len)]
        b_lits = [pos_lit[c_fix][N + 1 - (half - i)] for i in range(t_len)]
        nvars = _add_lex_ge(clauses, nvars, a_lits, b_lits)
    elif reflect_sym and all_one_class:
        c0_id = sym_classes[0][0]
        if N % 2 == 1:
            mid = (N + 1) // 2
            clauses.append([neg_lit[c0_id][mid + 1], pos_lit[c0_id][mid - 1]])
        elif N >= 4:
            mid = N // 2
            clauses.append(
                [neg_lit[c0_id][mid + 1], neg_lit[c0_id][mid + 2], pos_lit[c0_id][mid - 1]]
            )

    for grp in sym_classes:
        m = len(grp)
        deg = sig_cache[sigs[grp[0]]][4]
        t_lim = min(N - 1, max(m + 2, min(40, 128 // max(1, m - 1))))
        if all_one_class and reflect_sym:
            if N % 2 == 1:
                mid = (N + 1) // 2
                head = [mid, mid - 1, mid + 1]
            else:
                mid = N // 2
                head = [mid, mid + 1, mid - 1, mid + 2] if N >= 4 else [mid, mid + 1]
            used = set(head)
            rest = [x for x in range(1, N + 1) if x not in used]
            rest.sort(key=lambda x: (-deg[x], abs(2 * x - (N + 1)), x))
            pivots = (head + rest)[: t_lim + 1]
        else:
            pivots = sorted(range(1, N + 1), key=lambda x: (-deg[x], x))[: t_lim + 1]

        t_lim = len(pivots) - 1
        all_sym = m == k
        if all_sym:
            clauses.append([pos_lit[grp[0]][pivots[0]]])
            for j in range(1, m):
                clauses.append([neg_lit[grp[j]][pivots[0]]])
            for i in range(1, min(t_lim, m - 2) + 1):
                pi = pivots[i]
                for j in range(i + 1, m):
                    clauses.append([neg_lit[grp[j]][pi]])
            j_start = 1
        else:
            for i in range(min(t_lim, m - 2) + 1):
                pi = pivots[i]
                for j in range(i + 1, m):
                    clauses.append([neg_lit[grp[j]][pi]])
            j_start = 0

        for j in range(j_start, min(m - 1, t_lim)):
            cj = grp[j]
            cj1 = grp[j + 1]
            u_prev = pos_lit[cj][pivots[j]]
            for i in range(j + 1, t_lim + 1):
                pi = pivots[i]
                clauses.append([neg_lit[cj1][pi], u_prev])
                if i < t_lim:
                    nvars += 1
                    u_cur = nvars
                    v_ij = pos_lit[cj][pi]
                    clauses.append([-u_cur, u_prev, v_ij])
                    clauses.append([-u_prev, u_cur])
                    clauses.append([-v_ij, u_cur])
                    u_prev = u_cur

    for c in range(k):
        nl = neg_lit[c]
        for x in sig_cache[sigs[c]][0]:
            clauses.append([nl[x]])

    for x in range(1, N + 1):
        base = (x - 1) * k + 1
        lits = list(range(base, base + k))
        nvars = _add_amo(clauses, nvars, lits)
        clauses.append(lits)

    for c in range(k):
        _, bins, tris, aps, _ = sig_cache[sigs[c]]
        nl = neg_lit[c]
        for u, v in bins:
            clauses.append([nl[u], nl[v]])
        for u, v, w in tris:
            clauses.append([nl[u], nl[v], nl[w]])
        for ap in aps:
            clauses.append([nl[t] for t in ap])

    return nvars, clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    N = int(instance["N"])
    k = int(instance["k"])
    if N <= 0:
        return {"coloring": []}
    if k == 1:
        return {"coloring": [0] * N}
    pos = {lit for lit in model_lits if lit > 0}
    if k == 2:
        return {"coloring": [0 if x in pos else 1 for x in range(1, N + 1)]}
    coloring = [0] * N
    for x in range(N):
        base = x * k + 1
        for c in range(k):
            if base + c in pos:
                coloring[x] = c
                break
    return {"coloring": coloring}
