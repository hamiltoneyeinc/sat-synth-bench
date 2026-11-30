import math


def _normalize_rules(N, k, rules):
    eq_sets = [set() for _ in range(k)]
    min_ap = [0] * k
    dead = [False] * k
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
                if not dist and a + b == cc:
                    dead[c] = True
                elif a == 1 and b == 1 and cc == 2 and dist:
                    min_ap[c] = 3 if min_ap[c] == 0 else min(min_ap[c], 3)
                else:
                    eq_sets[c].add((a, b, cc, dist))
        ap_len = rule.get("ap_len")
        if ap_len is not None:
            L = int(ap_len)
            if L >= 3:
                min_ap[c] = L if min_ap[c] == 0 else min(min_ap[c], L)

    live_colors = [c for c in range(k) if not dead[c]]
    sigs = []
    reflect_sym = N >= 2
    for c in live_colors:
        es = eq_sets[c]
        if es:
            es = {
                item
                for item in es
                if not (item[3] and (item[0], item[1], item[2], False) in es)
            }
            if reflect_sym and any(a + b != cc for a, b, cc, _ in es):
                reflect_sym = False
        sigs.append((tuple(sorted(es)), min_ap[c]))
    return live_colors, sigs, reflect_sym


def _build_sig_constraints(N, eq_tuple, min_ap):
    bin_set = set()
    tri_set = set()

    for a, b, cc, dist in eq_tuple:
        g_bc = math.gcd(b, cc)
        b_p = b // g_bc
        cc_p = cc // g_bc
        inv_b = pow(b_p, -1, cc_p) if cc_p > 1 else 0
        same_ab = a == b
        x_max = (cc * N) // (a + b) if same_ab else (cc * N - b) // a
        if x_max > N:
            x_max = N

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
                if x == y:
                    if not dist:
                        bin_set.add((x, z) if x < z else (z, x))
                elif x == z or y == z:
                    if not dist:
                        bin_set.add((x, y) if x < y else (y, x))
                else:
                    tri_set.add((x, y, z) if x < y < z else tuple(sorted((x, y, z))))

    if min_ap == 3:
        for d in range(1, (N - 1) // 2 + 1):
            d2 = d * 2
            for s in range(1, N - d2 + 1):
                tri_set.add((s, s + d, s + d2))

    if bin_set and tri_set:
        tri_set = {
            t
            for t in tri_set
            if (t[0], t[1]) not in bin_set
            and (t[0], t[2]) not in bin_set
            and (t[1], t[2]) not in bin_set
        }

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
    if 4 <= min_ap <= N:
        has_b = bool(bin_set)
        has_t = bool(tri_set) and min_ap <= 8
        span = min_ap - 1
        for d in range(1, (N - 1) // span + 1):
            for s in range(1, N - span * d + 1):
                ap = tuple(s + j * d for j in range(min_ap))
                if has_b and any(
                    (ap[i], ap[j]) in bin_set
                    for i in range(min_ap - 1)
                    for j in range(i + 1, min_ap)
                ):
                    continue
                if has_t and any(
                    (ap[i], ap[j], ap[q]) in tri_set
                    for i in range(min_ap - 2)
                    for j in range(i + 1, min_ap - 1)
                    for q in range(j + 1, min_ap)
                ):
                    continue
                aps.append(ap)
                for t in ap:
                    deg[t] += 1

    return bins, tris, aps, deg


def _add_lex_ge(clauses, nvars, a_lits, b_lits, guard_lit=0):
    L = len(a_lits)
    e_prev = guard_lit
    for i in range(L):
        a = a_lits[i]
        b = b_lits[i]
        clauses.append([a, -b] if e_prev == 0 else [-e_prev, a, -b])
        if i + 1 < L:
            nvars += 1
            e_cur = nvars
            if e_prev == 0:
                clauses.append([-a, -b, e_cur])
                clauses.append([a, b, e_cur])
                clauses.append([-a, b, -e_cur])
            else:
                clauses.append([-e_cur, e_prev])
                clauses.append([-e_prev, -a, -b, e_cur])
                clauses.append([-e_prev, a, b, e_cur])
                clauses.append([-a, b, -e_cur])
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


def _pick_pivots(N, m, bins, deg, t_lim, centered_reflect):
    if centered_reflect:
        if N % 2 == 1:
            mid = (N + 1) // 2
            head = [mid, mid - 1, mid + 1]
        else:
            mid = N // 2
            head = [mid, mid + 1, mid - 1, mid + 2] if N >= 4 else [mid, mid + 1]
        used = set(head)
        rest = [x for x in range(1, N + 1) if x not in used]
        rest.sort(key=lambda x: (-deg[x], abs(2 * x - (N + 1)), x))
        return (head + rest)[: t_lim + 1]

    if bins and m >= 2:
        bin_adj = [[] for _ in range(N + 1)]
        for u, v in bins:
            bin_adj[u].append(v)
            bin_adj[v].append(u)
        used = [False] * (N + 1)
        conn = [0] * (N + 1)
        head = []
        for _ in range(min(m, N)):
            best = max(
                (x for x in range(1, N + 1) if not used[x]),
                key=lambda x: (conn[x], deg[x], -x),
            )
            head.append(best)
            used[best] = True
            for nb in bin_adj[best]:
                conn[nb] += 1
        rest = [x for x in range(1, N + 1) if not used[x]]
        rest.sort(key=lambda x: (-deg[x], x))
        return (head + rest)[: t_lim + 1]

    return sorted(range(1, N + 1), key=lambda x: (-deg[x], x))[: t_lim + 1]


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    N = int(instance["N"])
    k = int(instance["k"])
    rules = instance.get("rules") or []
    meta = {"N": N, "k": k}

    if k <= 0:
        return 1, [[1], [-1]], meta
    if N <= 0:
        return 0, [], meta

    live_colors, sigs, reflect_sym = _normalize_rules(N, k, rules)
    if not live_colors:
        clauses = [[x] for x in range(1, N + 1)] + [[-x] for x in range(1, N + 1)]
        return N, clauses, meta

    meta["color_map"] = live_colors
    m_colors = len(live_colors)
    sig_cache = {}
    for sig in sigs:
        if sig not in sig_cache:
            sig_cache[sig] = _build_sig_constraints(N, sig[0], sig[1])

    clauses = []

    if m_colors == 1:
        nvars = N
        for x in range(1, N + 1):
            clauses.append([x])
        bins, tris, aps, _ = sig_cache[sigs[0]]
        for u, v in bins:
            clauses.append([-u, -v])
        for u, v, w in tris:
            clauses.append([-u, -v, -w])
        for ap in aps:
            clauses.append([-t for t in ap])
        return nvars, clauses, meta

    if m_colors == 2:
        nvars = N
        c0 = sig_cache[sigs[0]]
        c1 = sig_cache[sigs[1]]
        if sigs[0] == sigs[1]:
            if reflect_sym:
                if N % 2 == 1:
                    mid = (N + 1) // 2
                    clauses.append([mid])
                    t_len = min(mid - 1, 32)
                    if t_len > 0:
                        a_lits = [mid - 1 - i for i in range(t_len)]
                        b_lits = [mid + 1 + i for i in range(t_len)]
                        nvars = _add_lex_ge(clauses, nvars, a_lits, b_lits)
                else:
                    mid = N // 2
                    clauses.append([mid])
                    t_len = min(mid - 1, 24)
                    if t_len > 0:
                        a_lits = [mid - 1 - i for i in range(t_len)]
                        b_pos = [mid + 2 + i for i in range(t_len)]
                        b_neg = [-(mid + 2 + i) for i in range(t_len)]
                        nvars = _add_lex_ge(clauses, nvars, a_lits, b_pos, mid + 1)
                        nvars = _add_lex_ge(clauses, nvars, a_lits, b_neg, -(mid + 1))
            else:
                deg = c0[3]
                clauses.append([max(range(1, N + 1), key=lambda x: (deg[x], -x))])
        elif reflect_sym:
            half = N // 2
            t_len = min(half, 32)
            a_lits = [half - i for i in range(t_len)]
            b_lits = [N + 1 - (half - i) for i in range(t_len)]
            nvars = _add_lex_ge(clauses, nvars, a_lits, b_lits)

        for u, v in c0[0]:
            clauses.append([-u, -v])
        for u, v in c1[0]:
            clauses.append([u, v])
        for u, v, w in c0[1]:
            clauses.append([-u, -v, -w])
        for u, v, w in c1[1]:
            clauses.append([u, v, w])
        for ap in c0[2]:
            clauses.append([-t for t in ap])
        for ap in c1[2]:
            clauses.append(list(ap))
        return nvars, clauses, meta

    nvars = N * m_colors
    pos_lit = [[(x - 1) * m_colors + c + 1 for x in range(N + 1)] for c in range(m_colors)]
    neg_lit = [[-pos_lit[c][x] for x in range(N + 1)] for c in range(m_colors)]

    class_map = {}
    classes = []
    for c in range(m_colors):
        sig = sigs[c]
        if sig not in class_map:
            class_map[sig] = []
            classes.append(class_map[sig])
        class_map[sig].append(c)

    fixed_colors = [cls[0] for cls in classes if len(cls) == 1]
    sym_classes = [cls for cls in classes if len(cls) >= 2]
    all_one_class = len(sym_classes) == 1 and not fixed_colors

    if reflect_sym and fixed_colors:
        c_fix = max(fixed_colors, key=lambda c: (sum(sig_cache[sigs[c]][3]), -c))
        half = N // 2
        t_len = min(half, 24)
        a_lits = [pos_lit[c_fix][half - i] for i in range(t_len)]
        b_lits = [pos_lit[c_fix][N + 1 - (half - i)] for i in range(t_len)]
        nvars = _add_lex_ge(clauses, nvars, a_lits, b_lits)
    elif reflect_sym and all_one_class:
        c0_id, c1_id = sym_classes[0][0], sym_classes[0][1]
        if N % 2 == 1:
            mid = (N + 1) // 2
            t_len = min(mid - 1, 24)
            if t_len > 0:
                a_lits = [pos_lit[c0_id][mid - 1 - i] for i in range(t_len)]
                b_lits = [pos_lit[c0_id][mid + 1 + i] for i in range(t_len)]
                nvars = _add_lex_ge(clauses, nvars, a_lits, b_lits)
        elif N >= 4:
            mid = N // 2
            t_len = min(mid - 1, 16)
            a_lits = [pos_lit[c0_id][mid - 1 - i] for i in range(t_len)]
            b_same = [pos_lit[c0_id][mid + 2 + i] for i in range(t_len)]
            b_diff = [pos_lit[c1_id][mid + 2 + i] for i in range(t_len)]
            nvars = _add_lex_ge(clauses, nvars, a_lits, b_same, pos_lit[c0_id][mid + 1])
            nvars = _add_lex_ge(clauses, nvars, a_lits, b_diff, pos_lit[c1_id][mid + 1])
    elif reflect_sym:
        grp0 = max(sym_classes, key=lambda g: (sum(sig_cache[sigs[g[0]]][3]), -len(g), -g[0]))
        half = N // 2
        t_len = min(half, 16)
        a_lits, b_lits = [], []
        for i in range(t_len):
            for x, out in ((half - i, a_lits), (N + 1 - (half - i), b_lits)):
                nvars += 1
                z = nvars
                out.append(z)
                for c in grp0:
                    clauses.append([neg_lit[c][x], z])
                clauses.append([-z] + [pos_lit[c][x] for c in grp0])
        nvars = _add_lex_ge(clauses, nvars, a_lits, b_lits)

    for grp in sym_classes:
        m = len(grp)
        bins_g, _, _, deg = sig_cache[sigs[grp[0]]]
        t_lim = min(N - 1, max(m + 2, min(48, 160 // max(1, m - 1))))
        pivots = _pick_pivots(N, m, bins_g, deg, t_lim, all_one_class and reflect_sym)
        t_lim = len(pivots) - 1
        all_sym = m == m_colors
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

        prev_u = None
        for j in range(j_start, min(m - 1, t_lim)):
            cj, cj1 = grp[j], grp[j + 1]
            u_prev = pos_lit[cj][pivots[j]]
            cur_u = {j: u_prev}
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
                    if prev_u is not None:
                        clauses.append([-u_cur, prev_u[i - 1]])
                    cur_u[i] = u_cur
                    u_prev = u_cur
            prev_u = cur_u

    for x in range(1, N + 1):
        base = (x - 1) * m_colors + 1
        lits = list(range(base, base + m_colors))
        nvars = _add_amo(clauses, nvars, lits)
        clauses.append(lits)

    for c in range(m_colors):
        nl = neg_lit[c]
        for u, v in sig_cache[sigs[c]][0]:
            clauses.append([nl[u], nl[v]])
    for c in range(m_colors):
        nl = neg_lit[c]
        for u, v, w in sig_cache[sigs[c]][1]:
            clauses.append([nl[u], nl[v], nl[w]])
    for c in range(m_colors):
        nl = neg_lit[c]
        for ap in sig_cache[sigs[c]][2]:
            clauses.append([nl[t] for t in ap])

    return nvars, clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    N = int(instance["N"])
    if N <= 0:
        return {"coloring": []}
    color_map = meta.get("color_map") or list(range(int(instance["k"])))
    m = len(color_map)
    if m == 1:
        return {"coloring": [color_map[0]] * N}
    pos = {lit for lit in model_lits if lit > 0}
    if m == 2:
        c0, c1 = color_map[0], color_map[1]
        return {"coloring": [c0 if x in pos else c1 for x in range(1, N + 1)]}
    coloring = [color_map[0]] * N
    for x in range(N):
        base = x * m + 1
        for ci in range(m):
            if base + ci in pos:
                coloring[x] = color_map[ci]
                break
    return {"coloring": coloring}
