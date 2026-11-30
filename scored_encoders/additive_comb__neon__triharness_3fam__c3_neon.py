import math


def _gen_eq(
    n: int,
    a: int,
    b: int,
    cc: int,
    distinct: bool,
    forb1: set[int],
    forb2: set[tuple[int, int]],
    forb3: set[tuple[int, int, int]],
) -> bool:
    if not distinct and a + b == cc:
        forb1.update(range(1, n + 1))
        return True
    g_bc = math.gcd(b, cc)
    b1 = b // g_bc
    c1 = cc // g_bc
    b_inv = pow(b1, -1, c1) if c1 > 1 else 0
    x_max = min(n, (cc * n - b) // a)
    produced = False
    same_ab = a == b
    for x in range(g_bc, x_max + 1, g_bc):
        y_max = min(n, (cc * n - a * x) // b)
        if y_max < 1:
            break
        if same_ab:
            y_min = x + 1 if distinct else x
            if y_min > y_max:
                break
        else:
            y_min = 1
        r = (-a * (x // g_bc) * b_inv) % c1
        y0 = y_min + ((r - y_min) % c1)
        for y in range(y0, y_max + 1, c1):
            z = (a * x + b * y) // cc
            if distinct:
                if x == y or x == z or y == z:
                    continue
                t = (x, y, z) if x < y < z else tuple(sorted((x, y, z)))
                forb3.add(t)
                produced = True
            else:
                if x == y:
                    forb2.add((x, z) if x < z else (z, x))
                elif x == z or y == z:
                    forb2.add((x, y) if x < y else (y, x))
                else:
                    t = (x, y, z) if x < y < z else tuple(sorted((x, y, z)))
                    forb3.add(t)
                produced = True
    return produced


def _build_constraints(
    n: int,
    eq_rules: tuple[tuple[int, int, int, bool], ...],
    min_ap: int | None,
) -> tuple[
    tuple[int, ...],
    tuple[tuple[int, int], ...],
    tuple[tuple[int, int, int], ...],
    tuple[tuple[int, ...], ...],
    bool,
]:
    forb1: set[int] = set()
    forb2: set[tuple[int, int]] = set()
    forb3: set[tuple[int, int, int]] = set()
    is_refl = True
    for a, b, cc, distinct in eq_rules:
        if len(forb1) == n:
            break
        produced = _gen_eq(n, a, b, cc, distinct, forb1, forb2, forb3)
        if produced and a + b != cc:
            is_refl = False
    if len(forb1) == n:
        return tuple(range(1, n + 1)), (), (), (), True
    if min_ap == 3 and n >= 3:
        for d in range(1, (n - 1) // 2 + 1):
            for s in range(1, n - 2 * d + 1):
                forb3.add((s, s + d, s + 2 * d))
        min_ap = None
    if forb1:
        forb2 = {p for p in forb2 if p[0] not in forb1 and p[1] not in forb1}
        forb3 = {
            t for t in forb3
            if t[0] not in forb1 and t[1] not in forb1 and t[2] not in forb1
        }
    if forb2:
        forb3 = {
            t for t in forb3
            if (t[0], t[1]) not in forb2
            and (t[0], t[2]) not in forb2
            and (t[1], t[2]) not in forb2
        }
    ap_tuples: list[tuple[int, ...]] = []
    if min_ap is not None and 4 <= min_ap <= n:
        L = min_ap
        chk3 = bool(forb3) and L <= 8
        for d in range(1, (n - 1) // (L - 1) + 1):
            for s in range(1, n - (L - 1) * d + 1):
                tup = tuple(s + i * d for i in range(L))
                if forb1 and any(x in forb1 for x in tup):
                    continue
                if forb2 and any(
                    (tup[i], tup[j]) in forb2
                    for i in range(L)
                    for j in range(i + 1, L)
                ):
                    continue
                if chk3 and any(
                    (tup[i], tup[j], tup[m]) in forb3
                    for i in range(L)
                    for j in range(i + 1, L)
                    for m in range(j + 1, L)
                ):
                    continue
                ap_tuples.append(tup)
    return (
        tuple(sorted(forb1)),
        tuple(sorted(forb2)),
        tuple(sorted(forb3)),
        tuple(ap_tuples),
        is_refl,
    )


def _add_amo(vars_x: list[int], clauses: list[list[int]], next_var: int) -> int:
    m = len(vars_x)
    if m <= 6:
        for i in range(m):
            vi = -vars_x[i]
            for j in range(i + 1, m):
                clauses.append([vi, -vars_x[j]])
        return next_var
    s = list(range(next_var, next_var + m - 1))
    next_var += m - 1
    clauses.append([-vars_x[0], s[0]])
    clauses.append([-vars_x[m - 1], -s[m - 2]])
    for i in range(1, m - 1):
        clauses.append([-vars_x[i], s[i]])
        clauses.append([-s[i - 1], s[i]])
        clauses.append([-vars_x[i], -s[i - 1]])
    return next_var


def _add_k2_lex(
    pairs: list[tuple[int, int]],
    clauses: list[list[int]],
    next_var: int,
    start_eq: int | None = None,
) -> int:
    if not pairs:
        return next_var
    prev = start_eq
    last = len(pairs) - 1
    for idx, (l_v, r_v) in enumerate(pairs):
        if prev is None:
            clauses.append([-l_v, r_v])
            if idx < last:
                eq = next_var
                next_var += 1
                clauses.append([l_v, r_v, eq])
                clauses.append([-l_v, -r_v, eq])
                clauses.append([l_v, -r_v, -eq])
                prev = eq
        else:
            clauses.append([-prev, -l_v, r_v])
            if idx < last:
                eq = next_var
                next_var += 1
                clauses.append([-prev, l_v, r_v, eq])
                clauses.append([-prev, -l_v, -r_v, eq])
                clauses.append([prev, -eq])
                clauses.append([l_v, -r_v, -eq])
                prev = eq
    return next_var


def _add_k2_anti(
    pairs: list[tuple[int, int]],
    clauses: list[list[int]],
    next_var: int,
    start_anti: int,
) -> int:
    prev = start_anti
    last = len(pairs) - 1
    for idx, (l_v, r_v) in enumerate(pairs):
        clauses.append([-prev, -l_v, -r_v])
        if idx < last:
            cur = next_var
            next_var += 1
            clauses.append([-prev, -l_v, r_v, cur])
            clauses.append([-prev, l_v, -r_v, cur])
            clauses.append([prev, -cur])
            clauses.append([l_v, r_v, -cur])
            prev = cur
    return next_var


def _add_mk_lex(
    pairs: list[tuple[int, int]],
    c_order: list[int],
    k: int,
    clauses: list[list[int]],
    next_var: int,
) -> int:
    p_use = min(len(pairs), 24 if k <= 6 else 8)
    if p_use <= 0:
        return next_var
    prev: int | None = None
    for idx in range(p_use):
        l_x, r_x = pairs[idx]
        l_base = (l_x - 1) * k + 1
        r_base = (r_x - 1) * k + 1
        for a in range(1, k):
            la = -(l_base + c_order[a])
            for b in range(a):
                rb = -(r_base + c_order[b])
                clauses.append([la, rb] if prev is None else [-prev, la, rb])
        if idx < p_use - 1:
            eq = next_var
            next_var += 1
            if prev is not None:
                clauses.append([prev, -eq])
            for a in range(k):
                la = -(l_base + c_order[a])
                ra = -(r_base + c_order[a])
                clauses.append(
                    [la, ra, eq] if prev is None else [-prev, la, ra, eq]
                )
            for a in range(k):
                la = -(l_base + c_order[a])
                for b in range(a + 1, k):
                    clauses.append([la, -(r_base + c_order[b]), -eq])
            prev = eq
    return next_var


def _add_color_sym(
    group: list[int],
    order: list[int],
    k: int,
    clauses: list[list[int]],
    next_var: int,
) -> int:
    m = len(group)
    n = len(order)
    for j in range(1, m):
        cj = group[j]
        for idx in range(min(j, n)):
            clauses.append([-((order[idx] - 1) * k + cj + 1)])
    if m == k and n >= 1:
        clauses.append([(order[0] - 1) * k + group[0] + 1])
    start_j = 1 if m == k else 0
    for j in range(start_j, m - 1):
        c_prev = group[j]
        c_next = group[j + 1]
        if j + 1 >= n:
            break
        prev_seen = (order[j] - 1) * k + c_prev + 1
        clauses.append([-((order[j + 1] - 1) * k + c_next + 1), prev_seen])
        for idx in range(j + 2, n):
            v_elem = (order[idx - 1] - 1) * k + c_prev + 1
            cur_seen = next_var
            next_var += 1
            clauses.append([-cur_seen, v_elem, prev_seen])
            clauses.append([-v_elem, cur_seen])
            clauses.append([-prev_seen, cur_seen])
            clauses.append([-((order[idx] - 1) * k + c_next + 1), cur_seen])
            prev_seen = cur_seen
    return next_var


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = int(instance.get("N", 0))
    k = int(instance.get("k", 0))
    if n <= 0:
        return 0, [], {"N": 0, "k": k}
    if k <= 0:
        return 1, [[1], [-1]], {"N": n, "k": k}

    eq_sets: list[set[tuple[int, int, int, bool]]] = [set() for _ in range(k)]
    min_aps: list[int | None] = [None] * k
    for rule in instance.get("rules", ()):
        c = int(rule.get("color", -1))
        if not (0 <= c < k):
            continue
        distinct = bool(rule.get("distinct", False))
        eq = rule.get("eq")
        if eq and len(eq) == 3:
            a, b, cc = int(eq[0]), int(eq[1]), int(eq[2])
            if a > 0 and b > 0 and cc > 0:
                g = math.gcd(a, math.gcd(b, cc))
                a, b, cc = a // g, b // g, cc // g
                if a > b:
                    a, b = b, a
                if distinct and a == 1 and b == 1 and cc == 2:
                    min_aps[c] = 3 if min_aps[c] is None else min(min_aps[c], 3)
                else:
                    eq_sets[c].add((a, b, cc, distinct))
        ap_len = rule.get("ap_len")
        if ap_len is not None and int(ap_len) >= 3:
            L = int(ap_len)
            min_aps[c] = L if min_aps[c] is None else min(min_aps[c], L)

    cache: dict[tuple, tuple] = {}
    color_data = []
    for c in range(k):
        rsig = (tuple(sorted(eq_sets[c])), min_aps[c])
        if rsig not in cache:
            cache[rsig] = _build_constraints(n, rsig[0], rsig[1])
        color_data.append(cache[rsig])

    all_refl = all(color_data[c][4] for c in range(k))
    clauses: list[list[int]] = []

    if k == 1:
        for x in range(1, n + 1):
            clauses.append([x])
        f1, f2, f3, aps, _ = color_data[0]
        for x in f1:
            clauses.append([-x])
        for u, v in f2:
            clauses.append([-u, -v])
        for u, v, w in f3:
            clauses.append([-u, -v, -w])
        for tup in aps:
            clauses.append([-x for x in tup])
        return n, clauses, {"N": n, "k": 1}

    if k == 2:
        next_var = n + 1
        for c, sign in ((0, 1), (1, -1)):
            f1, f2, f3, aps, _ = color_data[c]
            for x in f1:
                clauses.append([sign * x])
            for u, v in f2:
                clauses.append([sign * u, sign * v])
            for u, v, w in f3:
                clauses.append([sign * u, sign * v, sign * w])
            for tup in aps:
                clauses.append([sign * x for x in tup])
        same_colors = color_data[0][:4] == color_data[1][:4]
        if all_refl:
            if n % 2 == 1:
                m = (n + 1) // 2
                pairs = [(m - t, m + t) for t in range(1, min(m, 129))]
                if same_colors:
                    clauses.append([-m])
                next_var = _add_k2_lex(pairs, clauses, next_var)
            else:
                h = n // 2
                pairs = [(h + 1 - t, h + t) for t in range(1, min(h + 1, 129))]
                if same_colors:
                    clauses.append([-h])
                    if len(pairs) > 1:
                        r0 = pairs[0][1]
                        next_var = _add_k2_lex(pairs[1:], clauses, next_var, -r0)
                        next_var = _add_k2_anti(pairs[1:], clauses, next_var, r0)
                else:
                    next_var = _add_k2_lex(pairs, clauses, next_var)
        elif same_colors:
            deg = [0] * (n + 1)
            f1, f2, f3, aps, _ = color_data[0]
            for x in f1:
                deg[x] += 1
            for u, v in f2:
                deg[u] += 1
                deg[v] += 1
            for u, v, w in f3:
                deg[u] += 1
                deg[v] += 1
                deg[w] += 1
            for tup in aps:
                for x in tup:
                    deg[x] += 1
            best = max(range(1, n + 1), key=lambda x: (deg[x], -x))
            clauses.append([-best])
        return next_var - 1, clauses, {"N": n, "k": 2}

    next_var = n * k + 1
    for x in range(1, n + 1):
        base = (x - 1) * k + 1
        vx = [base + c for c in range(k)]
        clauses.append(vx)
        next_var = _add_amo(vx, clauses, next_var)

    for c in range(k):
        f1, f2, f3, aps, _ = color_data[c]
        off = c + 1
        for x in f1:
            clauses.append([-((x - 1) * k + off)])
        for u, v in f2:
            clauses.append([-((u - 1) * k + off), -((v - 1) * k + off)])
        for u, v, w in f3:
            clauses.append(
                [-((u - 1) * k + off), -((v - 1) * k + off), -((w - 1) * k + off)]
            )
        for tup in aps:
            clauses.append([-((x - 1) * k + off) for x in tup])

    sig_groups: dict[tuple, list[int]] = {}
    for c in range(k):
        sig = color_data[c][:4]
        sig_groups.setdefault(sig, []).append(c)
    classes = sorted(sig_groups.values(), key=lambda g: g[0])

    if all_refl:
        if n % 2 == 1:
            m = (n + 1) // 2
            pairs = [(m - t, m + t) for t in range(1, m)]
            center_order = [m]
            for l_x, r_x in pairs:
                center_order.append(l_x)
                center_order.append(r_x)
        else:
            h = n // 2
            pairs = [(h + 1 - t, h + t) for t in range(1, h + 1)]
            center_order = []
            for l_x, r_x in pairs:
                center_order.append(l_x)
                center_order.append(r_x)
        c_order = [c for grp in classes for c in grp]
        for grp in classes:
            if len(grp) >= 2:
                next_var = _add_color_sym(grp, center_order, k, clauses, next_var)
        next_var = _add_mk_lex(pairs, c_order, k, clauses, next_var)
        if n % 2 == 0 and n >= 4 and len(classes) == 1:
            h = n // 2
            c0, c1, c2 = c_order[0], c_order[1], c_order[2]
            v_r1 = -(h * k + c1 + 1)
            v_l2_1 = -((h - 2) * k + c1 + 1)
            v_l2_2 = -((h - 2) * k + c2 + 1)
            v_r2_0 = -((h + 1) * k + c0 + 1)
            v_r2_1 = -((h + 1) * k + c1 + 1)
            clauses.append([v_r1, v_l2_1, v_r2_1])
            clauses.append([v_r1, v_l2_2, v_r2_0])
            clauses.append([v_r1, v_l2_2, v_r2_1])
    else:
        for grp in classes:
            if len(grp) < 2:
                continue
            deg = [0] * (n + 1)
            f1, f2, f3, aps, _ = color_data[grp[0]]
            for x in f1:
                deg[x] += 1
            for u, v in f2:
                deg[u] += 1
                deg[v] += 1
            for u, v, w in f3:
                deg[u] += 1
                deg[v] += 1
                deg[w] += 1
            for tup in aps:
                for x in tup:
                    deg[x] += 1
            order = sorted(range(1, n + 1), key=lambda x: (-deg[x], x))
            next_var = _add_color_sym(grp, order, k, clauses, next_var)

    return next_var - 1, clauses, {"N": n, "k": k}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    n = int(meta.get("N", instance.get("N", 0)))
    k = int(meta.get("k", instance.get("k", 0)))
    if n <= 0:
        return {"coloring": []}
    if k == 1:
        return {"coloring": [0] * n}
    pos = {lit for lit in model_lits if lit > 0}
    if k == 2:
        return {"coloring": [1 if x in pos else 0 for x in range(1, n + 1)]}
    coloring = []
    for x in range(n):
        base = x * k + 1
        chosen = 0
        for c in range(k):
            if base + c in pos:
                chosen = c
                break
        coloring.append(chosen)
    return {"coloring": coloring}
