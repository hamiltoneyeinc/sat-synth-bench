import math
from typing import Any


def _gen_eq_tuples(
    n: int, a: int, b: int, cc: int, distinct: bool
) -> tuple[set[tuple[int, int]], set[tuple[int, int, int]]]:
    """Generate all forbidden pairs/triples for a*x + b*y == cc*z in 1..n (1 <= a <= b)."""
    bins: set[tuple[int, int]] = set()
    terns: set[tuple[int, int, int]] = set()
    same_ab = a == b
    if same_ab:
        x_max = min(n, (cc * n - (a if distinct else 0)) // (2 * a))
    else:
        x_max = min(n, (cc * n - b) // a)
    if x_max < 1:
        return bins, terns

    g_bc = math.gcd(b, cc)
    m = cc // g_bc
    inv_b = pow(b // g_bc, -1, m) if m > 1 else 0

    for x in range(1, x_max + 1):
        ax = a * x
        y_min = (x + 1 if distinct else x) if same_ab else 1
        y_max = min(n, (cc * n - ax) // b)
        if y_max < y_min:
            break
        if ax % g_bc != 0:
            continue
        if m == 1:
            y0 = y_min
        else:
            rem = (-(ax // g_bc) * inv_b) % m
            y0 = y_min + (rem - y_min) % m
        for y in range(y0, y_max + 1, m):
            z = (ax + b * y) // cc
            if distinct:
                if x == y or x == z or y == z:
                    continue
                if x < y:
                    if y < z:
                        terns.add((x, y, z))
                    elif x < z:
                        terns.add((x, z, y))
                    else:
                        terns.add((z, x, y))
                else:
                    if x < z:
                        terns.add((y, x, z))
                    elif y < z:
                        terns.add((y, z, x))
                    else:
                        terns.add((z, y, x))
            else:
                if x == y:
                    if x < z:
                        bins.add((x, z))
                    elif z < x:
                        bins.add((z, x))
                elif x == z:
                    bins.add((x, y) if x < y else (y, x))
                elif y == z:
                    bins.add((x, y) if x < y else (y, x))
                elif x < y:
                    if y < z:
                        terns.add((x, y, z))
                    elif x < z:
                        terns.add((x, z, y))
                    else:
                        terns.add((z, x, y))
                else:
                    if x < z:
                        terns.add((y, x, z))
                    elif y < z:
                        terns.add((y, z, x))
                    else:
                        terns.add((z, y, x))
    return bins, terns


def _gen_ap_tuples(n: int, length: int) -> list[tuple[int, ...]]:
    """Generate all arithmetic progressions of given length >= 3 in 1..n."""
    if n < length:
        return []
    aps: list[tuple[int, ...]] = []
    span = length - 1
    d_max = (n - 1) // span
    for d in range(1, d_max + 1):
        s_max = n - span * d
        for s in range(1, s_max + 1):
            aps.append(tuple(s + i * d for i in range(length)))
    return aps


def _add_amo(clauses: list[list[int]], lits: list[int], next_var: int) -> int:
    """Encode AtMostOne on lits: pairwise for <=7, Sinz sequential counter for >=8."""
    k = len(lits)
    if k <= 7:
        for i in range(k):
            li = -lits[i]
            for j in range(i + 1, k):
                clauses.append([li, -lits[j]])
        return next_var
    s_prev = next_var
    next_var += 1
    clauses.append([-lits[0], s_prev])
    for i in range(1, k - 1):
        s_cur = next_var
        next_var += 1
        li = -lits[i]
        clauses.append([li, s_cur])
        clauses.append([-s_prev, s_cur])
        clauses.append([li, -s_prev])
        s_prev = s_cur
    clauses.append([-lits[k - 1], -s_prev])
    return next_var


def _add_color_sym_break(
    clauses: list[list[int]],
    group: list[int],
    anchors: list[int],
    k: int,
    all_sym: bool,
    next_var: int,
) -> int:
    """Value-precedence symmetry breaking for a sorted symmetric color class (k >= 3)."""
    m = len(group)
    n = len(anchors)
    limit = min(n, 256)
    if all_sym:
        clauses.append([(anchors[0] - 1) * k + group[0] + 1])
    for r in range(min(m - 1, n)):
        base = (anchors[r] - 1) * k + 1
        for j in range(r + 1, m):
            clauses.append([-(base + group[j])])
    first_j = 1 if all_sym else 0
    for j in range(first_j, m - 1):
        if limit <= j + 1:
            break
        cj = group[j]
        cj1 = group[j + 1]
        prev_seen = (anchors[j] - 1) * k + cj + 1
        for r in range(j + 1, limit):
            vr_next = (anchors[r] - 1) * k + cj1 + 1
            clauses.append([-vr_next, prev_seen])
            if r + 1 < limit:
                vr_cur = (anchors[r] - 1) * k + cj + 1
                s_var = next_var
                next_var += 1
                clauses.append([-s_var, vr_cur, prev_seen])
                clauses.append([-vr_cur, s_var])
                clauses.append([-prev_seen, s_var])
                prev_seen = s_var
    return next_var


def _add_rev_lex_break(
    clauses: list[list[int]],
    pairs: list[tuple[int, int]],
    k: int,
    next_var: int,
) -> int:
    """Lex-leader symmetry breaking for reflection x <-> N+1-x."""
    if k == 2:
        lim = min(len(pairs), 64)
        prev_eq = 0
        for i in range(lim):
            lx, rx = pairs[i]
            if i == 0:
                clauses.append([-lx, rx])
            else:
                clauses.append([-prev_eq, -lx, rx])
            if i + 1 < lim:
                eq_v = next_var
                next_var += 1
                if i == 0:
                    clauses.append([lx, rx, eq_v])
                    clauses.append([-lx, -rx, eq_v])
                else:
                    clauses.append([-prev_eq, lx, rx, eq_v])
                    clauses.append([-prev_eq, -lx, -rx, eq_v])
                prev_eq = eq_v
        return next_var

    lim = min(len(pairs), 16 if k <= 8 else 6)
    prev_eq = 0
    for i in range(lim):
        lx, rx = pairs[i]
        bl = (lx - 1) * k + 1
        br = (rx - 1) * k + 1
        for c1 in range(1, k):
            vl = bl + c1
            for c2 in range(c1):
                vr = br + c2
                if i == 0:
                    clauses.append([-vl, -vr])
                else:
                    clauses.append([-prev_eq, -vl, -vr])
        if i + 1 < lim:
            eq_v = next_var
            next_var += 1
            for c in range(k):
                if i == 0:
                    clauses.append([-(bl + c), -(br + c), eq_v])
                else:
                    clauses.append([-prev_eq, -(bl + c), -(br + c), eq_v])
            prev_eq = eq_v
    return next_var


def encode(instance: dict[str, Any]) -> tuple[int, list[list[int]], dict[str, Any]]:
    n = int(instance["N"])
    k = int(instance["k"])
    rules = instance.get("rules", [])

    if n <= 0:
        return 1, [[1]], {"N": 0, "k": k}
    if k <= 0:
        return 1, [[1], [-1]], {"N": n, "k": k}

    banned = [False] * k
    eq_rules: list[set[tuple[int, int, int, bool]]] = [set() for _ in range(k)]
    min_ap: list[int | None] = [None] * k
    has_rev = True

    for rule in rules:
        c = int(rule["color"])
        if not (0 <= c < k):
            continue
        distinct = bool(rule.get("distinct", False))
        eq = rule.get("eq")
        if eq and len(eq) == 3:
            a, b, cc = int(eq[0]), int(eq[1]), int(eq[2])
            if a > 0 and b > 0 and cc > 0:
                g = math.gcd(math.gcd(a, b), cc)
                a //= g
                b //= g
                cc //= g
                if a > b:
                    a, b = b, a
                if a + b != cc:
                    has_rev = False
                if a + b == cc and not distinct:
                    banned[c] = True
                elif a == 1 and b == 1 and cc == 2 and distinct:
                    if min_ap[c] is None or 3 < min_ap[c]:
                        min_ap[c] = 3
                else:
                    eq_rules[c].add((a, b, cc, distinct))
        ap_len = rule.get("ap_len")
        if ap_len is not None and int(ap_len) >= 3:
            length = int(ap_len)
            if min_ap[c] is None or length < min_ap[c]:
                min_ap[c] = length

    sigs: list[tuple[Any, ...]] = [
        ("BANNED",) if banned[c] else (tuple(sorted(eq_rules[c])), min_ap[c])
        for c in range(k)
    ]

    sig_constraints: dict[
        tuple[Any, ...],
        tuple[list[tuple[int, int]], list[tuple[int, int, int]], list[tuple[int, ...]]],
    ] = {}
    eq_cache: dict[
        tuple[int, int, int, bool],
        tuple[set[tuple[int, int]], set[tuple[int, int, int]]],
    ] = {}
    ap_cache: dict[int, list[tuple[int, ...]]] = {}

    for sig in sigs:
        if sig == ("BANNED",) or sig in sig_constraints:
            continue
        eq_list, ap_l = sig
        bins: set[tuple[int, int]] = set()
        terns: set[tuple[int, int, int]] = set()
        for key in eq_list:
            if key not in eq_cache:
                eq_cache[key] = _gen_eq_tuples(n, *key)
            b_set, t_set = eq_cache[key]
            bins.update(b_set)
            terns.update(t_set)
        aps: list[tuple[int, ...]] = []
        if ap_l is not None:
            if ap_l not in ap_cache:
                ap_cache[ap_l] = _gen_ap_tuples(n, ap_l)
            if ap_l == 3:
                terns.update(ap_cache[3])
            elif bins:
                for tup in ap_cache[ap_l]:
                    lt = len(tup)
                    if not any(
                        (tup[i], tup[j]) in bins
                        for i in range(lt)
                        for j in range(i + 1, lt)
                    ):
                        aps.append(tup)
            else:
                aps = ap_cache[ap_l]
        if bins:
            terns = {
                t
                for t in terns
                if (t[0], t[1]) not in bins
                and (t[0], t[2]) not in bins
                and (t[1], t[2]) not in bins
            }
        sig_constraints[sig] = (sorted(bins), sorted(terns), aps)

    clauses: list[list[int]] = []
    if k == 1:
        next_var = n + 1
        for x in range(1, n + 1):
            clauses.append([x])
        if banned[0]:
            for x in range(1, n + 1):
                clauses.append([-x])
        else:
            bins_0, terns_0, aps_0 = sig_constraints[sigs[0]]
            for u, v in bins_0:
                clauses.append([-u, -v])
            for u, v, w in terns_0:
                clauses.append([-u, -v, -w])
            for tup in aps_0:
                clauses.append([-t for t in tup])
        return next_var - 1, clauses, {"N": n, "k": 1}

    if k == 2:
        next_var = n + 1
        for c in (0, 1):
            sign = 1 if c == 0 else -1
            if banned[c]:
                for x in range(1, n + 1):
                    clauses.append([sign * x])
            else:
                bins_c, terns_c, aps_c = sig_constraints[sigs[c]]
                for u, v in bins_c:
                    clauses.append([sign * u, sign * v])
                for u, v, w in terns_c:
                    clauses.append([sign * u, sign * v, sign * w])
                for tup in aps_c:
                    clauses.append([sign * t for t in tup])
    else:
        next_var = n * k + 1
        for c in range(k):
            if banned[c]:
                for x in range(1, n + 1):
                    clauses.append([-((x - 1) * k + c + 1)])
        for x in range(1, n + 1):
            base = (x - 1) * k + 1
            lits = [base + c for c in range(k)]
            clauses.append(lits)
            next_var = _add_amo(clauses, lits, next_var)
        for c in range(k):
            if banned[c]:
                continue
            bins_c, terns_c, aps_c = sig_constraints[sigs[c]]
            for u, v in bins_c:
                clauses.append([-((u - 1) * k + c + 1), -((v - 1) * k + c + 1)])
            for u, v, w in terns_c:
                clauses.append([
                    -((u - 1) * k + c + 1),
                    -((v - 1) * k + c + 1),
                    -((w - 1) * k + c + 1),
                ])
            for tup in aps_c:
                clauses.append([-((t - 1) * k + c + 1) for t in tup])

    if has_rev:
        if n % 2 == 1:
            mid = (n + 1) // 2
            pairs = [(mid - d, mid + d) for d in range(1, mid)]
            anchors = [mid]
        else:
            mid = n // 2
            pairs = [(mid - d, mid + 1 + d) for d in range(mid)]
            anchors = []
        for lx, rx in pairs:
            anchors.append(lx)
            anchors.append(rx)
    else:
        deg = [0] * (n + 1)
        for c in range(k):
            if banned[c]:
                continue
            bins_c, terns_c, aps_c = sig_constraints[sigs[c]]
            for u, v in bins_c:
                deg[u] += 1
                deg[v] += 1
            for u, v, w in terns_c:
                deg[u] += 1
                deg[v] += 1
                deg[w] += 1
            for tup in aps_c:
                for t in tup:
                    deg[t] += 1
        anchors = sorted(range(1, n + 1), key=lambda x: (-deg[x], x))
        pairs = []

    groups: dict[tuple[Any, ...], list[int]] = {}
    for c in range(k):
        if not banned[c]:
            groups.setdefault(sigs[c], []).append(c)

    for group in groups.values():
        if len(group) < 2:
            continue
        if k == 2:
            clauses.append([-anchors[0]])
        else:
            next_var = _add_color_sym_break(
                clauses, group, anchors, k, len(group) == k, next_var
            )

    if has_rev and pairs:
        next_var = _add_rev_lex_break(clauses, pairs, k, next_var)

    if not clauses:
        clauses.append([-1])

    return next_var - 1, clauses, {"N": n, "k": k}


def decode(
    model_lits: list[int], instance: dict[str, Any], meta: dict[str, Any]
) -> dict[str, list[int]]:
    n = int(instance["N"])
    k = int(instance["k"])
    if n <= 0:
        return {"coloring": []}
    if k == 1:
        return {"coloring": [0] * n}
    pos = {lit for lit in model_lits if lit > 0}
    if k == 2:
        return {"coloring": [1 if x in pos else 0 for x in range(1, n + 1)]}
    coloring = [0] * n
    for x in range(n):
        base = x * k + 1
        for c in range(k):
            if (base + c) in pos:
                coloring[x] = c
                break
    return {"coloring": coloring}
