from itertools import combinations
from math import gcd


def _signature(rules, n):
    ap = 0
    equations = {}
    for rule in rules:
        length = rule["ap_len"]
        if 3 <= length <= n:
            ap = min(ap or length, length)

        a, b, c = rule["eq"]
        if min(a, b, c) <= 0:
            continue
        g = gcd(gcd(a, b), c)
        a, b, c = a // g, b // g, c // g
        if a > b:
            a, b = b, a
        distinct = rule["distinct"]
        if a + b == c:
            if not distinct:
                return (1, ())  # Every vertex gives a forbidden singleton.
            if c >= n:
                continue
            if a == b:
                ap = 3
                continue
        elif a + b > c * n or c > (a + b) * n:
            continue

        key = (a, b, c)
        equations[key] = equations.get(key, True) and distinct

    # A translated equation of span c occurs in every AP of length > c.
    if ap and any(a + b == c < ap for a, b, c in equations):
        ap = 0
    return ap, tuple((*key, equations[key]) for key in sorted(equations))


def _triples(n, a, b, c):
    if a + b == c:
        for step in range(1, (n - 1) // c + 1):
            span = c * step
            for first in range(1, n - span + 1):
                yield first, first + a * step, first + span
                if a != b:
                    yield first, first + b * step, first + span
        return

    # With gcd(a,b,c) = 1, divisibility forces x to be a multiple of g.
    # For x = g*u, the possible y occupy one residue class modulo m.
    g = gcd(b, c)
    m = c // g
    residue = (-a * pow(b // g, -1, m)) % m if m > 1 else 0
    first_x = max(1, (c - b * n + a - 1) // a)
    last_x = min(n, (c * n - b) // a)
    c_times_n = c * n
    for u in range((first_x + g - 1) // g, last_x // g + 1):
        x = g * u
        ax = a * x
        lo = max(x + 1 if a == b else 1, (c - ax + b - 1) // b)
        hi = min(n, (c_times_n - ax) // b)
        for y in range(lo + (residue * u - lo) % m, hi + 1, m):
            z = (ax + b * y) // c
            if x != y and x != z and y != z:
                yield tuple(sorted((x, y, z)))


def _edges(n, signature):
    ap, equations = signature
    if ap == 1:
        return ((x,) for x in range(1, n + 1))
    return _nonunit_edges(n, ap, equations)


def _nonunit_edges(n, ap, equations):
    pairs = set()
    for a, b, c, distinct in equations:
        if distinct:
            continue
        for p, q in ((a + b, c), (a, c - b), (b, c - a)):
            if q <= 0:
                continue
            g = gcd(p, q)
            lo, hi = sorted((p // g, q // g))
            for t in range(1, n // hi + 1):
                pairs.add((lo * t, hi * t))
    yield from sorted(pairs)

    # Equal input coefficients determine a unique output within a triple.
    # Translated equations determine the output from the ordered endpoints.
    dedup = len(equations) > 1 or any(
        a != b and a + b != c for a, b, c, _ in equations
    )
    seen = set() if dedup else None
    for a, b, c, _ in equations:
        for edge in _triples(n, a, b, c):
            x, y, z = edge
            if ap == 3 and x + z == 2 * y:
                continue
            if pairs and ((x, y) in pairs or (x, z) in pairs or (y, z) in pairs):
                continue
            if seen is not None:
                if edge in seen:
                    continue
                seen.add(edge)
            yield edge

    if ap:
        for step in range(1, (n - 1) // (ap - 1) + 1):
            span = (ap - 1) * step
            for start in range(1, n - span + 1):
                yield range(start, start + span + 1, step)


def _one_hot(n, negative, clauses):
    width = len(negative)
    last = n * width
    for x in range(1, n + 1):
        row = [color[x] for color in negative]
        clauses.append([-lit for lit in row])
        if width <= 8:
            clauses.extend([a, b] for a, b in combinations(row, 2))
        else:
            last += 1
            clauses.append([row[0], last])
            for lit in row[1:-1]:
                previous = last
                last += 1
                clauses.extend(([lit, last], [-previous, last], [lit, -previous]))
            clauses.append([row[-1], -last])
    return last


def _precedence(rows, order, all_colors, clauses, last):
    if len(rows) < 2:
        return last
    first_rank = 1
    if all_colors:
        clauses.append([-rows[0][order[0]]])
        first_rank = 2

    # Color j requires a strictly earlier occurrence of color j-1.
    for rank in range(first_rank, len(rows)):
        earlier, later = rows[rank - 1], rows[rank]
        clauses.extend([later[x]] for x in order[:rank])
        seen = -earlier[order[rank - 1]]
        for i in range(rank, len(order)):
            x = order[i]
            clauses.append([later[x], seen])
            if i + 1 < len(order):
                here = -earlier[x]
                last += 1
                clauses.extend(([-last, seen, here], [-seen, last], [-here, last]))
                seen = last
    return last


def _reflection(negative, pairs, clauses, last):
    # Compare the coloring to its reflection in the same order used for
    # color precedence. The least coloring in the joint orbit satisfies both.
    prefix = []
    for i, (x, y) in enumerate(pairs):
        left = [row[x] for row in negative]
        right = [row[y] for row in negative]
        for rank, lit in enumerate(left):
            clauses.extend(prefix + [lit, other] for other in right[:rank])
        if i + 1 < len(pairs):
            last += 1
            if prefix:
                clauses.append([-last, -prefix[0]])
            for a, b in zip(left, right):
                clauses.append(prefix + [a, b, last])
                clauses.append([-last, a, -b])
            prefix = [-last]
    return last


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n, k = instance["N"], instance["k"]
    if k <= 0:
        return 1, [[1], [-1]], {"colors": []}
    if n <= 0:
        return 0, [], {"colors": []}

    by_color = {}
    for rule in instance["rules"]:
        color = rule["color"]
        if 0 <= color < k:
            by_color.setdefault(color, []).append(rule)

    # At most n representatives of any interchangeable group can be used.
    groups = {}
    for color, rules in sorted(by_color.items()):
        members = groups.setdefault(_signature(rules, n), [])
        if len(members) < n:
            members.append(color)
    if len(by_color) < k:
        members = groups.setdefault((0, ()), [])
        for color in range(k):
            if len(members) == n:
                break
            if color not in by_color:
                members.append(color)

    forbidden = groups.pop((1, ()), [])
    if not groups:
        groups[(1, ())] = forbidden

    jobs = sorted(
        ((signature, sorted(members)) for signature, members in groups.items()),
        key=lambda job: job[1][0],
    )
    colors = [color for _, members in jobs for color in members]
    width = len(colors)
    clauses = []
    if width == 2:
        negative = [[0] + list(range(-1, -n - 1, -1)), list(range(n + 1))]
        last = n
    else:
        negative = [
            [0] + list(range(-j - 1, -n * width - 1, -width))
            for j in range(width)
        ]
        last = _one_hot(n, negative, clauses)

    reflect = (
        1 < width <= 8
        and any(ap or equations for (ap, equations), _ in jobs)
        and all(a + b == c for (_, equations), _ in jobs for a, b, c, _ in equations)
    )
    if reflect:
        pairs = [(x, n + 1 - x) for x in range(n // 2, 0, -1)]
        order = [(n + 1) // 2] if n % 2 else []
        order.extend(x for pair in pairs for x in pair)
    else:
        order = list(range(1, n + 1))

    offset = 0
    for signature, members in jobs:
        end = offset + len(members)
        rows = negative[offset:end]
        for edge in _edges(n, signature):
            for row in rows:
                clauses.append([row[x] for x in edge])
        last = _precedence(rows, order, len(rows) == width, clauses, last)
        offset = end

    if reflect:
        last = _reflection(negative, pairs, clauses, last)
    return last, clauses, {"colors": colors}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    n = instance["N"]
    if n <= 0:
        return {"coloring": []}

    colors = meta["colors"]
    width = len(colors)
    if width == 1:
        return {"coloring": [colors[0]] * n}
    if width == 2:
        coloring = [colors[1]] * n
        for lit in model_lits:
            if 0 < lit <= n:
                coloring[lit - 1] = colors[0]
    else:
        coloring = [colors[0]] * n
        for lit in model_lits:
            if 0 < lit <= n * width:
                vertex, rank = divmod(lit - 1, width)
                coloring[vertex] = colors[rank]
    return {"coloring": coloring}
