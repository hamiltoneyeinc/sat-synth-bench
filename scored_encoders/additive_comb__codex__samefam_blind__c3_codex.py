from __future__ import annotations

from math import gcd


def _profiles(n, k, rules):
    lengths = [n + 1] * k
    equations = [set() for _ in range(k)]
    ratios = [set() for _ in range(k)]
    disabled = set()

    for rule in rules:
        color = rule["color"]
        if color in disabled:
            continue
        length = rule["ap_len"]
        if length >= 3:
            lengths[color] = min(lengths[color], length)

        a, b, c = rule["eq"]
        if min(a, b, c) <= 0:
            continue
        divisor = gcd(gcd(a, b), c)
        a, b = sorted((a // divisor, b // divisor))
        c //= divisor

        if a + b == c:
            if not rule["distinct"]:
                disabled.add(color)
                continue
            if c == 2:
                lengths[color] = min(lengths[color], 3)
                continue
            if c >= n:
                continue
        elif not rule["distinct"]:
            # Repeated coordinates give proportional pairs.
            for p, q in ((a + b, c), (c - a, b), (c - b, a)):
                if p > 0:
                    divisor = gcd(p, q)
                    lo, hi = sorted((p // divisor, q // divisor))
                    if hi <= n:
                        ratios[color].add((lo, hi))

        if n >= 3 and 2 * a + b <= c * n and c <= a * (n - 1) + b * n:
            equations[color].add((a, b, c))

    groups = {}
    for color in range(k):
        if color in disabled:
            continue
        length = lengths[color]
        eqs = tuple(sorted(equations[color]))
        # When a+b=c, AP indices 0, c, b satisfy the equation.
        if any(a + b == c and c < length for a, b, c in eqs):
            length = n + 1
        profile = (length, eqs, tuple(sorted(ratios[color])))
        group = groups.setdefault(profile, [])
        if len(group) < n:
            group.append(color)

    # Keep the domain and singleton bans explicit if every color is disabled.
    return groups or {(1, (), ()): list(range(k))}


def _equation_edges(n, a, b, c):
    z_step = gcd(a, b)
    a //= z_step
    b //= z_step
    inverse = pow(a, -1, b) if b > 1 else 0
    first = (2 * a + b + c - 1) // c
    last = min(n // z_step, (a * (n - 1) + b * n) // c)

    for t in range(first, last + 1):
        z = t * z_step
        rhs = c * t
        lo = max(1, (rhs - b * n + a - 1) // a)
        hi = min(n, (rhs - b) // a)
        if a == b:
            hi = min(hi, (rhs - 1) // 2)
        for x in range(lo + (inverse * rhs - lo) % b, hi + 1, b):
            y = (rhs - a * x) // b
            if x != y and x != z and y != z:
                yield tuple(sorted((x, y, z)))


def _has_pair(x, y, z, pairs):
    return (x, y) in pairs or (x, z) in pairs or (y, z) in pairs


def _progressions(n, length, columns, pairs, clauses, conjoin):
    max_step = (n - 1) // (length - 1)
    if length < 16:
        for step in range(1, max_step + 1):
            for start in range(1, n - (length - 1) * step + 1):
                points = range(start, start + length * step, step)
                if length == 3 and pairs and _has_pair(*points, pairs):
                    continue
                clauses.extend([col[x] for x in points] for col in columns)
        return

    # Along each residue class, consecutive windows share block prefixes
    # and suffixes. Use direct clauses for batches with little overlap.
    for step in range(1, max_step + 1):
        max_start = n - (length - 1) * step
        for first in range(1, min(step, max_start) + 1):
            line = range(first, n + 1, step)
            windows = len(line) - length + 1
            for offset in range(0, windows, length):
                count = min(length, windows - offset)
                if count < 8:
                    for start in range(offset, offset + count):
                        points = line[start:start + length]
                        clauses.extend([col[x] for x in points] for col in columns)
                    continue

                cut = offset + length
                for col in columns:
                    prefixes = [col[line[cut]]]
                    for x in line[cut + 1:cut + count - 1]:
                        prefixes.append(conjoin(prefixes[-1], col[x]))

                    suffix = col[line[cut - 1]]
                    for start in range(cut - 1, offset, -1):
                        shift = start - offset
                        if shift < count:
                            clauses.append([suffix, prefixes[shift - 1]])
                        if start > offset + 1:
                            suffix = conjoin(col[line[start - 1]], suffix)
                    clauses.append([col[line[offset]], suffix])


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n, k = instance["N"], instance["k"]
    if k <= 0:
        return 1, [[1], [-1]], {"colors": []}
    if n <= 0:
        return 0, [], {"colors": []}

    groups = _profiles(n, k, instance["rules"])
    colors = sorted(color for group in groups.values() for color in group)
    width = len(colors)
    clauses = []

    # Columns store the negated membership literals, indexed by point.
    if width == 2:
        nvars = n
        columns = [(0, *range(-1, -n - 1, -1)), (0, *range(1, n + 1))]
    else:
        nvars = n * width
        columns = [(0, *range(-j - 1, -nvars - 1, -width)) for j in range(width)]
    by_color = dict(zip(colors, columns))

    def conjoin(left, right):
        # Both inputs and the result are negated. Forward implication
        # suffices because every use of the result is in a prohibition.
        nonlocal nvars
        nvars += 1
        clauses.append([left, right, nvars])
        return -nvars

    if width != 2:
        for x in range(1, n + 1):
            row = [col[x] for col in columns]
            clauses.append([-literal for literal in row])
            if width <= 5:
                for j, left in enumerate(row):
                    clauses.extend([left, right] for right in row[j + 1:])
            else:
                previous = 0
                for literal in row[:-1]:
                    nvars += 1
                    clauses.append([literal, nvars])
                    if previous:
                        clauses.extend(([-previous, nvars], [literal, -previous]))
                    previous = nvars
                clauses.append([row[-1], -previous])

    for (length, equations, ratios), group in groups.items():
        group_columns = [by_color[color] for color in group]
        if length == 1:
            clauses.extend([col[x]] for col in group_columns for x in range(1, n + 1))
            continue

        pairs = {
            (scale * lo, scale * hi)
            for lo, hi in ratios
            for scale in range(1, n // hi + 1)
        }
        for x, y in sorted(pairs):
            clauses.extend([col[x], col[y]] for col in group_columns)

        # With one equation and a fixed role for z, each set is generated once.
        may_repeat = len(equations) > 1 or any(
            c > a and c != a + b for a, b, c in equations
        )
        seen_edges = set() if may_repeat else None
        for a, b, c in equations:
            for edge in _equation_edges(n, a, b, c):
                x, y, z = edge
                if length == 3 and x + z == 2 * y:
                    continue
                if pairs and _has_pair(x, y, z, pairs):
                    continue
                if seen_edges is not None:
                    if edge in seen_edges:
                        continue
                    seen_edges.add(edge)
                clauses.extend([col[x], col[y], col[z]] for col in group_columns)

        if length <= n:
            _progressions(n, length, group_columns, pairs, clauses, conjoin)

        # Interchangeable colors first appear in increasing order.
        for rank, (earlier, later) in enumerate(zip(group_columns, group_columns[1:])):
            if rank == 0 and len(group) == width:
                clauses.append([-earlier[1]])
                continue
            first = rank + 1
            clauses.extend([later[x]] for x in range(1, first + 1))
            seen = -earlier[first]
            for x in range(first + 1, n + 1):
                clauses.append([later[x], seen])
                if x < n:
                    nvars += 1
                    clauses.extend((
                        [-seen, nvars],
                        [earlier[x], nvars],
                        [-nvars, seen, -earlier[x]],
                    ))
                    seen = nvars

    if 1 < width <= 5 and all(
        length != 1 and not ratios and all(a + b == c for a, b, c in equations)
        for length, equations, ratios in groups
    ):
        # The lexicographic minimum over color permutations and reflection
        # satisfies both symmetry rules.
        guard = []
        for x in range(1, n // 2 + 1):
            y = n + 1 - x
            left = [col[x] for col in columns]
            right = [col[y] for col in columns]
            for i in range(1, width):
                clauses.extend(guard + [left[i], right[j]] for j in range(i))
            if x < n // 2:
                nvars += 1
                clauses.extend(guard + [a, b, nvars] for a, b in zip(left, right))
                guard = [-nvars]

    return nvars, clauses, {"colors": colors}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    n = instance["N"]
    colors = meta["colors"]
    width = len(colors)
    if n <= 0:
        return {"coloring": []}
    if width == 1:
        return {"coloring": colors * n}

    positive = {literal for literal in model_lits if literal > 0}
    if width == 2:
        return {"coloring": [colors[0 if x in positive else 1] for x in range(1, n + 1)]}
    return {
        "coloring": [
            next(color for j, color in enumerate(colors, 1) if base + j in positive)
            for base in range(0, n * width, width)
        ]
    }
