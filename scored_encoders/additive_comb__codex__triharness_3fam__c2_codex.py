from itertools import permutations
from math import gcd


def _profile(rules, n):
    equations = set()
    ratios = set()
    ap_len = 0
    for rule in rules:
        length = rule["ap_len"]
        if 3 <= length <= n and (ap_len == 0 or length < ap_len):
            ap_len = length

        a, b, c = rule["eq"]
        if min(a, b, c) <= 0:
            continue
        if not rule["distinct"]:
            if a + b == c:
                return None
            for u, v in ((c, a + b), (b, c - a), (a, c - b)):
                if v > 0:
                    divisor = gcd(u, v)
                    small, large = sorted((u // divisor, v // divisor))
                    if large <= n:
                        ratios.add((small, large))
        if n >= 3 and c <= (a + b) * n and a + b <= c * n:
            divisor = gcd(gcd(a, b), c)
            equations.add((min(a, b) // divisor, max(a, b) // divisor,
                           c // divisor))

    if ap_len == 3:
        equations.add((1, 1, 2))
        ap_len = 0
    # An AP of length c+1 contains the triple at offsets 0, b, c.
    if ap_len and any(a + b == c and c < ap_len for a, b, c in equations):
        ap_len = 0
    return tuple(sorted(equations)), tuple(sorted(ratios)), ap_len


def _groups(rules, n, k):
    by_color = {}
    for rule in rules:
        by_color.setdefault(rule["color"], []).append(rule)

    groups = {}
    missing = min(n, k - len(by_color))
    if missing:
        unrestricted = []
        color = 0
        while len(unrestricted) < missing:
            if color not in by_color:
                unrestricted.append(color)
            color += 1
        groups[((), (), 0)] = unrestricted

    for color in sorted(by_color):
        profile = _profile(by_color[color], n)
        if profile is not None:
            groups.setdefault(profile, []).append(color)

    if not groups:
        groups[None] = list(range(min(n, k)))

    # At most n members of any interchangeable class can be used.
    return [(profile, sorted(colors)[:n]) for profile, colors in groups.items()]


def _triples(n, equations):
    patterns = []
    for a, b, c in equations:
        for p, q, r in sorted(set(permutations((a, b, -c)))):
            # Substitute x=t, y=t+u, z=t+u+v with t, u, v positive.
            coefficients = (p + q + r, q + r, r)
            if min(coefficients) >= 0 or max(coefficients) <= 0:
                continue
            if q < 0:
                p, q, r = -p, -q, -r
            divisor = gcd(p, q)
            if divisor > n:
                continue
            step = q // divisor
            inverse = -r * pow(p // divisor, -1, step) % step if step > 1 else 0
            patterns.append((p, q, -r, p + q, divisor, step, inverse))

    if not patterns:
        return
    deduplicate = len(patterns) > 1
    for z in range(3, n + 1):
        seen = set() if deduplicate else None
        for p, q, c, total, divisor, step, inverse in patterns:
            if z % divisor:
                continue
            rhs = c * z
            lower, upper = 1, z - 2

            # Bound x so that y=(rhs-p*x)/q satisfies x+1 <= y <= z-1.
            bound = rhs - q * (z - 1)
            if p > 0:
                lower = max(lower, -(-bound // p))
            else:
                upper = min(upper, bound // p)
            bound = rhs - q
            if total > 0:
                upper = min(upper, bound // total)
            elif total < 0:
                lower = max(lower, -(-bound // total))
            elif bound < 0:
                continue
            if lower > upper:
                continue

            first = lower + (inverse * (z // divisor) - lower) % step
            for x in range(first, upper + 1, step):
                y = (rhs - p * x) // q
                if seen is not None:
                    pair = (x, y)
                    if pair in seen:
                        continue
                    seen.add(pair)
                yield x, y, z


def _forbid(profile, slots, rows, clauses):
    if profile is None:
        clauses.extend([-row[slot]] for row in rows[1:] for slot in slots)
        return

    equations, ratios, length = profile
    n = len(rows) - 1
    edges = set()
    for a, b in ratios:
        for scale in range(1, n // b + 1):
            x, y = a * scale, b * scale
            edges.add((x, y))
            left, right = rows[x], rows[y]
            clauses.extend([-left[slot], -right[slot]] for slot in slots)

    for x, y, z in _triples(n, equations):
        if edges and ((x, y) in edges or (x, z) in edges or (y, z) in edges):
            continue
        first, middle, last = rows[x], rows[y], rows[z]
        clauses.extend([-first[slot], -middle[slot], -last[slot]]
                       for slot in slots)

    if length:
        span = length - 1
        for end in range(length, n + 1):
            for step in range(1, (end - 1) // span + 1):
                members = rows[end - span * step:end + 1:step]
                clauses.extend([-row[slot] for row in members] for slot in slots)


def _reflect(rows, clauses, new_var):
    # Compare mirrored prefixes of the adjacent-color equality sequence.
    # These comparisons survive any relabeling of interchangeable colors.
    n = len(rows) - 1
    count = min(6, (n - 1) // 2)
    prefix = []

    def equal(left, right):
        same = new_var()
        for a, b in zip(left, right):
            clauses.append([-a, -b, same])
            clauses.append([-same, -a, b])
        return same

    for x in range(1, count + 1):
        left = equal(rows[x], rows[x + 1])
        right = equal(rows[n - x], rows[n - x + 1])
        clauses.append(prefix + [left, -right])
        if x < count:
            tied = new_var()
            clauses.append(prefix + [-left, -right, tied])
            clauses.append(prefix + [left, right, tied])
            prefix = [-tied]


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n, k = instance["N"], instance["k"]
    if n <= 0:
        return 0, [], {"colors": []}
    if k <= 0:
        return 1, [[1], [-1]], {"colors": []}

    groups = _groups(instance["rules"], n, k)
    colors = [color for _, members in groups for color in members]
    width = len(colors)
    clauses = []
    nvars = n if width == 2 else n * width

    def new_var():
        nonlocal nvars
        nvars += 1
        return nvars

    if width == 2:
        rows = [[]] + [[x, -x] for x in range(1, n + 1)]
    else:
        rows = [[]]
        for base in range(0, n * width, width):
            row = list(range(base + 1, base + width + 1))
            rows.append(row)
            clauses.append(row)
            if width <= 6:
                clauses.extend([-a, -b] for i, a in enumerate(row)
                               for b in row[i + 1:])
            else:
                previous = 0
                for lit in row[:-1]:
                    current = new_var()
                    clauses.append([-lit, current])
                    if previous:
                        clauses.append([-previous, current])
                        clauses.append([-lit, -previous])
                    previous = current
                clauses.append([-row[-1], -previous])

    offset = 0
    for _, members in groups:
        for rank in range(1, len(members)):
            slot = offset + rank
            for x in range(1, rank + 1):
                clauses.append([-rows[x][slot]])
            if rank == 1 and len(groups) == 1:
                continue

            # A color can appear only after its predecessor has appeared.
            seen = rows[rank][slot - 1]
            for x in range(rank + 1, n + 1):
                row = rows[x]
                clauses.append([-row[slot], seen])
                if x < n:
                    earlier = row[slot - 1]
                    current = new_var()
                    clauses.extend(([-seen, current], [-earlier, current],
                                    [-current, seen, earlier]))
                    seen = current
        offset += len(members)

    if width > 1 and all(
        profile is not None and not profile[1]
        and all(a + b == c for a, b, c in profile[0])
        for profile, _ in groups
    ):
        _reflect(rows, clauses, new_var)

    offset = 0
    for profile, members in groups:
        end = offset + len(members)
        _forbid(profile, range(offset, end), rows, clauses)
        offset = end

    return nvars, clauses, {"colors": colors}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    n = instance["N"]
    if n <= 0:
        return {"coloring": []}

    colors = meta["colors"]
    width = len(colors)
    if width == 1:
        return {"coloring": [colors[0]] * n}

    positive = {lit for lit in model_lits if lit > 0}
    if width == 2:
        return {"coloring": [colors[x not in positive] for x in range(1, n + 1)]}

    return {"coloring": [
        next(color for slot, color in enumerate(colors, 1)
             if base + slot in positive)
        for base in range(0, n * width, width)
    ]}
