from itertools import combinations
from math import gcd, isqrt


def _profiles(n, k, rules):
    equations_by_color = {}
    ap_by_color = {}
    for rule in rules:
        color = rule["color"]
        a, b, c = rule["eq"]
        if min(a, b, c) > 0 and a + b <= c * n and c <= (a + b) * n:
            divisor = gcd(a, b, c)
            a, b = sorted((a // divisor, b // divisor))
            equation = (a, b, c // divisor)
            equations = equations_by_color.setdefault(color, {})
            equations[equation] = equations.get(equation, True) and rule["distinct"]

        length = rule["ap_len"]
        if 3 <= length <= n:
            ap_by_color[color] = min(length, ap_by_color.get(color, length))

    profiles = {}
    for color in range(k):
        equations = equations_by_color.get(color, {})
        length = ap_by_color.get(color, 0)
        blocked = any(a + b == c and not distinct
                      for (a, b, c), distinct in equations.items())
        if blocked:
            profile = ((), 0, True)
        else:
            if length == 3:
                equations.setdefault((1, 1, 2), True)
                length = 0
            # A progression of length greater than c contains offsets 0, b, c.
            if length and any(a + b == c < length for a, b, c in equations):
                length = 0
            active = tuple(sorted(
                (a, b, c, distinct)
                for (a, b, c), distinct in equations.items()
                if a + b != c or c < n
            ))
            profile = (active, length, False)

        group = profiles.setdefault(profile, [])
        if len(group) < n:
            group.append(color)
    return profiles


def _triples(n, a, b, c):
    if a + b == c:
        for step in range(1, (n - 1) // c + 1):
            span = c * step
            first_offset, second_offset = a * step, b * step
            for x in range(n - span):
                yield x, x + first_offset, x + span
                if a != b:
                    yield x, x + second_offset, x + span
        return

    x_max = min(n, (c * n - b) // a)
    y_max = min(n, (c * n - a) // b)
    if a == b:
        x_max = min(n - 1, (c * n - b) // (a + b))
    elif y_max // gcd(a, c) < x_max // gcd(b, c):
        a, b = b, a
        x_max = y_max

    divisor = gcd(b, c)
    period = c // divisor
    z_step = b // divisor
    # For x = divisor * index, solve the resulting congruence for y.
    shift = -a * pow(z_step, -1, period) if period > 1 else 0
    for index, x in enumerate(range(divisor, x_max + 1, divisor), 1):
        low = x + 1 if a == b else 1
        high = min(n, (c * n - a * x) // b)
        first = low + (shift * index - low) % period
        z = (a * x + b * first) // c
        for y in range(first, high + 1, period):
            if x < y < z:
                yield x - 1, y - 1, z - 1
            elif x != y and x != z and y != z:
                yield tuple(sorted((x - 1, y - 1, z - 1)))
            z += z_step


def _equation_clauses(n, equations, rows, clauses):
    ratios = set()
    for a, b, c, distinct in equations:
        if not distinct:
            for p, q in ((a + b, c), (c - a, b), (c - b, a)):
                if p > 0:
                    divisor = gcd(p, q)
                    ratios.add((min(p, q) // divisor, max(p, q) // divisor))

    pairs = set()
    for low, high in sorted(ratios):
        for scale in range(1, n // high + 1):
            x, y = low * scale - 1, high * scale - 1
            pairs.add((x, y))
            clauses.extend([row[x], row[y]] for row in rows)

    deduplicate = len(equations) > 1 or any(
        a != b and a + b != c for a, b, c, _ in equations
    )
    seen = set() if deduplicate else None
    for a, b, c, _ in equations:
        for triple in _triples(n, a, b, c):
            x, y, z = triple
            if pairs and ((x, y) in pairs or (x, z) in pairs or (y, z) in pairs):
                continue
            if seen is not None:
                if triple in seen:
                    continue
                seen.add(triple)
            clauses.extend([row[x], row[y], row[z]] for row in rows)


def _progressions(row, length, clauses, new_var):
    n = len(row)
    for step in range(1, (n - 1) // (length - 1) + 1):
        starts = n - (length - 1) * step
        if length < 16 or starts <= 7 * step:
            clauses.extend(row[start:start + length * step:step]
                           for start in range(starts))
            continue

        for residue in range(min(step, starts)):
            chain = row[residue::step]
            for start in range(0, len(chain) - length + 1, length):
                boundary = start + length
                crossings = min(length - 1, len(chain) - boundary)
                if crossings < 7:
                    clauses.extend(chain[i:i + length]
                                   for i in range(start, start + crossings + 1))
                    continue

                # Each shared auxiliary is forced when its entire segment has the color.
                suffixes = [chain[boundary - 1]]
                for i in range(boundary - 2, start, -1):
                    var = new_var()
                    clauses.append([chain[i], suffixes[-1], var])
                    suffixes.append(-var)
                clauses.append([chain[start], suffixes[-1]])

                prefix = chain[boundary]
                for offset in range(1, crossings + 1):
                    if offset > 1:
                        var = new_var()
                        clauses.append([prefix, chain[boundary + offset - 1], var])
                        prefix = -var
                    clauses.append([suffixes[length - offset - 1], prefix])


def _precedence(rows, count, clauses, new_var):
    n = len(rows[0])
    for rank in range(1, len(rows)):
        row = rows[rank]
        clauses.extend([lit] for lit in row[:rank])
        if rank == 1 and len(rows) == count:
            continue

        previous = rows[rank - 1]
        seen = -previous[rank - 1]
        for x in range(rank, n):
            clauses.append([row[x], seen])
            if x + 1 < n:
                var = new_var()
                clauses.append([-var, seen, -previous[x]])
                clauses.append([-seen, var])
                clauses.append([previous[x], var])
                seen = var


def _reflection(n, swap, clauses, new_var):
    # Compare a prefix with its image. A positive point literal denotes color 0.
    sign = -1 if swap else 1
    equal = 0
    comparisons = min(n // 2, 12)
    for x in range(comparisons):
        left, right = x + 1, sign * (n - x)
        guard = [-equal] if equal else []
        clauses.append(guard + [left, -right])
        if x + 1 < comparisons:
            equal = new_var()
            clauses.append(guard + [-left, -right, equal])
            clauses.append(guard + [left, right, equal])


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n, k = instance["N"], instance["k"]
    if k <= 0:
        return 1, [[1], [-1]], {"colors": []}
    if n <= 0:
        return 0, [], {"colors": []}

    profiles = _profiles(n, k, instance["rules"])
    colors = [color for group in profiles.values() for color in group]
    count = len(colors)
    clauses = []
    nvars = n if count == 2 else n * count

    def new_var():
        nonlocal nvars
        nvars += 1
        return nvars

    # Each row holds the literals that exclude its color at each point.
    if count == 2:
        blockers = [list(range(-1, -n - 1, -1)), list(range(1, n + 1))]
    else:
        blockers = [
            list(range(-color - 1, -nvars - 1, -count))
            for color in range(count)
        ]
        width = isqrt(count - 1) + 1
        height = (count + width - 1) // width
        for x in range(n):
            at_point = [row[x] for row in blockers]
            clauses.append([-lit for lit in at_point])
            if count <= 7:
                clauses.extend([a, b] for a, b in combinations(at_point, 2))
            else:
                horizontal = [new_var() for _ in range(height)]
                vertical = [new_var() for _ in range(width)]
                for color, lit in enumerate(at_point):
                    i, j = divmod(color, width)
                    clauses.append([lit, horizontal[i]])
                    clauses.append([lit, vertical[j]])
                for selectors in (horizontal, vertical):
                    clauses.extend([-a, -b] for a, b in combinations(selectors, 2))

    offset = 0
    reflection = True
    for (equations, length, blocked), group in profiles.items():
        rows = blockers[offset:offset + len(group)]
        offset += len(group)
        _precedence(rows, count, clauses, new_var)
        if blocked:
            clauses.extend([lit] for row in rows for lit in row)
            continue

        _equation_clauses(n, equations, rows, clauses)
        if length:
            for row in rows:
                _progressions(row, length, clauses, new_var)
        reflection = reflection and all(a + b == c for a, b, c, _ in equations)

    # A lexicographically minimal coloring satisfies every applied symmetry.
    if count == 2 and reflection:
        _reflection(n, False, clauses, new_var)
        if len(profiles) == 1:
            _reflection(n, True, clauses, new_var)

    return nvars, clauses, {"colors": colors}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    n = instance["N"]
    colors = meta["colors"]
    count = len(colors)
    if count == 2:
        positive = {lit for lit in model_lits if 0 < lit <= n}
        return {"coloring": [colors[0] if x in positive else colors[1]
                             for x in range(1, n + 1)]}

    coloring = [0] * n
    for lit in model_lits:
        if 0 < lit <= n * count:
            x, color = divmod(lit - 1, count)
            coloring[x] = colors[color]
    return {"coloring": coloring}
