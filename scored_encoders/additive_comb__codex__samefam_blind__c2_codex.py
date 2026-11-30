from itertools import combinations
from math import gcd


_FREE = (False, (), (), 0)
_BLOCKED = (True, (), (), 0)


def _signature(rules, n):
    equations, ratios = set(), set()
    ap = 0
    for rule in rules:
        length = rule["ap_len"]
        if 3 <= length <= n and (ap == 0 or length < ap):
            ap = length

        a, b, c = rule["eq"]
        if min(a, b, c) <= 0 or a + b > c * n or (a + b) * n < c:
            continue
        if not rule["distinct"]:
            if a + b == c:
                return _BLOCKED
            # The three possible equalities between two of x, y, z.
            for p, q in ((a + b, c), (b, c - a), (a, c - b)):
                if q > 0:
                    divisor = gcd(p, q)
                    lo, hi = sorted((p // divisor, q // divisor))
                    if hi <= n:
                        ratios.add((lo, hi))

        if n >= 3:
            divisor = gcd(gcd(a, b), c)
            lo, hi = sorted((a // divisor, b // divisor))
            equations.add((lo, hi, c // divisor))

    if ap == 3:
        equations.add((1, 1, 2))
        ap = 0
    elif ap and any(a + b == c and c < ap for a, b, c in equations):
        # The offsets 0, c, b give a forbidden triple in every such AP.
        ap = 0
    return False, tuple(sorted(equations)), tuple(sorted(ratios)), ap


def _triples(n, equation):
    a, b, c = equation
    if a == b:
        # Normalization gives gcd(a, c) = 1, so z is a multiple of a.
        for t in range(1, min(n // a, (2 * n - 1) // c) + 1):
            z, total = a * t, c * t
            repeated = min(z, total - z)
            for x in range(max(1, total - n), (total - 1) // 2 + 1):
                if x != repeated:
                    yield x, total - x, z
        return

    # Choose the fewest outer iterations among p*x + q*y + r*z = 0.
    best = None
    for p, q, r in ((a, b, -c), (b, a, -c), (-c, a, b)):
        divisor = gcd(q, r)
        r_lo, r_hi = sorted((r, r * n))
        lo, hi = -q * n - r_hi, -q - r_lo
        if p < 0:
            lo, hi = -hi, -lo
        scale = abs(p) * divisor
        first = max(1, (lo + scale - 1) // scale)
        last = min(n // divisor, hi // scale)
        if first > last:
            return
        count = last - first + 1
        if best is None or count < best[0]:
            best = count, p, q, r, divisor, r_lo, r_hi, first, last

    _, p, q, r, divisor, r_lo, r_hi, first, last = best
    step = abs(r) // divisor
    multiplier = (-p * pow(q // divisor, -1, step)) % step if step > 1 else 0
    z_step = -(q * step) // r
    for t in range(first, last + 1):
        x = divisor * t
        base = -p * x
        lo = max(1, (base - r_hi + q - 1) // q)
        hi = min(n, (base - r_lo) // q)
        start = lo + (multiplier * t - lo) % step
        z = (base - q * start) // r
        for y in range(start, hi + 1, step):
            if x != y and x != z and y != z:
                yield x, y, z
            z += z_step


def _reflection(n, first, guard, sign, append, fresh):
    # Compare reflected pairs from the center out, with True ordered first.
    for left in range(first, 0, -1):
        right = sign * (n + 1 - left)
        condition = [-guard] if guard else []
        append(condition + [left, -right])
        if left > 1:
            following = fresh()
            append(condition + [-left, -right, following])
            append(condition + [left, right, following])
            guard = following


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

    groups = {}
    for color in sorted(by_color):
        pattern = _signature(by_color[color], n)
        groups.setdefault(pattern, []).append(color)
    if len(by_color) < k:
        unused = next(color for color in range(k) if color not in by_color)
        groups.setdefault(_FREE, []).append(unused)
    if len(groups) > 1:
        groups.pop(_BLOCKED, None)

    palette, layouts = [], []
    for pattern, colors in groups.items():
        # At most n colors can occur. Unrestricted colors can all be merged.
        representatives = sorted(colors)[:1 if pattern == _FREE else n]
        start = len(palette)
        palette.extend(representatives)
        layouts.append((pattern, range(start, len(palette))))

    size = len(palette)
    nvars = n if size == 2 else n * size
    clauses = []
    append = clauses.append

    def fresh():
        nonlocal nvars
        nvars += 1
        return nvars

    if size == 2:
        negatives = [list(range(0, -n - 1, -1)), list(range(n + 1))]
        interchangeable = len(layouts) == 1
        reflective = all(
            not ratios and all(a + b == c for a, b, c in equations)
            for (_, equations, ratios, _), _ in layouts
        )
        if interchangeable:
            append([(n + 1) // 2 if reflective else 1])
        if reflective:
            half = n // 2
            if interchangeable and n % 2 == 0:
                # Restore the fixed center color by swapping colors when needed.
                _reflection(n, half - 1, half + 1, 1, append, fresh)
                _reflection(n, half - 1, -(half + 1), -1, append, fresh)
            else:
                _reflection(n, half, 0, 1, append, fresh)
    else:
        negatives = [
            [0] + list(range(-1 - color, -1 - color - n * size, -size))
            for color in range(size)
        ]
        ranks = [rank for _, group in layouts for rank in range(len(group))]
        for x in range(1, n + 1):
            row = []
            for rank, column in zip(ranks, negatives):
                if x <= rank:
                    append([column[x]])
                else:
                    row.append(column[x])
            append([-literal for literal in row])
            if len(row) <= 6:
                for left, right in combinations(row, 2):
                    append([left, right])
            else:
                prefix = fresh()
                append([row[0], prefix])
                for literal in row[1:-1]:
                    following = fresh()
                    append([literal, following])
                    append([-prefix, following])
                    append([literal, -prefix])
                    prefix = following
                append([row[-1], -prefix])

        # Order interchangeable colors by first occurrence.
        for _, group in layouts:
            for rank, color in enumerate(group):
                if rank == 0 or (rank == 1 and len(group) == size):
                    continue
                before, after = negatives[color - 1], negatives[color]
                support = []
                for x in range(rank + 1, n + 1):
                    support.append(-before[x - 1])
                    append([after[x], *support])
                    if len(support) == 4 and x < n:
                        prefix = fresh()
                        append([-prefix, *support])
                        for literal in support:
                            append([-literal, prefix])
                        support = [prefix]

    for (blocked, equations, ratios, ap), group in layouts:
        columns = [negatives[color] for color in group]
        if blocked:
            for column in columns:
                for literal in column[1:]:
                    append([literal])
            continue

        # Early vertices exclude higher ranks in the one-hot encoding.
        rank_limit = len(columns) if size > 2 else 1
        neighbors = {}
        for lo, hi in ratios:
            for t in range(1, n // hi + 1):
                x, y = lo * t, hi * t
                if equations:
                    neighbors.setdefault(x, set()).add(y)
                    neighbors.setdefault(y, set()).add(x)
                for column in (columns[:x] if x < rank_limit else columns):
                    append([column[x], column[y]])

        for equation in equations:
            for x, y, z in _triples(n, equation):
                if neighbors:
                    adjacent = neighbors.get(x, ())
                    if y in adjacent or z in adjacent or z in neighbors.get(y, ()):
                        continue
                first = min(x, y, z) if rank_limit > 1 else 1
                for column in (columns[:first] if first < rank_limit else columns):
                    append([column[x], column[y], column[z]])

        if ap:
            for step in range(1, (n - 1) // (ap - 1) + 1):
                span = (ap - 1) * step
                for start in range(1, n - span + 1):
                    active = columns[:start] if start < rank_limit else columns
                    for column in active:
                        append(column[start:start + span + 1:step])

    return nvars, clauses, {"colors": palette}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    n = instance["N"]
    if n <= 0:
        return {"coloring": []}

    palette = meta["colors"]
    size = len(palette)
    if size == 1:
        return {"coloring": [palette[0]] * n}
    if size == 2:
        coloring = [palette[1]] * n
        for literal in model_lits:
            if 0 < literal <= n:
                coloring[literal - 1] = palette[0]
    else:
        coloring = [palette[0]] * n
        for literal in model_lits:
            if 0 < literal <= n * size:
                index, color = divmod(literal - 1, size)
                coloring[index] = palette[color]
    return {"coloring": coloring}
