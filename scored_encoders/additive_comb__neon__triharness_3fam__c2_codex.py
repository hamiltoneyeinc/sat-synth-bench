from collections import defaultdict
from itertools import combinations
from math import gcd, isqrt


_UNRESTRICTED = ((), (), 0)


def _signature(n, rules):
    equations = set()
    ratios = set()
    ap = 0
    for rule in rules:
        length = rule["ap_len"]
        if 3 <= length <= n and (ap == 0 or length < ap):
            ap = length

        a, b, c = rule["eq"]
        if min(a, b, c) <= 0 or a + b > c * n or c > (a + b) * n:
            continue
        distinct = rule["distinct"]
        if not distinct and a + b == c:
            return None  # The diagonal forbids this color at every position.

        divisor = gcd(a, b, c)
        a, b, c = a // divisor, b // divisor, c // divisor
        if a > b:
            a, b = b, a
        if n >= 3 and (a + b != c or c < n):
            equations.add((a, b, c))

        if not distinct:
            for u, v in ((a + b, c), (b, c - a), (a, c - b)):
                if v > 0:
                    divisor = gcd(u, v)
                    lo, hi = sorted((u // divisor, v // divisor))
                    if hi <= n:
                        ratios.add((lo, hi))

    # A balanced equation contains a triple in every AP of length c + 1.
    if ap and any(a + b == c and c < ap for a, b, c in equations):
        ap = 0
    return tuple(sorted(equations)), tuple(sorted(ratios)), ap


def _triples(n, a, b, c):
    if a + b == c:
        offsets = (a,) if a == b else (a, b)
        for step in range(1, (n - 1) // c + 1):
            span = c * step
            for offset in offsets:
                middle = offset * step
                for x in range(1, n - span + 1):
                    yield x, x + middle, x + span
        return

    # Solve t*z = p*x + q*y, using the larger denominator when possible.
    symmetric = a == b
    p, q, t = (a, b, c) if symmetric or c >= b else (-a, c, b)
    divisor = gcd(q, t)
    stride = t // divisor
    z_stride = q // divisor
    residue = -p * pow(z_stride, -1, stride) % stride if stride > 1 else 0

    if p > 0:
        first = max(1, -((q * n - t) // p))
        last = min(n, (t * n - q) // p)
        if symmetric:
            last = min(last, (t * n - q) // (p + q))
    else:
        first = max(1, -((t * n - q) // -p))
        last = min(n, (q * n - t) // -p)

    ordered = symmetric and c <= a
    for x in range(first + (-first % divisor), last + 1, divisor):
        px = p * x
        low = max(x + 1 if symmetric else 1, -((px - t) // q))
        high = min(n, (t * n - px) // q)
        if stride > 1:
            low += (residue * (x // divisor) - low) % stride
        if low > high:
            continue
        z_start = (px + q * low) // t
        for y, z in zip(range(low, high + 1, stride), range(z_start, n + 1, z_stride)):
            if x != y and x != z and y != z:
                yield (x, y, z) if ordered else tuple(sorted((x, y, z)))


def _edges(n, signature):
    if signature is None:
        for x in range(1, n + 1):
            yield (x,)
        return

    equations, ratios, ap = signature
    pairs = set()
    for lo, hi in ratios:
        for scale in range(1, n // hi + 1):
            pair = (lo * scale, hi * scale)
            pairs.add(pair)
            yield pair

    # Symmetric, balanced, and uniquely largest-output equations enumerate
    # each unordered triple once when they are the only equation.
    deduplicate = len(equations) > 1 or any(
        a != b and c > a and a + b != c for a, b, c in equations
    )
    seen = set() if deduplicate else None
    for equation in equations:
        for edge in _triples(n, *equation):
            x, y, z = edge
            if ap == 3 and y - x == z - y:
                continue
            if pairs and ((x, y) in pairs or (x, z) in pairs or (y, z) in pairs):
                continue
            if seen is not None:
                if edge in seen:
                    continue
                seen.add(edge)
            yield edge

    if ap == 3:
        for step in range(1, (n - 1) // 2 + 1):
            for x in range(1, n - 2 * step + 1):
                y, z = x + step, x + 2 * step
                if not pairs or ((x, y) not in pairs and (x, z) not in pairs and (y, z) not in pairs):
                    yield x, y, z
    elif ap:
        for step in range(1, (n - 1) // (ap - 1) + 1):
            span = (ap - 1) * step
            for x in range(1, n - span + 1):
                yield range(x, x + span + 1, step)


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n, k = instance["N"], instance["k"]
    if k <= 0:
        return 1, [[1], [-1]], {"colors": []}
    if n <= 0:
        return 0, [], {"colors": []}

    by_color = defaultdict(list)
    for rule in instance["rules"]:
        color = rule["color"]
        if 0 <= color < k:
            by_color[color].append(rule)

    signatures = {}
    for color, rules in by_color.items():
        signature = _signature(n, rules)
        if signature != _UNRESTRICTED:
            signatures[color] = signature

    # One unrestricted color suffices. Keep one diagonal-forbidden color
    # when all are forbidden so the CNF still expresses the contradiction.
    available = [(color, sig) for color, sig in signatures.items() if sig is not None]
    if len(signatures) < k:
        color = next(c for c in range(len(signatures) + 1) if c not in signatures)
        available.append((color, _UNRESTRICTED))

    groups = defaultdict(list)
    for color, signature in sorted(available or [(0, None)]):
        if len(groups[signature]) < n:
            groups[signature].append(color)

    colors = sorted(color for group in groups.values() for color in group)
    count = len(colors)
    clauses = []
    if count == 2:
        nvars = n
        columns = ((0, *range(-1, -n - 1, -1)), (0, *range(1, n + 1)))
    else:
        nvars = n * count
        columns = tuple(
            (0, *range(-i, -nvars - 1, -count)) for i in range(1, count + 1)
        )

    def amo(negative):
        nonlocal nvars
        size = len(negative)
        if size <= 8:
            clauses.extend([a, b] for a, b in combinations(negative, 2))
            return

        width = isqrt(size - 1) + 1
        height = (size + width - 1) // width
        rows = range(nvars + 1, nvars + height + 1)
        nvars += height
        cols = range(nvars + 1, nvars + width + 1)
        nvars += width
        for i, literal in enumerate(negative):
            row, col = divmod(i, width)
            clauses.append([literal, rows[row]])
            clauses.append([literal, cols[col]])
        amo(tuple(-v for v in rows))
        amo(tuple(-v for v in cols))

    if count != 2:
        positions = zip(*columns)
        next(positions)
        for negative in positions:
            clauses.append([-literal for literal in negative])
            if count > 1:
                amo(negative)

    by_label = dict(zip(colors, columns))
    for group in groups.values():
        # First-use order gives the lexicographically least labeling.
        for rank in range(1, len(group)):
            previous = by_label[group[rank - 1]]
            current = by_label[group[rank]]
            clauses.extend([current[x]] for x in range(1, rank + 1))
            if count == 2:
                continue
            seen = -previous[rank]
            for x in range(rank + 1, n + 1):
                clauses.append([current[x], seen])
                if x < n:
                    nvars += 1
                    clauses.extend((
                        [-nvars, seen, -previous[x]],
                        [-seen, nvars],
                        [previous[x], nvars],
                    ))
                    seen = nvars

    if count == 2 and all(
        not ratios and all(a + b == c for a, b, c in equations)
        for equations, ratios, _ in groups
    ):
        # Compare to reversal and, for interchangeable colors, to its complement.
        interchangeable = len(groups) == 1
        for sign in ((1, -1) if interchangeable else (1,)):
            end = (n + 1) // 2 if sign == -1 else n // 2
            guard = []
            for left in range(1, end + 1):
                right = sign * (n + 1 - left)
                if left == 1 and interchangeable:
                    guard = [-right]  # The first position already has color zero.
                    continue
                clauses.append(guard + ([left] if left == -right else [left, -right]))
                if left < end:
                    nvars += 1
                    clauses.append(guard + [-left, -right, nvars])
                    clauses.append(guard + [left, right, nvars])
                    guard = [-nvars]

    for signature, group in groups.items():
        group_columns = [by_label[color] for color in group]
        for edge in _edges(n, signature):
            for column in group_columns:
                clauses.append([column[x] for x in edge])

    return nvars, clauses, {"colors": colors}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    n = instance["N"]
    colors = meta["colors"]
    count = len(colors)
    if n <= 0:
        return {"coloring": []}
    if count == 1:
        return {"coloring": [colors[0]] * n}
    if count == 2:
        coloring = [colors[1]] * n
        for literal in model_lits:
            if 0 < literal <= n:
                coloring[literal - 1] = colors[0]
    else:
        coloring = [colors[0]] * n
        for literal in model_lits:
            if 0 < literal <= n * count:
                position, color = divmod(literal - 1, count)
                coloring[position] = colors[color]
    return {"coloring": coloring}
