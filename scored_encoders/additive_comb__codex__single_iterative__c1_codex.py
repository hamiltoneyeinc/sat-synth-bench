from collections import defaultdict
from math import gcd


def _profiles(n, k, rules):
    lengths = [0] * k
    equations = [set() for _ in range(k)]
    ratios = [set() for _ in range(k)]
    banned = set()

    for rule in rules:
        color = rule["color"]
        if not 0 <= color < k or color in banned:
            continue

        length = rule["ap_len"]
        if 3 <= length <= n:
            lengths[color] = min(lengths[color] or length, length)

        a, b, q = rule["eq"]
        if min(a, b, q) <= 0:
            continue
        common = gcd(gcd(a, b), q)
        a, b = sorted((a // common, b // common))
        q //= common

        if not rule["distinct"]:
            if a + b == q:
                banned.add(color)
                continue
            # These ratios come from x=y, x=z, and y=z, respectively.
            for p, r in ((q, a + b), (q - a, b), (q - b, a)):
                if p > 0:
                    common = gcd(p, r)
                    low, high = sorted((p // common, r // common))
                    if low < high <= n:
                        ratios[color].add((low, high))

        if n < 3 or a + b > q * n or (a + b) * n < q:
            continue
        if a + b == q:
            if q >= n:
                continue
            if a == b:
                lengths[color] = 3
                continue
        equations[color].add((a, b, q))

    profiles = []
    for length, eqs, pairs in zip(lengths, equations, ratios):
        # A translation-invariant equation of span q fits inside every
        # progression of length at least q+1.
        if length and any(a + b == q and q < length for a, b, q in eqs):
            length = 0
        profiles.append((length, tuple(sorted(eqs)), tuple(sorted(pairs))))
    return profiles, banned


def _triples(n, equation):
    a, b, q = equation
    common = gcd(b, q)
    step = q // common
    factor = (-a * pow(b // common, -1, step)) % step if step > 1 else 0
    limit = min(n, (q * n - b) // a)

    # For x=common*t, the possible y values occupy one residue class.
    for t, x in enumerate(range(common, limit + 1, common), 1):
        ax = a * x
        low = max(x + 1 if a == b else 1, (q - ax + b - 1) // b)
        high = min(n, (q * n - ax) // b)
        first = low + (factor * t - low) % step
        for y in range(first, high + 1, step):
            z = (ax + b * y) // q
            if x != y and x != z and y != z:
                yield x, y, z


def _exactly_one(emit, top, row):
    emit([-lit for lit in row])
    if len(row) <= 6:
        for j, lit in enumerate(row):
            for earlier in row[:j]:
                emit([earlier, lit])
    else:
        top += 1
        emit([row[0], top])
        for lit in row[1:-1]:
            previous = top
            top += 1
            emit([lit, top])
            emit([-previous, top])
            emit([lit, -previous])
        emit([row[-1], -top])
    return top


def _precedence(emit, top, columns, groups, n):
    # Interchangeable colors can be ordered by their first occurrences.
    for group in groups:
        if len(group) < 2:
            continue
        first = 1
        if len(group) == len(columns):
            emit([-columns[group[0]][1]])
            first = 2

        for j in range(first, len(group)):
            lower = columns[group[j - 1]]
            higher = columns[group[j]]
            for x in range(1, min(j, n) + 1):
                emit([higher[x]])
            if j >= n:
                continue

            previous = -lower[j]
            for x in range(j + 1, n + 1):
                emit([higher[x], previous])
                if x < n:
                    top += 1
                    lit = -lower[x]
                    emit([-top, previous, lit])
                    emit([-previous, top])
                    emit([-lit, top])
                    previous = top
    return top


def _lex_reflection(emit, top, columns, left, right, guard=0, flip=False):
    reflected = columns[::-1] if flip else columns
    while left < right:
        prefix = [-guard] if guard else []
        for color, column in enumerate(columns):
            for lower in reflected[:color]:
                emit(prefix + [column[left], lower[right]])

        if right - left > 2 or (flip and right - left == 2):
            top += 1
            for column, other in zip(columns, reflected):
                emit(prefix + [column[left], other[right], top])
            guard = top

        left += 1
        right -= 1

    if flip and left == right:
        emit(([-guard] if guard else []) + [columns[1][left]])
    return top


def _progressions(emit, n, targets, pair_cache):
    for length, groups in targets.items():
        if length == 3:
            batches = [(pair_cache[ratios], columns)
                       for ratios, columns in groups.items()]
            for d in range(1, (n - 1) // 2 + 1):
                for x in range(1, n - 2 * d + 1):
                    y, z = x + d, x + 2 * d
                    for pairs, columns in batches:
                        if pairs and ((x, y) in pairs or (x, z) in pairs
                                      or (y, z) in pairs):
                            continue
                        for column in columns:
                            emit([column[x], column[y], column[z]])
        else:
            columns = groups[()]
            span = length - 1
            for d in range(1, (n - 1) // span + 1):
                width = span * d
                for x in range(1, n - width + 1):
                    points = range(x, x + width + 1, d)
                    for column in columns:
                        emit([column[y] for y in points])


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n, k = instance["N"], instance["k"]
    if k <= 0:
        return 1, [[1], [-1]], {"colors": []}
    if n <= 0:
        return 0, [], {"colors": []}

    profiles, banned = _profiles(n, k, instance["rules"])
    colors = [c for c in range(k) if c not in banned] or list(range(k))
    size = len(colors)
    clauses = []
    emit = clauses.append

    # Columns store the literals saying a point has a different color.
    # Two colors share one Boolean variable per point.
    if size == 2:
        top = n
        columns = [list(range(0, -n - 1, -1)), list(range(n + 1))]
    else:
        top = n * size
        columns = [[0] + list(range(-i - 1, -top - 1, -size))
                   for i in range(size)]
        for row in zip(*(column[1:] for column in columns)):
            top = _exactly_one(emit, top, row)

    classes = defaultdict(list)
    triple_targets = defaultdict(lambda: defaultdict(list))
    ap_targets = defaultdict(lambda: defaultdict(list))
    pair_cache = {(): set()}
    for i, color in enumerate(colors):
        column = columns[i]
        if color in banned:
            for x in range(1, n + 1):
                emit([column[x]])
            continue

        profile = profiles[color]
        length, equations, ratios = profile
        classes[profile].append(i)
        if ratios not in pair_cache:
            pair_cache[ratios] = {
                (low * t, high * t)
                for low, high in ratios
                for t in range(1, n // high + 1)
            }
        for x, y in sorted(pair_cache[ratios]):
            emit([column[x], column[y]])
        for equation in equations:
            triple_targets[equation][(ratios, length == 3)].append(column)
        if length:
            ap_targets[length][ratios if length == 3 else ()].append(column)

    top = _precedence(emit, top, columns, classes.values(), n)
    if n > 1 and 2 <= size <= 6 and classes and all(
        not ratios and all(a + b == q for a, b, q in equations)
        for _, equations, ratios in classes
    ):
        if size == 2 and len(classes) == 1:
            # The reflected coloring is relabeled to start in color zero.
            top = _lex_reflection(emit, top, columns, 2, n - 1, n)
            top = _lex_reflection(emit, top, columns, 2, n - 1, -n, True)
        else:
            top = _lex_reflection(emit, top, columns, 1, n)

    for equation, groups in triple_targets.items():
        batches = [(pair_cache[ratios], ap3, targets)
                   for (ratios, ap3), targets in groups.items()]
        ordered = any(pairs or ap3 for pairs, ap3, _ in batches)
        for x, y, z in _triples(n, equation):
            if ordered:
                x, y, z = sorted((x, y, z))
            for pairs, ap3, targets in batches:
                if ap3 and x + z == 2 * y:
                    continue
                if pairs and ((x, y) in pairs or (x, z) in pairs
                              or (y, z) in pairs):
                    continue
                for column in targets:
                    emit([column[x], column[y], column[z]])

    _progressions(emit, n, ap_targets, pair_cache)
    return top, clauses, {"colors": colors}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    n = instance["N"]
    if n <= 0:
        return {"coloring": []}

    colors = meta["colors"]
    size = len(colors)
    if size == 2:
        positive = {lit for lit in model_lits if 0 < lit <= n}
        return {"coloring": [colors[x not in positive] for x in range(1, n + 1)]}

    coloring = [colors[0]] * n
    if size > 1:
        limit = n * size
        for lit in model_lits:
            if 0 < lit <= limit:
                x, color = divmod(lit - 1, size)
                coloring[x] = colors[color]
    return {"coloring": coloring}
