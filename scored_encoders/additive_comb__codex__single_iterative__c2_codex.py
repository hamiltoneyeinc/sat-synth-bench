from functools import lru_cache
from itertools import permutations
from math import gcd, isqrt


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
            # Repeated entries x=y, x=z, and y=z give these pair ratios.
            for p, r in ((q, a + b), (q - a, b), (q - b, a)):
                if p > 0:
                    common = gcd(p, r)
                    lo, hi = sorted((p // common, r // common))
                    if lo < hi <= n:
                        ratios[color].add((lo, hi))

        if n < 3 or a + b > q * n or (a + b) * n < q:
            continue
        if a + b == q:
            # The primitive endpoint gap is q.
            if q >= n:
                continue
            if a == b:
                lengths[color] = 3
                continue
        equations[color].add((a, b, q))

    return [
        (0 if any(a + b == q < length for a, b, q in eqs) else length,
         tuple(sorted(eqs)), tuple(sorted(pairs)))
        for length, eqs, pairs in zip(lengths, equations, ratios)
    ], banned


def _patterns(equations):
    for (a, b, q), mask in equations.items():
        for u, v, w in sorted(set(permutations((a, b, -q)))):
            # The coefficients of x, y-x, and z-y must have both signs.
            terms = (u + v + w, v + w, w)
            if not min(terms) < 0 < max(terms):
                continue
            left, middle = (u, v) if w < 0 else (-u, -v)
            divisor = abs(w)
            common = gcd(middle, divisor)
            step = divisor // common
            factor = -left * pow(middle // common, -1, step) % step if step > 1 else 0
            yield left, middle, divisor, common, step, factor, mask


def _tails(n, x, pattern):
    left, middle, divisor, common, step, factor, _ = pattern
    if x % common:
        return
    low, high = x + 1, n - 1
    base = left * x
    # For z=(base+middle*y)/divisor, impose y+1 <= z <= n.
    delta = middle - divisor
    if delta > 0:
        low = max(low, -((base - divisor) // delta))
    elif delta < 0:
        high = min(high, (base - divisor) // -delta)
    elif base < divisor:
        return
    cap = divisor * n - base
    if middle > 0:
        high = min(high, cap // middle)
    else:
        low = max(low, -(cap // -middle))
    first = low + (factor * (x // common) - low) % step
    for y in range(first, high + 1, step):
        yield y, (base + middle * y) // divisor


def _at_most_one(emit, top, absent):
    size = len(absent)
    if size <= 4:
        for j, lit in enumerate(absent):
            for earlier in absent[:j]:
                emit([earlier, lit])
        return top
    if size >= 32:
        width = isqrt(size - 1) + 1
        height = (size + width - 1) // width
        rows = list(range(top + 1, top + height + 1))
        cols = list(range(top + height + 1, top + height + width + 1))
        for index, lit in enumerate(absent):
            i, j = divmod(index, width)
            emit([lit, rows[i]])
            emit([lit, cols[j]])
        top = _at_most_one(emit, cols[-1], [-lit for lit in rows])
        return _at_most_one(emit, top, [-lit for lit in cols])
    # Selections in opposite halves force opposite values of the link.
    mid = size // 2
    link = top + 1
    top = _at_most_one(emit, link, absent[:mid] + [link])
    return _at_most_one(emit, top, [-link] + absent[mid:])


def _precedence(emit, top, columns, groups, n):
    for group in groups:
        if len(group) < 2:
            continue
        first = 1
        if len(group) == len(columns):
            emit([-columns[group[0]][1]])
            first = 2
        for j in range(first, len(group)):
            lower, higher = columns[group[j - 1]], columns[group[j]]
            for x in range(1, j + 1):
                emit([higher[x]])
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


def _lex_reflection(emit, top, columns, left, right, guard=0, swap=0):
    reflected = columns.copy()
    reflected[0], reflected[swap] = reflected[swap], reflected[0]
    descending = [(col, lower) for i, col in enumerate(columns)
                  for lower in reflected[:i]]
    while left < right:
        prefix = [-guard] if guard else []
        for col, lower in descending:
            emit(prefix + [col[left], lower[right]])
        if right - left > (1 if swap else 2):
            top += 1
            if guard:
                emit([-top, guard])
            for col, other in zip(columns, reflected):
                emit(prefix + [col[left], other[right], top])
                emit([-top, col[left], -other[right]])
            guard = top
        left += 1
        right -= 1
    if swap and left == right:
        emit(([-guard] if guard else []) + [columns[swap][left]])
    return top


def _rule_clauses(emit, n, grouped):
    equations, ratios, aps = {}, {}, {}
    for i, (length, eqs, profile_ratios) in enumerate(grouped):
        for table, keys in ((equations, eqs), (ratios, profile_ratios),
                            (aps, (length,) if length else ())):
            for key in keys:
                table[key] = table.get(key, 0) | (1 << i)
    if not (equations or ratios or aps):
        return False

    class_columns = tuple(grouped.values())

    @lru_cache(maxsize=512)
    def targets(mask):
        result = []
        while mask:
            bit = mask & -mask
            result.extend(class_columns[bit.bit_length() - 1])
            mask ^= bit
        return result

    pairs = [{} for _ in range(n + 1)] if ratios else []
    pair_classes = 0
    for (lo, hi), mask in ratios.items():
        pair_classes |= mask
        for t in range(1, n // hi + 1):
            x, y = lo * t, hi * t
            pairs[x][y] = pairs[x].get(y, 0) | mask

    patterns = tuple(_patterns(equations))
    ap3 = aps.pop(3, 0)
    for x in range(1, n + 1):
        neighbors = pairs[x] if pairs else {}
        for y, mask in neighbors.items():
            for col in targets(mask):
                emit([col[x], col[y]])

        # Merge all ways of forbidding the same sorted triple at this x.
        triples = {(x + d, x + 2 * d): ap3
                   for d in range(1, (n - x) // 2 + 1)} if ap3 else {}
        for pattern in patterns:
            for tail in _tails(n, x, pattern):
                triples[tail] = triples.get(tail, 0) | pattern[-1]
        for (y, z), mask in triples.items():
            if pairs:
                mask &= ~(neighbors.get(y, 0) | neighbors.get(z, 0) |
                          pairs[y].get(z, 0))
            for col in targets(mask):
                emit([col[x], col[y], col[z]])

        for length, mask in aps.items():
            span = length - 1
            for d in range(1, (n - x) // span + 1):
                points = range(x, x + span * d + 1, d)
                remaining = mask & pair_classes
                if remaining:
                    for y in points:
                        for z, forbidden in pairs[y].items():
                            if remaining & forbidden and z in points:
                                remaining &= ~forbidden
                        if not remaining:
                            break
                for col in targets((mask & ~pair_classes) | remaining):
                    emit([col[y] for y in points])

    return all(a + b == q for a, b, q in equations) and all(
        pairs[n + 1 - y].get(n + 1 - x, 0) == mask
        for x, neighbors in enumerate(pairs) for y, mask in neighbors.items()
    )


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n, k = instance["N"], instance["k"]
    if k <= 0:
        return 1, [[1], [-1]], {"colors": []}
    if n <= 0:
        return 0, [], {"colors": []}

    profiles, banned = _profiles(n, k, instance["rules"])
    classes, colors = {}, []
    for color, profile in enumerate(profiles):
        if color not in banned:
            group = classes.setdefault(profile, [])
            if len(group) < n:
                group.append(len(colors))
                colors.append(color)
    if not colors:
        colors = list(range(k))

    size = len(colors)
    clauses = []
    emit = clauses.append
    # Each column entry is the literal for absence of that color.
    if size == 2:
        top = n
        columns = [list(range(0, -n - 1, -1)), list(range(n + 1))]
    else:
        top = n * size
        columns = [[0] + list(range(-i - 1, -top - 1, -size))
                   for i in range(size)]
        for x in range(1, n + 1):
            row = [col[x] for col in columns]
            emit([-lit for lit in row])
            if classes:
                top = _at_most_one(emit, top, row)
    if not classes:
        for col in columns:
            for x in range(1, n + 1):
                emit([col[x]])

    top = _precedence(emit, top, columns, classes.values(), n)
    grouped = {p: [columns[i] for i in group] for p, group in classes.items()}
    symmetric = _rule_clauses(emit, n, grouped)
    if symmetric and n > 1 and 2 <= size <= 6:
        # The orbit's lexicographic minimum satisfies both symmetry breakers.
        if len(classes) == 1:
            for j, col in enumerate(columns):
                top = _lex_reflection(emit, top, columns, 2, n - 1, -col[n], j)
        else:
            top = _lex_reflection(emit, top, columns, 1, n)
    return top, clauses, {"colors": colors}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    n = instance["N"]
    if n <= 0:
        return {"coloring": []}
    colors = meta["colors"]
    size = len(colors)
    if size == 2:
        positive = {lit for lit in model_lits if 0 < lit <= n}
        return {"coloring": [colors[0] if x in positive else colors[1]
                             for x in range(1, n + 1)]}
    coloring = [colors[0]] * n
    if size > 1:
        for lit in model_lits:
            if 0 < lit <= n * size:
                x, color = divmod(lit - 1, size)
                coloring[x] = colors[color]
    return {"coloring": coloring}
