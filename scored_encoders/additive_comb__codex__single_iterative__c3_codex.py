from functools import lru_cache
from itertools import combinations, permutations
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
            for p, r in ((q, a + b), (q - a, b), (q - b, a)):
                if p > 0:
                    common = gcd(p, r)
                    lo, hi = sorted((p // common, r // common))
                    if lo < hi <= n:
                        ratios[color].add((lo, hi))
        if n < 3 or a + b > q * n or (a + b) * n < q:
            continue
        if a + b == q:
            if q >= n:
                continue
            if a == b:
                lengths[color] = 3
                continue
        equations[color].add((a, b, q))
    return [
        (0 if any(a + b == q and q < length for a, b, q in eqs) else length,
         tuple(sorted(eqs)), tuple(sorted(pairs)))
        for length, eqs, pairs in zip(lengths, equations, ratios)
    ], banned

def _patterns(equations):
    for (a, b, q), mask in equations.items():
        for u, v, w in sorted(set(permutations((a, b, -q)))):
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
    # Bound y using y + 1 <= (base + middle*y)/divisor <= n.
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
    if len(absent) <= 4:
        for a, b in combinations(absent, 2):
            emit([a, b])
        return top
    mid = len(absent) // 2
    link = top + 1
    top = _at_most_one(emit, link, absent[:mid] + [link])
    return _at_most_one(emit, top, [-link] + absent[mid:])

def _precedence(emit, top, columns, groups, n):
    for group in groups:
        first = 1
        if len(group) == len(columns) > 1:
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

def _lex_reflection(emit, top, columns, order, n, start, guard=0):
    reflected = [columns[i] for i in order]
    descending = [(col, lower) for i, col in enumerate(columns) for lower in reflected[:i]]
    # A three-cycle forces a difference at the center or the first position past it.
    stop = n // 2 + any(order[order[i]] != i or (n % 2 and order[i] != i)
                        for i in order)
    for x in range(start, stop + 1):
        y = n + 1 - x
        prefix = [-guard] if guard else []
        if x == y:
            for i, j in enumerate(order):
                if j > i:
                    emit(prefix + [columns[j][x]])
            break
        for col, lower in descending:
            emit(prefix + [col[x], lower[y]])
        if x < stop:
            top += 1
            if guard:
                emit([-top, guard])
            for col, other in zip(columns, reflected):
                emit(prefix + [col[x], other[y], top])
                emit([-top, col[x], -other[y]])
            guard = top
    return top

def _binary_roots(pairs):
    graph = {}
    for x, neighbors in enumerate(pairs):
        for y, mask in neighbors.items():
            if mask == 3:
                graph.setdefault(x, []).append(y)
                graph.setdefault(y, []).append(x)
    if not graph:
        return []
    roots = [0] * len(pairs)
    for x in sorted(graph):
        if roots[x]:
            continue
        roots[x] = x
        stack = [x]
        while stack:
            y = stack.pop()
            for z in graph[y]:
                if not roots[z]:
                    roots[z] = -roots[y]
                    stack.append(z)
    return roots

def _rule_clauses(emit, n, columns, classes):
    equations, ratios, aps = {}, {}, {}
    for (length, eqs, profile_ratios), group in classes.items():
        mask = sum(1 << i for i in group)
        for table, keys in ((equations, eqs), (ratios, profile_ratios),
                            (aps, (length,) if length else ())):
            for key in keys:
                table[key] = table.get(key, 0) | mask
    if not (equations or ratios or aps):
        return False

    @lru_cache(maxsize=512)
    def targets(mask):
        result = []
        while mask:
            bit = mask & -mask
            result.append(columns[bit.bit_length() - 1])
            mask ^= bit
        return result

    pairs = [{} for _ in range(n + 1)] if ratios else []
    pair_colors = 0
    for (lo, hi), mask in ratios.items():
        pair_colors |= mask
        for t in range(1, n // hi + 1):
            x, y = lo * t, hi * t
            pairs[x][y] = pairs[x].get(y, 0) | mask
    roots = _binary_roots(pairs) if pairs and len(columns) == 2 else []

    def forbid(col, points):
        if not roots:
            emit([col[x] for x in points])
            return
        # The original binary clauses enforce the signed substitutions.
        mapped = [roots[x] or x for x in points]
        literals = dict.fromkeys(col[r] if r > 0 else -col[-r] for r in mapped)
        if all(-lit not in literals for lit in literals):
            emit(list(literals))

    patterns = tuple(_patterns(equations))
    ap3 = aps.pop(3, 0)
    for x in range(1, n + 1):
        neighbors = pairs[x] if pairs else {}
        for y, mask in neighbors.items():
            for col in targets(mask):
                emit([col[x], col[y]])
        triples = {(x + d, x + 2 * d): ap3
                   for d in range(1, (n - x) // 2 + 1)} if ap3 else {}
        for pattern in patterns:
            for tail in _tails(n, x, pattern):
                triples[tail] = triples.get(tail, 0) | pattern[-1]
        for (y, z), mask in triples.items():
            if pairs:
                mask &= ~(neighbors.get(y, 0) | neighbors.get(z, 0) | pairs[y].get(z, 0))
            for col in targets(mask):
                forbid(col, (x, y, z))
        for length, mask in aps.items():
            span = length - 1
            for d in range(1, (n - x) // span + 1):
                points = range(x, x + span * d + 1, d)
                remaining = mask & ~triples.get((x + d, x + 2 * d), 0)
                for y in (points if remaining & pair_colors else ()):
                    for z, forbidden in pairs[y].items():
                        if remaining & forbidden and z in points:
                            remaining &= ~forbidden
                    if not remaining & pair_colors:
                        break
                for col in targets(remaining):
                    forbid(col, points)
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
        if color in banned:
            continue
        group = classes.setdefault(profile, [])
        limit = 1 if profile == (0, (), ()) else n
        if len(group) < limit:
            group.append(len(colors))
            colors.append(color)
    if not colors:
        colors = list(range(k))
    size, clauses = len(colors), []
    emit = clauses.append
    if size == 2:
        top = n
        columns = [list(range(0, -n - 1, -1)), list(range(n + 1))]
    else:
        top = n * size
        columns = [[0] + list(range(-i - 1, -top - 1, -size)) for i in range(size)]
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
    if _rule_clauses(emit, n, columns, classes) and n > 1 and 2 <= size <= 6:
        identity = tuple(range(size))
        if len(classes) == 1:
            orders = permutations(identity) if size == 3 else (
                (j,) + tuple(0 if i == j else i for i in identity[1:]) for j in identity
            )
            for order in orders:
                top = _lex_reflection(emit, top, columns, order, n, 2, -columns[order[0]][n])
        else:
            top = _lex_reflection(emit, top, columns, identity, n, 1)
    return top, clauses, {"colors": colors}

def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    n, colors = instance["N"], meta["colors"]
    if n <= 0:
        return {"coloring": []}
    size = len(colors)
    if size == 2:
        positive = {lit for lit in model_lits if 0 < lit <= n}
        return {"coloring": [colors[x not in positive] for x in range(1, n + 1)]}
    coloring = [colors[0]] * n
    if size > 1:
        for lit in model_lits:
            if 0 < lit <= n * size:
                x, color = divmod(lit - 1, size)
                coloring[x] = colors[color]
    return {"coloring": coloring}
