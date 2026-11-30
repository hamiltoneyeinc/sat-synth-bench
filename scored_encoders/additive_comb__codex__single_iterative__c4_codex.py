from functools import lru_cache
from itertools import combinations, permutations
from math import gcd

def _profile(n, rules):
    length, equations, ratios = 0, set(), set()
    for rule in rules:
        ap = rule["ap_len"]
        if 3 <= ap <= n:
            length = min(length or ap, ap)
        a, b, q = rule["eq"]
        if min(a, b, q) <= 0:
            continue
        common = gcd(gcd(a, b), q)
        a, b = sorted((a // common, b // common))
        q //= common
        if not rule["distinct"]:
            if a + b == q:
                return None
            for p, r in ((q, a + b), (q - a, b), (q - b, a)):
                if p > 0:
                    common = gcd(p, r)
                    lo, hi = sorted((p // common, r // common))
                    if lo < hi <= n:
                        ratios.add((lo, hi))
        if n < 3 or a + b > q * n or (a + b) * n < q:
            continue
        if a + b == q and q >= n:
            continue
        if a + b == q and a == b:
            length = 3
            continue
        equations.add((a, b, q))
    if any(a + b == q and q < length for a, b, q in equations):
        length = 0
    return length, tuple(sorted(equations)), tuple(sorted(ratios))

def _palette(n, k, rules):
    by_color = {}
    for rule in rules:
        if 0 <= rule["color"] < k:
            by_color.setdefault(rule["color"], []).append(rule)
    if len(by_color) < k:
        color = next(c for c in range(len(by_color) + 1) if c not in by_color)
        return {(0, (), ()): [0]}, [color]
    classes, colors = {}, []
    for color in sorted(by_color):
        profile = _profile(n, by_color[color])
        if profile is None:
            continue
        if not any(profile):
            return {profile: [0]}, [color]
        group = classes.setdefault(profile, [])
        if len(group) < n:
            group.append(len(colors))
            colors.append(color)
    return classes, colors or [0]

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

def _amo(emit, top, absent):
    if len(absent) <= 5:
        for a, b in combinations(absent, 2):
            emit([a, b])
        return top
    mid = len(absent) // 2
    link = top + 1
    top = _amo(emit, link, absent[:mid] + [link])
    return _amo(emit, top, [-link] + absent[mid:])

def _binary_labels(n, pairs):
    graph = {}
    for x, neighbors in enumerate(pairs):
        for y, mask in neighbors.items():
            if mask == 3:
                graph.setdefault(x, []).append(y)
                graph.setdefault(y, []).append(x)
    if not graph:
        return n, list(range(n + 1))
    labels, top = [0] * (n + 1), 0
    for x in range(1, n + 1):
        if labels[x]:
            continue
        top += 1
        labels[x] = top
        stack = [x]
        while stack:
            y = stack.pop()
            for z in graph.get(y, ()):
                if not labels[z]:
                    labels[z] = -labels[y]
                    stack.append(z)
                elif labels[z] == labels[y]:
                    return n, list(range(n + 1))
    return top, labels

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

def _lex_reflection(emit, top, columns, order, n, start, guard):
    reflected = [columns[i] for i in order]
    descending = [(col, lower) for i, col in enumerate(columns) for lower in reflected[:i]]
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

def _rule_tables(n, classes):
    equations, ratios, aps = {}, {}, {}
    for (length, eqs, profile_ratios), group in classes.items():
        mask = sum(1 << i for i in group)
        for table, keys in ((equations, eqs), (ratios, profile_ratios),
                            (aps, (length,) if length else ())):
            for key in keys:
                table[key] = table.get(key, 0) | mask
    pairs = [{} for _ in range(n + 1)] if ratios else []
    pair_colors = 0
    for (lo, hi), mask in ratios.items():
        pair_colors |= mask
        for t in range(1, n // hi + 1):
            x, y = lo * t, hi * t
            pairs[x][y] = pairs[x].get(y, 0) | mask
    return equations, aps, pairs, pair_colors

def _rule_clauses(emit, n, columns, equations, aps, pairs, pair_colors, folded):
    if not (equations or aps or pairs):
        return

    @lru_cache(maxsize=512)
    def targets(mask):
        result = []
        while mask:
            bit = mask & -mask
            result.append(columns[bit.bit_length() - 1])
            mask ^= bit
        return result

    seen = set() if folded else None
    def forbid(col, points):
        if seen is None:
            emit([col[x] for x in points])
        else:
            lits = tuple(sorted({col[x] for x in points}))
            if lits not in seen and all(-lit not in lits for lit in lits):
                seen.add(lits)
                emit(list(lits))

    patterns = tuple(_patterns(equations))
    ap3 = aps.get(3, 0)
    long_aps = [(length - 1, mask) for length, mask in aps.items() if length > 3]
    for x in range(1, n + 1):
        neighbors = pairs[x] if pairs else {}
        for y, mask in neighbors.items():
            for col in targets(mask):
                forbid(col, (x, y))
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
        for span, mask in long_aps:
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

def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n, k = instance["N"], instance["k"]
    if k <= 0:
        return 1, [[1], [-1]], {"colors": []}
    if n <= 0:
        return 0, [], {"colors": []}
    classes, colors = _palette(n, k, instance["rules"])
    size, clauses = len(colors), []
    emit = clauses.append
    equations, aps, pairs, pair_colors = _rule_tables(n, classes)
    if size == 2:
        top, labels = _binary_labels(n, pairs)
        columns = [[-lit for lit in labels], labels]
    else:
        top = n * size
        columns = [[0] + list(range(-i - 1, -top - 1, -size)) for i in range(size)]
        for x in range(1, n + 1):
            row = [col[x] for col in columns]
            emit([-lit for lit in row])
            top = _amo(emit, top, row)
    if not classes:
        clauses.extend([lit] for lit in columns[0][1:])
    folded = size == 2 and top < n
    top = _precedence(emit, top, columns, classes.values(), n)
    _rule_clauses(emit, n, columns, equations, aps, pairs, pair_colors, folded)
    if (n > 1 and 2 <= size <= 6 and all(a + b == q for a, b, q in equations)
            and all(pairs[n + 1 - y].get(n + 1 - x, 0) == mask
                    for x, neighbors in enumerate(pairs) for y, mask in neighbors.items())):
        identity = tuple(range(size))
        orders = [identity]
        if len(classes) == 1:
            orders = (permutations(identity) if size <= 3 else
                      ((j,) + tuple(0 if i == j else i for i in identity[1:]) for j in identity))
        elif size <= 4:
            orders.extend(tuple(b if i == a else a if i == b else i for i in identity)
                          for group in classes.values() for a, b in combinations(group, 2))
        for order in orders:
            guard = -columns[order[0]][n] if len(classes) == 1 else 0
            top = _lex_reflection(emit, top, columns, order, n, 2 if guard else 1, guard)
    return top, clauses, {"colors": colors, "binary": columns[1] if size == 2 else []}

def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    n, colors = instance["N"], meta["colors"]
    if n <= 0:
        return {"coloring": []}
    size = len(colors)
    if size == 2:
        positive = {lit for lit in model_lits if lit > 0}
        return {"coloring": [colors[(lit > 0) != (abs(lit) in positive)]
                             for lit in meta["binary"][1:]]}
    coloring = [colors[0]] * n
    if size > 1:
        for lit in model_lits:
            if 0 < lit <= n * size:
                x, color = divmod(lit - 1, size)
                coloring[x] = colors[color]
    return {"coloring": coloring}
