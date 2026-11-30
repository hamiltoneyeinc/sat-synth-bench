"""Deterministic SAT encoding for additive_comb."""

from itertools import combinations, permutations
from math import gcd


def _profile(rules, n):
    equations, ratios = set(), set()
    length = 0
    for rule in rules:
        ap = rule["ap_len"]
        if 3 <= ap <= n and (not length or ap < length):
            length = ap
        a, b, c = rule["eq"]
        if min(a, b, c) <= 0:
            continue
        g = gcd(gcd(a, b), c)
        a, b = sorted((a // g, b // g))
        c //= g
        if not rule["distinct"]:
            if a + b == c:
                return None  # Every point is a forbidden singleton.
            for u, v in ((c, a + b), (b, c - a), (a, c - b)):
                if v > 0:
                    g = gcd(u, v)
                    low, high = sorted((u // g, v // g))
                    if high <= n:
                        ratios.add((low, high))
        if n >= 3 and 2 * a + b <= c * n and c <= a * (n - 1) + b * n:
            if a + b != c or c < n:
                equations.add((a, b, c))
    if length == 3:
        equations.add((1, 1, 2))
        length = 0
    # A balanced equation fits in every AP with offsets 0, b, c.
    if length and any(a + b == c and c < length for a, b, c in equations):
        length = 0
    return tuple(sorted(equations)), tuple(sorted(ratios)), length


def _groups(rules, n, k):
    by_color = {}
    for rule in rules:
        color = rule["color"]
        if 0 <= color < k:
            by_color.setdefault(color, []).append(rule)
    groups = {}
    free = ((), (), 0)
    for color in sorted(by_color):
        profile = _profile(by_color[color], n)
        if profile is not None:
            members = groups.setdefault(profile, [])
            if len(members) < (1 if profile == free else n):
                members.append(color)
    if len(by_color) < k and free not in groups:
        color = next(c for c in range(len(by_color) + 1) if c not in by_color)
        groups[free] = [color]
    # If all colors forbid singletons, keep one and encode its constraints.
    return groups or {None: [0]}


def _patterns(equations, n):
    balanced, general = [], []
    for a, b, c in equations:
        if a + b == c:
            balanced.append((c, a))
            if a != b:
                balanced.append((c, b))
            continue
        for p, q, r in sorted(set(permutations((a, b, -c)))):
            # Substitute x=t, y=t+u, z=t+u+v with t, u, v positive.
            coefficients = (p + q + r, q + r, r)
            if min(coefficients) >= 0 or max(coefficients) <= 0:
                continue
            if q < 0:
                p, q, r = -p, -q, -r
            g = gcd(p, q)
            if g <= n:
                step = q // g
                residue = -r * pow(p // g, -1, step) % step if step > 1 else 0
                general.append((p, q, -r, p + q, g, step, residue))
    return balanced, general


def _pairs(end, balanced, general):
    for span, offset in balanced:
        for d in range(1, (end - 1) // span + 1):
            yield end - span * d, end - offset * d
    for p, q, c, total, g, step, residue in general:
        # The normalized coefficients give gcd(c, g) == 1.
        if end % g:
            continue
        rhs = c * end
        lower, upper = 1, end - 2
        bound = rhs - q * (end - 1)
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
        if lower <= upper:
            first = lower + (residue * (end // g) - lower) % step
            for x in range(first, upper + 1, step):
                yield x, (rhs - p * x) // q


def _forbid(profile, slots, rows, clauses, weights):
    if profile is None:
        clauses.extend([-row[slot]] for row in rows[1:] for slot in slots)
        return

    def emit(points):
        members = [rows[x] for x in points]
        clauses.extend([-row[slot] for row in members] for slot in slots)
        if weights is not None:
            weight = len(slots) * {2: 8, 3: 3}.get(len(points), 1)
            for x in points:
                weights[x] += weight

    n = len(rows) - 1
    equations, ratios, length = profile
    edges = set()
    for low, high in ratios:
        for scale in range(1, n // high + 1):
            edge = low * scale, high * scale
            edges.add(edge)
            emit(edge)
    balanced, general = _patterns(equations, n)
    count = len(balanced) + len(general)
    short_ap = 0 < length <= 12
    if not (count or length):
        return
    for end in range(3, n + 1):
        seen = set() if count > 1 or (count and short_ap) else None
        for x, y in _pairs(end, balanced, general):
            if edges and ((x, y) in edges or (x, end) in edges or (y, end) in edges):
                continue
            if seen is not None:
                if (x, y) in seen:
                    continue
                seen.add((x, y))
            emit((x, y, end))
        if length:
            for d in range(1, (end - 1) // (length - 1) + 1):
                ap = tuple(range(end - (length - 1) * d, end + 1, d))
                if short_ap and edges and any(edge in edges for edge in combinations(ap, 2)):
                    continue
                if short_ap and seen and any(pair in seen for pair in combinations(ap[:-1], 2)):
                    continue
                emit(ap)


def _amo(row, clauses, fresh):
    if len(row) <= 6:
        clauses.extend([-a, -b] for a, b in combinations(row, 2))
        return
    previous = fresh()
    clauses.append([-row[0], previous])
    for lit in row[1:-1]:
        current = fresh()
        clauses.extend(([-lit, current], [-previous, current], [-lit, -previous]))
        previous = current
    clauses.append([-row[-1], -previous])


def _precedence(rows, order, slots, clauses, fresh):
    for rank in range(1, len(slots)):
        slot = slots[rank]
        clauses.extend([-rows[x][slot]] for x in order[:rank])
        if rank >= len(order) or (rank == 1 and len(slots) == len(rows[1])):
            continue
        seen = rows[order[rank - 1]][slot - 1]
        for i in range(rank, len(order)):
            row = rows[order[i]]
            clauses.append([-row[slot], seen])
            if i + 1 < len(order):
                current = fresh()
                lit = row[slot - 1]
                clauses.extend(([-seen, current], [-lit, current], [-current, seen, lit]))
                seen = current


def _reflect(rows, pairs, center, blocks, clauses, fresh):
    width = len(rows[1])
    identity = list(range(width))
    maps = [identity]
    if width <= 6:
        for block in blocks:
            for i, j in combinations(block, 2):
                if center and len(block) == width and i == 0:
                    continue
                swap = identity[:]
                swap[i], swap[j] = j, i
                maps.append(swap)
    # Each comparison uses a prefix of the same center-out order as precedence.
    # The lexicographic orbit minimum satisfies every comparison.
    for mapping in maps[:7]:
        prefix = []
        if center and mapping is not identity:
            fixed = [rows[center][i] for i in identity if mapping[i] == i]
            if not fixed:
                continue
            guard = fixed[0] if len(fixed) == 1 else fresh()
            if len(fixed) > 1:
                clauses.extend([-lit, guard] for lit in fixed)
            prefix = [-guard]
        limit = 128 if width == 2 else (40 if mapping is identity else 12)
        selected = pairs[:limit]
        for index, (x, y) in enumerate(selected):
            left = rows[x]
            right = [rows[y][i] for i in mapping]
            if width == 2:
                a, b = left[1], right[1]
                clauses.append(prefix + [-a, b])
            else:
                clauses.extend(prefix + [-left[i], -right[j]]
                               for i in range(1, width) for j in range(i))
            if index + 1 < len(selected):
                tied = fresh()
                if width == 2:
                    clauses.extend((prefix + [-a, tied], prefix + [b, tied]))
                else:
                    clauses.extend(prefix + [-a, -b, tied] for a, b in zip(left, right))
                prefix = [-tied]


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n, k = instance["N"], instance["k"]
    if n <= 0:
        return 0, [], {"colors": []}
    if k <= 0:
        return 1, [[1], [-1]], {"colors": []}

    groups = _groups(instance["rules"], n, k)
    colors = [color for group in groups.values() for color in group]
    width = len(colors)
    clauses = []
    nvars = n if width == 2 else n * width

    def fresh():
        nonlocal nvars
        nvars += 1
        return nvars

    if width == 2:
        rows = [[]] + [[-x, x] for x in range(1, n + 1)]
    else:
        rows = [[]] + [list(range(base + 1, base + width + 1))
                       for base in range(0, nvars, width)]
        for row in rows[1:]:
            clauses.append(row)
            _amo(row, clauses, fresh)

    reflection = n > 1 and 1 < width <= 16 and all(
        profile is None or (not profile[1] and all(a + b == c for a, b, c in profile[0]))
        for profile in groups
    )
    weights = [0] * (n + 1) if not reflection and any(len(g) > 1 for g in groups.values()) else None
    blocks = []
    offset = 0
    for profile, group in groups.items():
        slots = range(offset, offset + len(group))
        blocks.append(slots)
        _forbid(profile, slots, rows, clauses, weights)
        offset = slots.stop

    order = []
    if reflection:
        center = n // 2 + 1 if n % 2 else 0
        pairs = [(x, n + 1 - x) for x in range(n // 2, max(0, n // 2 - 128), -1)]
        order = ([center] if center else []) + [x for pair in pairs for x in pair]
    elif weights is not None:
        order = sorted(range(1, n + 1), key=lambda x: (-weights[x], x))
    for slots in blocks:
        if len(slots) > 1:
            _precedence(rows, order[:256], slots, clauses, fresh)
    if reflection:
        _reflect(rows, pairs, center, blocks, clauses, fresh)
    return nvars, clauses, {"colors": colors}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    n, colors = instance["N"], meta["colors"]
    width = len(colors)
    if n <= 0:
        return {"coloring": []}
    if width == 1:
        return {"coloring": [colors[0]] * n}
    positive = {lit for lit in model_lits if lit > 0}
    if width == 2:
        return {"coloring": [colors[x in positive] for x in range(1, n + 1)]}
    return {"coloring": [
        next(color for slot, color in enumerate(colors, 1) if base + slot in positive)
        for base in range(0, n * width, width)
    ]}
