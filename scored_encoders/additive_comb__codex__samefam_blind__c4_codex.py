from itertools import combinations
from math import gcd, isqrt

_FREE = (0, (), ())
_BLOCKED = (1, (), ())


def _profile(n, rules):
    length = 0
    equations, ratios = set(), set()
    for rule in rules:
        ap = rule["ap_len"]
        if 3 <= ap <= n:
            length = min(length or ap, ap)
        a, b, c = rule["eq"]
        if min(a, b, c) <= 0:
            continue
        divisor = gcd(a, b, c)
        a, b = sorted((a // divisor, b // divisor))
        c //= divisor
        if a + b == c:
            if not rule["distinct"]:
                return _BLOCKED
            if c >= n:
                continue
            if a == b:
                length = 3
                continue
        elif not rule["distinct"]:
            for p, q in ((a + b, c), (a, c - b), (b, c - a)):
                if q > 0:
                    divisor = gcd(p, q)
                    lo, hi = sorted((p // divisor, q // divisor))
                    if hi <= n:
                        ratios.add((lo, hi))
        if n >= 3 and 2 * a + b <= c * n and c <= a * (n - 1) + b * n:
            equations.add((a, b, c))
    if length and any(a + b == c and c < length for a, b, c in equations):
        length = 0
    return length, tuple(sorted(equations)), tuple(sorted(ratios))


def _groups(n, k, rules):
    by_color = {}
    for rule in rules:
        color = rule["color"]
        if 0 <= color < k:
            by_color.setdefault(color, []).append(rule)
    groups = {}
    for color, rules in sorted(by_color.items()):
        profile = _profile(n, rules)
        if profile != _BLOCKED:
            members = groups.setdefault(profile, [])
            if len(members) < (1 if profile == _FREE else n):
                members.append(color)
    if len(by_color) < k and _FREE not in groups:
        groups[_FREE] = [next(color for color in range(k) if color not in by_color)]
    return sorted(groups.items(), key=lambda job: job[1][0]) or [(_BLOCKED, [0])]


def _triples(n, equation):
    a, b, c = equation
    if a + b == c:
        for step in range(1, (n - 1) // c + 1):
            span = c * step
            for first in range(1, n - span + 1):
                yield first, first + a * step, first + span
                if a != b:
                    yield first, first + b * step, first + span
        return

    # For p*x + q*y + r*z = 0, gcd(q, r) divides x after normalization.
    systems = ((-c, a, b),) if a == b else ((a, b, -c), (b, a, -c), (-c, a, b))
    best = None
    for p, q, r in systems:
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
        if best is None or last - first < best[0]:
            best = last - first, p, q, r, divisor, r_lo, r_hi, first, last
    _, p, q, r, divisor, r_lo, r_hi, first, last = best
    step = abs(r) // divisor
    residue = (-p * pow(q // divisor, -1, step)) % step if step > 1 else 0
    for t in range(first, last + 1):
        x = divisor * t
        base = -p * x
        lo = max(1, (base - r_hi + q - 1) // q)
        hi = min(n, (base - r_lo) // q)
        if a == b:
            hi = min(hi, (base - 1) // (q + r))
        start = lo + (residue * t - lo) % step
        for y in range(start, hi + 1, step):
            z = (base - q * y) // r
            if x != y and x != z and y != z:
                yield tuple(sorted((x, y, z)))


def _has_pair(x, y, z, pairs):
    return (x, y) in pairs or (x, z) in pairs or (y, z) in pairs


def _progressions(n, length, columns, pairs, append, fresh):
    batch = min(32, max(8, isqrt(length)))
    for step in range(1, (n - 1) // (length - 1) + 1):
        span = (length - 1) * step
        starts = n - span
        if length < 16:
            for x in range(1, starts + 1):
                if length == 3 and pairs and _has_pair(x, x + step, x + span, pairs):
                    continue
                for column in columns:
                    clause = column[x:x + span + 1:step]
                    if 0 in clause:
                        break
                    append(clause)
            continue
        for first in range(1, min(step, starts) + 1):
            line = range(first, n + 1, step)
            windows = len(line) - length + 1
            for offset in range(0, windows, batch):
                count = min(batch, windows - offset)
                lo, hi = line[offset], line[offset + length + count - 2]
                for column in columns:
                    segment = column[lo:hi + 1:step]
                    if count < 5:
                        for shift in range(count):
                            clause = segment[shift:shift + length]
                            if 0 not in clause:
                                append(clause)
                        continue
                    core = segment[count - 1:length]
                    if 0 in core:
                        break
                    # A monochromatic common core forces the shared variable.
                    common = fresh()
                    append([*core, common])
                    for shift in range(count):
                        fringe = segment[shift:count - 1] + segment[length:length + shift]
                        if 0 not in fringe:
                            append([-common, *fringe])


def _forbid(n, profile, columns, clauses, fresh):
    length, equations, ratios = profile
    if profile == _BLOCKED:
        clauses.extend([lit] for lit in columns[0][1:])
        return
    pairs = {
        (t * lo, t * hi)
        for lo, hi in ratios
        for t in range(1, n // hi + 1)
    }
    for x, y in sorted(pairs):
        for column in columns:
            if not (column[x] and column[y]):
                break
            clauses.append([column[x], column[y]])
    seen = set() if (
        len(equations) > 1 or any(a < b and a < c != a + b for a, b, c in equations)
    ) else None
    for equation in equations:
        for edge in _triples(n, equation):
            x, y, z = edge
            if length == 3 and x + z == 2 * y:
                continue
            if pairs and _has_pair(x, y, z, pairs):
                continue
            if seen is not None:
                if edge in seen:
                    continue
                seen.add(edge)
            for column in columns:
                if not (column[x] and column[y] and column[z]):
                    break
                clauses.append([column[x], column[y], column[z]])
    if length:
        _progressions(n, length, columns, pairs, clauses.append, fresh)


def _reflection(columns, pairs, clauses, fresh, guard=0, flip=False):
    prefix = [-guard] if guard else []
    for i, (x, y) in enumerate(pairs):
        left = [column[x] for column in columns]
        right = [column[y] for column in columns]
        if flip:
            right.reverse()
        for rank, a in enumerate(left):
            if a:
                clauses.extend(prefix + [a, b] for b in right[:rank] if b)
        if i + 1 < len(pairs):
            equal = fresh()
            clauses.extend(prefix + [a, b, equal] for a, b in zip(left, right) if a and b)
            prefix = [-equal]


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n, k = instance["N"], instance["k"]
    if k <= 0:
        return 1, [[1], [-1]], {"colors": []}
    if n <= 0:
        return 0, [], {"colors": []}
    jobs = _groups(n, k, instance["rules"])
    colors = [color for _, members in jobs for color in members]
    width = len(colors)
    reflect = 1 < width <= 6 and all(
        length != 1 and not ratios and all(a + b == c for a, b, c in equations)
        for (length, equations, ratios), _ in jobs
    )
    pairs = [(x, n + 1 - x) for x in range(n // 2, 0, -1)] if reflect else []
    order = list(range(1, n + 1))
    if reflect:
        order = [(n + 1) // 2] if n % 2 else []
        order.extend(x for pair in pairs for x in pair)
    ranks = [rank for _, members in jobs for rank in range(len(members))]
    clauses = []
    nvars = 0

    def fresh():
        nonlocal nvars
        nvars += 1
        return nvars

    if width == 2:
        columns = [list(range(0, -n - 1, -1)), list(range(n + 1))]
        nvars = n
        if len(jobs) == 1:
            clauses.append([order[0]])
    else:
        columns = []
        for rank in ranks:
            column = [0] * (n + 1)
            for x in order[rank:]:
                column[x] = -fresh()
            columns.append(column)
        for x in order:
            row = [column[x] for column in columns if column[x]]
            clauses.append([-lit for lit in row])
            if len(row) <= 6:
                clauses.extend([a, b] for a, b in combinations(row, 2))
            else:
                prefix = fresh()
                clauses.append([row[0], prefix])
                for lit in row[1:-1]:
                    following = fresh()
                    clauses.extend(([lit, following], [-prefix, following], [lit, -prefix]))
                    prefix = following
                clauses.append([row[-1], -prefix])

    offset = 0
    for profile, members in jobs:
        group = columns[offset:offset + len(members)]
        _forbid(n, profile, group, clauses, fresh)
        if width > 2:
            first_rank = 2 if len(group) == width else 1
            for rank in range(first_rank, len(group)):
                before, after = group[rank - 1:rank + 1]
                support = []
                for i in range(rank, n):
                    support.append(-before[order[i - 1]])
                    clauses.append([after[order[i]], *support])
                    if len(support) == 4 and i + 1 < n:
                        prefix = fresh()
                        clauses.append([-prefix, *support])
                        clauses.extend([-lit, prefix] for lit in support)
                        support = [prefix]
        offset += len(members)
    if reflect:
        if width == 2 and len(jobs) == 1 and n % 2 == 0:
            # Swap colors after reflection when the center colors differ.
            center = n // 2 + 1
            _reflection(columns, pairs[1:], clauses, fresh, center)
            _reflection(columns, pairs[1:], clauses, fresh, -center, flip=True)
        else:
            _reflection(columns, pairs, clauses, fresh)
    return nvars, clauses, {"colors": colors, "order": order, "ranks": ranks}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    n = instance["N"]
    colors = meta["colors"]
    if len(colors) <= 1:
        return {"coloring": colors * n}
    positive = {lit for lit in model_lits if lit > 0}
    if len(colors) == 2:
        return {"coloring": [colors[0 if x in positive else 1] for x in range(1, n + 1)]}
    coloring = [colors[0]] * n
    var = 0
    for color, rank in zip(colors, meta["ranks"]):
        for x in meta["order"][rank:]:
            var += 1
            if var in positive:
                coloring[x - 1] = color
    return {"coloring": coloring}
