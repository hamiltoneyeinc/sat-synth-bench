"""SAT encoding for graph-constrained constant-weight binary codes."""

from itertools import combinations
from math import comb, isqrt


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    length = instance["N"]
    weight = instance["w"]
    count = instance["M"]
    forbidden = instance["forbid_pairs"]
    if count == 0:
        return 0, [], {"positions": [], "rows": []}

    blocked = {i for i, j in forbidden if i == j}
    positions = [i for i in range(length) if i not in blocked]
    width = len(positions)
    # A code of size M has M distinct words. Constant-weight distances are even.
    gap = max(1, (instance["d_min"] + 1) // 2)
    small_weight = min(weight, width - weight)
    overlap = small_weight - gap
    if count < 0 or small_weight < 0 or (count > 1 and overlap < 0):
        return 1, [[1], [-1]], {}

    index = {coordinate: i for i, coordinate in enumerate(positions)}
    edges = sorted({
        tuple(sorted((index[i], index[j])))
        for i, j in forbidden
        if i in index and j in index
    })
    neighbors = [set() for _ in positions]
    for i, j in edges:
        neighbors[i].add(j)
        neighbors[j].add(i)

    flipped = weight > width - weight
    one = 1
    nvars = one
    clauses = [[one]]

    def fresh(size):
        nonlocal nvars
        first = nvars + 1
        nvars += size
        return list(range(first, nvars + 1))

    def add(*literals):
        if one not in literals:
            clauses.append([lit for lit in literals if lit != -one] or [-one])

    def amo(literals):
        size = len(literals)
        if size <= 5:
            clauses.extend([-x, -y] for x, y in combinations(literals, 2))
        elif size < 25:
            ladder = fresh(size - 1)
            clauses.append([-literals[0], ladder[0]])
            for i in range(1, size - 1):
                x, before, after = literals[i], ladder[i - 1], ladder[i]
                clauses.extend(([-x, after], [-before, after], [-x, -before]))
            clauses.append([-literals[-1], -ladder[-1]])
        else:
            side = isqrt(size - 1) + 1
            horizontal = fresh((size + side - 1) // side)
            vertical = fresh(side)
            for i, x in enumerate(literals):
                clauses.extend(([-x, horizontal[i // side]],
                                [-x, vertical[i % side]]))
            amo(horizontal)
            amo(vertical)

    def cardinality(literals, lower, upper):
        size = len(literals)
        lower, upper = max(lower, 0), min(upper, size)
        if lower > upper:
            clauses.append([-one])
            return
        if lower == 0 and upper == size:
            return

        cost = upper if upper < size else lower
        flipped_cost = size - lower if lower else size - upper
        if flipped_cost < cost:
            literals = [-x for x in literals]
            lower, upper = size - upper, size - lower
        if upper == 0 or lower == size:
            sign = 1 if lower == size else -1
            clauses.extend([sign * x] for x in literals)
            return
        if lower == 1:
            clauses.append(list(literals))
            lower = 0
        if upper == size - 1:
            clauses.append([-x for x in literals])
            upper = size
        if upper == 1:
            amo(literals)
            return
        if lower == 0 and upper == size:
            return

        # Prefix thresholds obey out = above OR (x AND below).
        # Bounds supply constant thresholds and limit the live band.
        has_upper = upper < size
        limit = upper if has_upper else lower
        previous = []
        prev_low = prev_high = 0

        def previous_threshold(j):
            if j <= prev_low:
                return one if lower or j == 0 else -one
            if j > prev_high:
                return -one
            return previous[j - prev_low - 1]

        for i, x in enumerate(literals, 1):
            low = max(0, (lower or upper) - (size - i))
            high = min(i, limit)
            current = fresh(high - low)
            first = max(1, low if lower else low + 1)
            last = min(i, high + has_upper)
            for j in range(first, last + 1):
                above = previous_threshold(j)
                below = previous_threshold(j - 1)
                if j <= low:
                    out = one
                elif j > high:
                    out = -one
                else:
                    out = current[j - low - 1]
                if has_upper:
                    add(-above, out)
                    add(-x, -below, out)
                if lower:
                    add(-out, above, x)
                    add(-out, above, below)
            previous, prev_low, prev_high = current, low, high

    def descending(left, right, strict=False):
        if strict and not left:
            clauses.append([-one])
            return
        equal = one
        prefix = fresh(max(0, len(left) - 1))
        prefix.append(-one if strict else one)
        for x, y, following in zip(left, right, prefix):
            add(-equal, x, -y)
            add(-equal, x, following)
            add(-equal, -y, following)
            if abs(following) != one:
                add(-following, equal)
                add(-following, -x, y)
            equal = following

    def capacity(size, selected):
        """Upper bound for a projected constant-weight code."""
        if selected < 0 or selected > size:
            return 0
        selected = min(selected, size - selected)
        if selected < gap:
            return 1

        # Cauchy-Schwarz bounds the sum of squared column occupancies.
        denominator = selected * selected - size * (selected - gap)
        limit = min(count, size * gap // denominator) if denominator > 0 else count

        # Count incidences with coordinates, starting at disjoint supports.
        zeros = size - selected
        bound = (zeros + gap) // gap
        for level in range(gap + 1, selected + 1):
            if bound >= limit:
                break
            bound = (zeros + level) * bound // level
        return min(bound, limit)

    rows = [fresh(width) for _ in range(count)]
    for row in rows:
        cardinality(row, small_weight, small_weight)
        sign = 1 if flipped else -1
        clauses.extend([sign * row[i], sign * row[j]] for i, j in edges)

    # Equal open or closed neighborhoods permit coordinate transpositions.
    open_classes, closed_classes = {}, {}
    for i, adjacent in enumerate(neighbors):
        open_classes.setdefault(frozenset(adjacent), []).append(i)
        closed_classes.setdefault(frozenset(adjacent | {i}), []).append(i)
    groups = list(open_classes.values()) + list(closed_classes.values())
    anchored = count > 1 and any(len(group) == width for group in groups)
    free_rows = rows[1:] if anchored else rows
    if anchored:
        clauses.extend(
            [x if i < small_weight else -x] for i, x in enumerate(rows[0])
        )

    # A lexicographically maximal row-major matrix satisfies both orders.
    for group in groups:
        for i, j in zip(group, group[1:]):
            if anchored and i < small_weight <= j:
                continue
            descending([row[i] for row in free_rows],
                       [row[j] for row in free_rows])

    if count > 1:
        # The suffix after this prefix is too short to supply the distance.
        prefix_length = width - 2 * gap + 1
        for left, right in zip(free_rows, free_rows[1:]):
            descending(left[:prefix_length], right[:prefix_length], strict=True)

        degree_bounds = {}
        for i, adjacent in enumerate(neighbors):
            degree = len(adjacent)
            if degree not in degree_bounds:
                # An original 1 fixes all neighboring coordinates to 0.
                if flipped:
                    ones = capacity(width - 1, small_weight - 1)
                    zeros = capacity(width - 1 - degree, small_weight - degree)
                else:
                    ones = capacity(width - 1 - degree, small_weight - 1)
                    zeros = capacity(width - 1, small_weight)
                degree_bounds[degree] = ones, zeros
            ones, zeros = degree_bounds[degree]
            fixed_one = int(anchored and i < small_weight)
            cardinality([row[i] for row in free_rows],
                        count - zeros - fixed_one, ones - fixed_one)

        if anchored and overlap > 0:
            for row in free_rows:
                cardinality(row[:small_weight], 0, overlap)

        # Column capacities enforce disjointness at overlap zero.
        # Strict row order supplies distance two when gap is one.
        if overlap > 0 and gap > 1 and len(free_rows) > 1:
            free_count = len(free_rows)
            pair_cost = (free_count - 1) * width * (3 + max(3, 2 * min(overlap, gap)))
            use_subsets = overlap <= 2 and 8 * comb(width, overlap + 1) <= pair_cost
            if use_subsets:
                # Each occupied (overlap + 1)-subset belongs to at most one row.
                for subset in combinations(range(width), overlap + 1):
                    if not flipped and any(j in neighbors[i] for i, j in combinations(subset, 2)):
                        continue
                    occupied = fresh(free_count)
                    for row, marker in zip(free_rows, occupied):
                        clauses.append([-row[i] for i in subset] + [marker])
                    amo(occupied)
            else:
                use_overlap = overlap <= gap
                for left, right in combinations(free_rows, 2):
                    markers = fresh(width)
                    for x, y, marker in zip(left, right, markers):
                        y = y if use_overlap else -y
                        clauses.extend(([-x, -y, marker], [-marker, x], [-marker, y]))
                    if use_overlap:
                        cardinality(markers, 0, overlap)
                    else:
                        cardinality(markers, gap, width)

    if flipped:
        rows = [[-x for x in row] for row in rows]
    return nvars, clauses, {"positions": positions, "rows": rows}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positive = {literal for literal in model_lits if literal > 0}
    codewords = []
    for row in meta["rows"]:
        word = [0] * instance["N"]
        for coordinate, literal in zip(meta["positions"], row):
            word[coordinate] = int((abs(literal) in positive) == (literal > 0))
        codewords.append(word)
    return {"codewords": codewords}
