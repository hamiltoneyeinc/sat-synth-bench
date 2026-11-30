"""SAT encoding of graph-constrained constant-weight codes.

Coordinate indices in forbid_pairs are zero-based.
"""

from itertools import combinations
from math import comb, isqrt


class _CNF:
    def __init__(self):
        self.nvars = 0
        self.clauses = []

    def new(self, count):
        start = self.nvars + 1
        self.nvars += count
        return list(range(start, self.nvars + 1))

    def unary(self, literals, limit, both):
        """Build truncated unary count thresholds with a balanced totalizer."""
        if len(literals) == 1:
            return literals
        mid = len(literals) // 2
        left = self.unary(literals[:mid], limit, both)
        right = self.unary(literals[mid:], limit, both)
        size = min(limit, len(literals))
        out = self.new(size)
        for i in range(len(left) + 1):
            prefix = [-left[i - 1]] if i else []
            for j in range(max(0, 1 - i), min(len(right), size - i) + 1):
                suffix = [-right[j - 1]] if j else []
                self.clauses.append(prefix + suffix + [out[i + j - 1]])
            if both:
                prefix = [left[i]] if i < len(left) else []
                for j in range(min(len(right), size - 1 - i) + 1):
                    suffix = [right[j]] if j < len(right) else []
                    self.clauses.append([-out[i + j]] + prefix + suffix)
        return out

    def at_most(self, literals, k):
        n = len(literals)
        if k >= n:
            return
        if k == 0:
            self.clauses.extend([-x] for x in literals)
        elif k == n - 1:
            self.clauses.append([-x for x in literals])
        elif k == 1:
            if n <= 6:
                self.clauses.extend([-x, -y] for x, y in combinations(literals, 2))
            else:
                side = isqrt(n - 1) + 1
                row = self.new((n + side - 1) // side)
                col = self.new(side)
                for index, x in enumerate(literals):
                    i, j = divmod(index, side)
                    self.clauses.extend(([-x, row[i]], [-x, col[j]]))
                self.at_most(row, 1)
                self.at_most(col, 1)
        elif k > n // 2:
            out = self.unary([-x for x in literals], n - k, True)
            self.clauses.append([out[-1]])
        else:
            out = self.unary(literals, k + 1, False)
            self.clauses.append([-out[-1]])

    def exact(self, literals, k, upper=None):
        n = len(literals)
        if upper is None and k > n // 2:
            literals, k = [-x for x in literals], n - k
        if k == 0:
            self.at_most(literals, 0)
        elif k == 1 and upper is None:
            self.clauses.append(literals)
            self.at_most(literals, 1)
        else:
            out = self.unary(literals, k + 1, True)
            self.clauses.append([out[k - 1]])
            if k < n:
                self.clauses.append([-out[k]])
            if upper is not None:
                self.clauses.append([-out[upper]])
                if upper < k - 1:
                    self.clauses.append([-out[k - 1], out[upper]])


def _lex(cnf, left, right, strict=False):
    """Require left to precede right in descending lexicographic order."""
    gate = []
    last = len(left) - 1
    for i, (a, b) in enumerate(zip(left, right)):
        if i == last and strict:
            cnf.clauses.extend((gate + [a], gate + [-b]))
        else:
            cnf.clauses.append(gate + [a, -b])
            if i < last:
                following, = cnf.new(1)
                cnf.clauses.extend((gate + [a, following], gate + [-b, following]))
                gate = [-following]


def _column_cap(limit, length, weight, overlap):
    """Bound the size of a subfamily after deleting its fixed coordinates."""
    if not 0 <= weight <= length:
        return 0
    if overlap < 0:
        return 1
    if length == 0:
        return limit
    low, high = 1, limit
    while low < high:
        count = (low + high + 1) // 2
        q, r = divmod(count * weight, length)
        # Balanced coordinate counts minimize the sum of pair intersections.
        collisions = length * q * (q - 1) // 2 + r * q
        if collisions > overlap * count * (count - 1) // 2:
            high = count - 1
        else:
            low = count
    return low


def _packing(cnf, n, weight, overlap, count, edges, flip):
    """Use a bounded candidate encoding when subset packing is smaller."""
    if count < 4 or not 0 < overlap < weight - 1 or n > 40:
        return None
    total = comb(n, weight)
    width = comb(weight, overlap + 1)
    if total < count or total > 6000 or total * width > 80000:
        return None
    if total * (width + min(count, 12)) > 5 * count * (count - 1) * n * (overlap + 1):
        return None

    masks = [(1 << i) | (1 << j) for i, j in edges]
    polarity = (1 << n) - 1 if flip else 0
    supports = []
    for support in combinations(range(n), weight):
        ones = polarity ^ sum(1 << j for j in support)
        if all((ones & edge) != edge for edge in masks):
            supports.append(support)
    if len(supports) < count:
        return None

    selected = cnf.new(len(supports))
    buckets = {}
    for x, support in zip(selected, supports):
        for subset in combinations(support, overlap + 1):
            buckets.setdefault(subset, []).append(x)
    incidence = [0] * n
    for subset, members in buckets.items():
        cnf.at_most(members, 1)
        for j in subset:
            incidence[j] += 1

    per_coordinate = comb(weight - 1, overlap)
    upper = min(len(buckets) // width,
                sum(c // per_coordinate for c in incidence) // weight)
    slack = len(buckets) - count * width
    if count > upper:
        cnf.exact(selected, count, upper)
    elif slack == 0:
        cnf.clauses.extend(buckets.values())
    elif slack <= 8 and slack * len(buckets) <= 30000:
        occupied = cnf.new(len(buckets))
        for x, members in zip(occupied, buckets.values()):
            cnf.clauses.append([-x] + members)
        cnf.at_most([-x for x in occupied], slack)
    else:
        cnf.exact(selected, count)
    if not edges:
        cnf.clauses.append([selected[0]])
    return supports


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    count = instance["M"]
    if count == 0:
        return 0, [], {"coordinates": [], "flip": 0}

    pairs = instance["forbid_pairs"]
    blocked = {i for i, j in pairs if i == j}
    coordinates = [j for j in range(instance["N"]) if j not in blocked]
    index = {j: i for i, j in enumerate(coordinates)}
    n = len(coordinates)
    original_weight = instance["w"]
    if count < 0 or not 0 <= original_weight <= n:
        return 1, [[1], [-1]], {}
    flip = int(original_weight > n - original_weight)
    weight = n - original_weight if flip else original_weight
    distance = max(1, (instance["d_min"] + 1) // 2)
    overlap = weight - distance
    if count > 1 and overlap < 0:
        return 1, [[1], [-1]], {}

    edges = sorted({tuple(sorted((index[i], index[j]))) for i, j in pairs
                    if i in index and j in index})
    meta = {"coordinates": coordinates, "flip": flip}
    cnf = _CNF()
    supports = _packing(cnf, n, weight, overlap, count, edges, flip)
    if supports is not None:
        meta["supports"] = supports
        return cnf.nvars, cnf.clauses, meta

    rows = [cnf.new(n) for _ in range(count)]
    claus = cnf.clauses
    sign = 1 if flip else -1
    neighbors = [set() for _ in coordinates]
    for i, j in edges:
        neighbors[i].add(j)
        neighbors[j].add(i)
    for row in rows:
        cnf.exact(row, weight)
        claus.extend([sign * row[i], sign * row[j]] for i, j in edges)
    if not edges:
        claus.extend([x] for x in rows[0][:weight])
        claus.extend([-x] for x in rows[0][weight:])
        if count > 1:
            claus.extend([-x] for x in rows[1][overlap:weight])
            claus.extend([x] for x in rows[1][weight:weight + distance])

    if count > 1:
        # The last bit is determined by the preceding bits and the row weight.
        for left, right in zip(rows, rows[1:]):
            _lex(cnf, left[:-1], right[:-1], strict=True)

        for j, adjacent in enumerate(neighbors):
            column = [row[j] for row in rows]
            for value in (0, 1):
                pinned = len(adjacent) if value != flip else 0
                ones = value + flip * pinned
                cap = _column_cap(count, n - 1 - pinned, weight - ones, overlap - ones)
                cnf.at_most(column if value else [-x for x in column], cap)

        # Strict row order handles distance two. Column AMOs handle zero overlap.
        if distance > 1 and overlap > 0:
            for i, left in enumerate(rows):
                for j in range(i + 1, count):
                    right = rows[j]
                    if i == 0 and not edges:
                        cnf.at_most(right[:weight], overlap)
                    else:
                        common = cnf.new(n)
                        claus.extend([-a, -b, z] for a, b, z in zip(left, right, common))
                        cnf.at_most(common, overlap)

    # Equal open or closed neighborhoods permit coordinate transpositions.
    # A row-major lexicographic maximum satisfies both row and column orders.
    for closed in (False, True):
        groups = {}
        for j, adjacent in enumerate(neighbors):
            signature = frozenset(adjacent | {j} if closed else adjacent)
            groups.setdefault(signature, []).append(j)
        for group in groups.values():
            for i, j in zip(group, group[1:]):
                _lex(cnf, [row[i] for row in rows], [row[j] for row in rows])

    return cnf.nvars, claus, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positive = {x for x in model_lits if x > 0}
    coordinates = meta["coordinates"]
    flip = meta["flip"]
    n = len(coordinates)
    count = instance["M"]
    if "supports" in meta:
        supports = (s for x, s in enumerate(meta["supports"], 1) if x in positive)
    else:
        supports = ([j for j in range(n) if r * n + j + 1 in positive]
                    for r in range(count))
    default = [0] * instance["N"]
    for j in coordinates:
        default[j] = flip
    codewords = []
    for support in supports:
        word = default.copy()
        for j in support:
            word[coordinates[j]] = 1 - flip
        codewords.append(word)
        if len(codewords) == count:
            break
    return {"codewords": codewords}
