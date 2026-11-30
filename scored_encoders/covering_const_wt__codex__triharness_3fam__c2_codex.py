"""SAT encoding for graph-constrained constant-weight binary codes."""

from itertools import combinations
from math import comb


class _CNF:
    def __init__(self, nvars):
        self.nvars = nvars
        self.clauses = []

    def new(self, count):
        start = self.nvars + 1
        self.nvars += count
        return range(start, self.nvars + 1)

    def amo(self, lits):
        if len(lits) <= 5:
            self.clauses.extend([-a, -b] for a, b in combinations(lits, 2))
            return
        prev = lits[0]
        for lit, prefix in zip(lits[1:-1], self.new(len(lits) - 2)):
            self.clauses.extend(([-prev, -lit], [-prev, prefix], [-lit, prefix]))
            prev = prefix
        self.clauses.append([-prev, -lits[-1]])

    def _upper_merge(self, left, right, count, guard):
        # Child thresholds summing to count imply the parent threshold.
        add = self.clauses.append
        if count <= len(right):
            add(guard + [-right[count - 1]])
        first = max(1, count - len(right))
        last = min(len(left), count - 1)
        for i in range(first, last + 1):
            add(guard + [-left[i - 1], -right[count - i - 1]])
        if count <= len(left):
            add(guard + [-left[count - 1]])

    def _lower_merge(self, left, right, count, guard):
        # Every split of count - 1 must be exceeded by one of the children.
        add = self.clauses.append
        first = max(0, count - 1 - len(right))
        last = min(len(left), count - 1)
        for i in range(first, last + 1):
            j = count - 1 - i
            clause = guard.copy()
            if i < len(left):
                clause.append(left[i])
            if j < len(right):
                clause.append(right[j])
            add(clause)

    def _split(self, lits, limit, upper, lower):
        mid = len(lits) // 2
        return (
            self._unary(lits[:mid], limit, upper, lower),
            self._unary(lits[mid:], limit, upper, lower),
        )

    def _unary(self, lits, limit, upper, lower):
        if len(lits) == 1:
            return lits
        left, right = self._split(lits, limit, upper, lower)
        out = self.new(min(len(lits), limit))
        for count, lit in enumerate(out, 1):
            if upper:
                self._upper_merge(left, right, count, [lit])
            if lower:
                self._lower_merge(left, right, count, [-lit])
        return out

    def exact(self, lits, weight):
        if weight == 1:
            self.clauses.append(list(lits))
            self.amo(lits)
            return
        left, right = self._split(lits, weight + 1, True, True)
        self._upper_merge(left, right, weight + 1, [])
        self._lower_merge(left, right, weight, [])

    def at_most(self, lits, bound):
        if bound == 1:
            self.amo(lits)
            return
        left, right = self._split(lits, bound + 1, True, False)
        self._upper_merge(left, right, bound + 1, [])

    def at_least(self, lits, bound):
        left, right = self._split(lits, bound, False, True)
        self._lower_merge(left, right, bound, [])

    def lex(self, left, right, strict=False):
        if not left:
            return
        add = self.clauses.append
        guard = []
        for a, b, follow in zip(left[:-1], right[:-1], self.new(len(left) - 1)):
            add(guard + [a, -b])
            add(guard + [a, follow])
            add(guard + [-b, follow])
            guard = [-follow]
        if strict:
            add(guard + [left[-1]])
            add(guard + [-right[-1]])
        else:
            add(guard + [left[-1], -right[-1]])


def _twin_groups(n, edges):
    neighbors = [[] for _ in range(n)]
    for i, j in edges:
        neighbors[i].append(j)
        neighbors[j].append(i)
    for closed in (False, True):
        groups = {}
        for i, adjacent in enumerate(neighbors):
            key = tuple(sorted(adjacent + [i])) if closed else tuple(adjacent)
            groups.setdefault(key, []).append(i)
        for group in groups.values():
            if len(group) > 1:
                yield group


def _amo_size(n):
    return n * (n - 1) // 2 if n <= 5 else 3 * n - 5


def _distance(cnf, rows, n, weight, delta, anchored, edges, flip):
    bound = weight - delta
    if bound == 0:
        for column in zip(*rows):
            cnf.amo(column)
        return
    if delta == 1:
        return  # Strict row order already enforces the required distance.

    if anchored:
        for row in rows[1:]:
            cnf.at_most(row[:weight], bound)
        rows = rows[1:]
    count = len(rows)
    if count < 2:
        return

    # Sharing a subset of size bound + 1 violates the overlap bound.
    size = bound + 1
    if size <= 3:
        subsets = comb(n, size)
        if size == 2 and not flip:
            subsets -= len(edges)
        pair_cost = n + (_amo_size(n) if size == 2 else 4 * n)
        if subsets * (count + _amo_size(count)) <= comb(count, 2) * pair_cost:
            for pattern in combinations(range(n), size):
                if not flip and edges and any(p in edges for p in combinations(pattern, 2)):
                    continue
                used = cnf.new(count)
                for row, lit in zip(rows, used):
                    cnf.clauses.append([-row[i] for i in pattern] + [lit])
                cnf.amo(used)
            return

    # Equal weights make one directional difference count sufficient.
    use_difference = bound >= 2 * delta
    for left, right in combinations(rows, 2):
        lits = cnf.new(n)
        if use_difference:
            for a, b, lit in zip(left, right, lits):
                cnf.clauses.extend(([-lit, a], [-lit, -b]))
            cnf.at_least(lits, delta)
        else:
            cnf.clauses.extend([-a, -b, lit] for a, b, lit in zip(left, right, lits))
            cnf.at_most(lits, bound)


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    """Encode a set of M distinct codewords with zero-based coordinates."""
    N, w, M = instance["N"], instance["w"], instance["M"]
    if M == 0:
        return 0, [], {"coords": [], "flip": False}
    if N < 0 or w < 0 or M < 0:
        return 1, [[1], [-1]], {}

    forbidden = instance["forbid_pairs"]
    blocked = {i for i, j in forbidden if i == j}
    coords = [i for i in range(N) if i not in blocked]
    n = len(coords)
    if w > n:
        return 1, [[1], [-1]], {}

    # Encode the less frequent bit value to reduce cardinality bounds.
    flip = w > n - w
    weight = n - w if flip else w
    delta = max(1, (instance["d_min"] + 1) // 2)
    if M > 1 and delta > weight:
        return 1, [[1], [-1]], {}

    index = {coord: i for i, coord in enumerate(coords)}
    edges = {
        (index[min(i, j)], index[max(i, j)])
        for i, j in forbidden
        if i != j and i in index and j in index
    }
    meta = {"coords": coords, "flip": flip}
    if weight == 0:
        if flip and edges:
            return 1, [[1], [-1]], meta
        return 0, [], meta

    rows = [range(r * n + 1, (r + 1) * n + 1) for r in range(M)]
    cnf = _CNF(M * n)
    ordered_edges = sorted(edges)
    sign = 1 if flip else -1
    anchored = not edges

    for r, row in enumerate(rows):
        if anchored and r == 0:
            cnf.clauses.extend([lit if i < weight else -lit] for i, lit in enumerate(row))
        else:
            cnf.exact(row, weight)
        cnf.clauses.extend([sign * row[i], sign * row[j]] for i, j in ordered_edges)

    # A row-major lexicographic maximum in the symmetry orbit satisfies both
    # orders. With no edges, its first row has all selected positions first.
    for left, right in zip(rows, rows[1:]):
        # Equal row weights rule out a first difference in the last position.
        cnf.lex(left[:-1], right[:-1], strict=True)
    column_rows = rows[1:] if anchored else rows
    if column_rows:
        groups = (range(n),) if anchored else _twin_groups(n, ordered_edges)
        for group in groups:
            for i, j in zip(group, group[1:]):
                if anchored and i < weight <= j:
                    continue
                cnf.lex([row[i] for row in column_rows], [row[j] for row in column_rows])

    if M > 1:
        _distance(cnf, rows, n, weight, delta, anchored, edges, flip)
    return cnf.nvars, cnf.clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    coords, flip = meta["coords"], meta["flip"]
    n, M = len(coords), instance["M"]
    selected = {lit for lit in model_lits if 0 < lit <= M * n}
    codewords = []
    for r in range(M):
        bits = [0] * instance["N"]
        start = r * n + 1
        for i, coord in enumerate(coords):
            bits[coord] = int(((start + i) in selected) != flip)
        codewords.append(bits)
    return {"codewords": codewords}
