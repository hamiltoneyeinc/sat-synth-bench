from functools import lru_cache
from itertools import combinations
from math import comb, isqrt


@lru_cache(maxsize=8)
def _network(n, k, exact):
    """Build the gates that can influence the required sorting outputs."""
    width = 1 << (n - 1).bit_length()
    wires = list(range(1, n + 1)) + [0] * (width - n)
    gates = []

    def compare(i, j):
        a, b = wires[i], wires[j]
        if not a or not b:
            wires[i], wires[j] = a or b, 0
            return
        high = n + len(gates) + 1
        wires[i], wires[j] = high, high + 1
        gates.extend(((a, b, True), (a, b, False)))

    def merge(start, size, step):
        stride = 2 * step
        if stride >= size:
            compare(start, start + step)
            return
        merge(start, size, stride)
        merge(start + step, size, stride)
        for i in range(start + step, start + size - step, stride):
            compare(i, i + step)

    def sort(start, size):
        if size > 1:
            half = size // 2
            sort(start, half)
            sort(start + half, half)
            merge(start, size, 1)

    sort(0, width)
    lower, upper = wires[k - 1] if exact else 0, wires[k]
    needed = bytearray(n + len(gates) + 1)
    needed[upper] = 1
    if exact:
        needed[lower] |= 2
    for node in range(n + len(gates), n, -1):
        if needed[node]:
            a, b, _ = gates[node - n - 1]
            needed[a] |= needed[node]
            needed[b] |= needed[node]
    ids = list(range(n + 1)) + [0] * len(gates)
    plan = []
    for node, (a, b, disjunction) in enumerate(gates, n + 1):
        if needed[node]:
            ids[node] = n + len(plan) + 1
            plan.append((ids[a], ids[b], disjunction, needed[node]))
    return plan, ids[lower], ids[upper]


class _CNF:
    def __init__(self, nvars):
        self.nvars = nvars
        self.clauses = []

    def alloc(self, count=1):
        first = self.nvars + 1
        self.nvars += count
        return first

    def amo(self, lits):
        n = len(lits)
        if n <= 6:
            self.clauses.extend([-a, -b] for a, b in combinations(lits, 2))
        elif n < 24:
            self.sequential(lits, 1, False)
        else:
            width = isqrt(n - 1) + 1
            height = (n + width - 1) // width
            first = self.alloc(height + width)
            rows = range(first, first + height)
            cols = range(first + height, first + height + width)
            for i, lit in enumerate(lits):
                r, c = divmod(i, width)
                self.clauses.extend(([-lit, rows[r]], [-lit, cols[c]]))
            self.amo(rows)
            self.amo(cols)

    def sequential(self, lits, k, exact):
        # A cell (j, r) represents at least j true literals in the
        # first j + r positions. Omitted cells cannot affect overflow.
        width = len(lits) - k
        first = self.alloc(k * width)
        add = self.clauses.append
        for j in range(k):
            start = first + j * width
            for r in range(width):
                s, x = start + r, lits[j + r]
                if r:
                    add([1 - s, s])
                add([-x, width - s, s] if j else [-x, s])
                if exact:
                    # Share the same cells with the counter on negated inputs.
                    if j:
                        add([s - width, -s])
                    add([x, s - 1, -s] if r else [x, -s])
            if exact:
                add([lits[width + j], start + width - 1])
        last = first + (k - 1) * width
        for r in range(width):
            add([-lits[k + r], -(last + r)])

    def card(self, lits, k, exact=False):
        n = len(lits)
        if k == 0:
            self.clauses.extend([-x] for x in lits)
        elif k >= n:
            if exact:
                self.clauses.extend([x] for x in lits)
        elif k == 1:
            self.amo(lits)
            if exact:
                self.clauses.append(list(lits))
        elif not exact and k == n - 1:
            self.clauses.append([-x for x in lits])
        elif 4 * k * (n - k) <= n * n.bit_length() ** 2:
            self.sequential(lits, k, exact)
        else:
            plan, lower, upper = _network(n, k, exact)
            wires = [0, *lits]
            add, extend = self.clauses.append, self.clauses.extend
            for i, j, disjunction, mode in plan:
                a, b, y = wires[i], wires[j], self.alloc()
                wires.append(y)
                if disjunction:
                    if mode & 1:
                        extend(([-a, y], [-b, y]))
                    if mode & 2:
                        add([a, b, -y])
                else:
                    if mode & 1:
                        add([-a, -b, y])
                    if mode & 2:
                        extend(([a, -y], [b, -y]))
            add([-wires[upper]])
            if exact:
                add([wires[lower]])

    def lex(self, left, right, strict):
        prefix = []
        add = self.clauses.append
        last = len(left) - 1
        for i, (a, b) in enumerate(zip(left, right)):
            if i == last and strict:
                add(prefix + [-a])
                add(prefix + [b])
            else:
                add(prefix + [-a, b])
                if i < last:
                    next_prefix = self.alloc()
                    add(prefix + [-a, next_prefix])
                    add(prefix + [b, next_prefix])
                    prefix = [-next_prefix]


def _column_bound(available, weight, overlap, count):
    # Shorten at the fixed coordinate, then apply the Johnson bound.
    if available < weight - 1:
        return 0
    if overlap == 0:
        return 1
    length = available - overlap + 1
    gap = weight - overlap
    bound = length // gap
    for i in range(1, overlap):
        if bound >= count:
            return count
        bound = (length + i) * bound // (gap + i)
    return min(bound, count)


def _distances(cnf, rows, adjacent, flip, overlap, gap):
    if overlap == 0 or gap == 1:
        return
    m, n = len(rows), len(adjacent)
    size = overlap + 1
    add = cnf.clauses.append
    if size <= 4:
        subsets = comb(n, size)
        if size == 2 and not flip:
            subsets -= sum(map(len, adjacent)) // 2
        if subsets * (size + 2) <= (m - 1) * n * (min(overlap, gap) + 1):
            for coords in combinations(range(n), size):
                if not flip and any(j in adjacent[i] for i, j in combinations(coords, 2)):
                    continue
                first = cnf.alloc(m)
                hits = range(first, first + m)
                for row, hit in zip(rows, hits):
                    add([hit] + [-row[i] for i in coords])
                cnf.amo(hits)
            return

    for left, right in combinations(rows, 2):
        first = cnf.alloc(n)
        aux = range(first, first + n)
        if gap < overlap:
            # Equal weights give exactly half the distance in each direction.
            for a, b, loss in zip(left, right, aux):
                add([-loss, a])
                add([-loss, -b])
            cnf.card([-loss for loss in aux], n - gap)
        else:
            for a, b, hit in zip(left, right, aux):
                add([-a, -b, hit])
            cnf.card(aux, overlap)


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n, w, m = instance["N"], instance["w"], instance["M"]
    pairs = {tuple(sorted(pair)) for pair in instance["forbid_pairs"]}
    active = [i for i in range(n) if (i, i) not in pairs]
    n = len(active)
    flip = 2 * w > n
    meta = {"active": active, "flip": flip}
    if m == 0:
        return 0, [], meta
    if m < 0 or w < 0 or w > n:
        return 1, [[1], [-1]], meta

    weight = min(w, n - w)
    # Distinct constant-weight words differ in at least two positions.
    gap = max(1, (instance["d_min"] + 1) // 2)
    overlap = weight - gap
    if m > 1 and overlap < 0:
        return 1, [[1], [-1]], meta

    index = {coord: j for j, coord in enumerate(active)}
    edges = sorted((index[i], index[j]) for i, j in pairs if i in index and j in index)
    adjacent = [set() for _ in active]
    for i, j in edges:
        adjacent[i].add(j)
        adjacent[j].add(i)

    cnf = _CNF(m * n)
    rows = [list(range(r * n + 1, (r + 1) * n + 1)) for r in range(m)]
    sign = 1 if flip else -1
    for row in rows:
        cnf.card(row, weight, exact=True)
        cnf.clauses.extend([sign * row[i], sign * row[j]] for i, j in edges)

    for left, right in zip(rows, rows[1:]):
        cnf.lex(left, right, strict=True)
    columns = list(zip(*rows))
    # A row-major minimum under row permutations and twin permutations
    # simultaneously satisfies the row and column lex orders.
    for closed in (False, True):
        previous = {}
        for i, neighbors in enumerate(adjacent):
            key = frozenset(neighbors | {i} if closed else neighbors)
            if key in previous:
                cnf.lex(columns[previous[key]], columns[i], strict=False)
            previous[key] = i

    if m > 1:
        bounds = [
            _column_bound(n - 1 - (0 if flip else len(neighbors)), weight, overlap, m)
            for neighbors in adjacent
        ]
        slack = sum(bounds) - m * weight
        for column, bound in zip(columns, bounds):
            cnf.card(column, bound, exact=slack == 0)
            if 0 < slack < bound:
                cnf.card([-x for x in column], m - bound + slack)
        _distances(cnf, rows, adjacent, flip, overlap, gap)

    return cnf.nvars, cnf.clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    active, flip = meta["active"], meta["flip"]
    m, n = instance["M"], len(active)
    positive = {lit for lit in model_lits if 0 < lit <= m * n}
    codewords = []
    for r in range(m):
        word = [0] * instance["N"]
        for j, coord in enumerate(active, 1):
            word[coord] = int(((r * n + j) in positive) != flip)
        codewords.append(word)
    return {"codewords": codewords}
