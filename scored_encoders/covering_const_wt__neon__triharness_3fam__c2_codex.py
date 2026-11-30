"""SAT encoding for graph-constrained constant-weight binary codes."""

from itertools import combinations
from math import comb, isqrt


class _CNF:
    def __init__(self):
        self.nvars = 0
        self.clauses = []

    def new(self, count):
        start = self.nvars + 1
        self.nvars += count
        return range(start, start + count)

    def fail(self):
        var = self.new(1).start
        self.clauses.extend(([var], [-var]))

    def bound(self, lits, k, exact=False):
        n = len(lits)
        add = self.clauses.append
        if k < 0 or (exact and k > n):
            self.fail()
            return
        if exact and k > n - k:
            lits = [-x for x in lits]
            k = n - k
        if k == 0:
            self.clauses.extend([-x] for x in lits)
            return
        if k >= n:
            return
        if k == 1:
            if exact:
                add(list(lits))
            if n <= 5:
                self.clauses.extend([-a, -b] for a, b in combinations(lits, 2))
            elif n >= 32:
                side = isqrt(n - 1) + 1
                groups = self.new((n + side - 1) // side)
                slots = self.new(side)
                for i, x in enumerate(lits):
                    group, slot = divmod(i, side)
                    add([-x, groups[group]])
                    add([-x, slots[slot]])
                self.bound(groups, 1)
                self.bound(slots, 1)
            else:
                last = lits[0]
                for x in lits[1:-1]:
                    carry = self.new(1).start
                    self.clauses.extend(([-last, carry], [-x, carry], [-last, -x]))
                    last = carry
                add([-last, -lits[-1]])
            return
        if k == n - 1:
            add([-x for x in lits])
            return

        width = n - k
        height = (n - 1).bit_length()
        size = 1 << height
        comparators = size * height * (height - 1) // 4 + size - 1
        if comparators * (6 if exact else 3) < k * width * (4 if exact else 2):
            self.network(lits, k, exact, size)
            return

        # At level j, the variable at offset a tracks at least j+1 ones
        # in the first j+a+1 inputs. Its negation tracks at least a+1 zeros.
        prev = None
        for j in range(k):
            level = self.new(width)
            for a, var in enumerate(level):
                x = lits[j + a]
                add([-x, var] if j == 0 else [-x, -prev[a], var])
                if a:
                    add([-level[a - 1], var])
                if exact:
                    add([x, level[a - 1], -var] if a else [x, -var])
                    if j:
                        add([prev[a], -var])
            if exact:
                add([lits[j + width], level[-1]])
            prev = level
        self.clauses.extend([-lits[k + a], -var] for a, var in enumerate(prev))

    def network(self, lits, k, exact, size):
        wires = list(lits) + [0] * (size - len(lits))
        extend = self.clauses.extend

        def compare(i, j):
            a, b = wires[i], wires[j]
            if a and b:
                hi, lo = self.new(2)
                extend(([-a, hi], [-b, hi], [-a, -b, lo]))
                if exact:
                    extend(([a, b, -hi], [a, -lo], [b, -lo]))
                wires[i], wires[j] = hi, lo
            elif b:
                wires[i], wires[j] = b, 0

        def merge(start, length, step):
            stride = step * 2
            if stride < length:
                merge(start, length, stride)
                merge(start + step, length, stride)
                for i in range(start + step, start + length - step, stride):
                    compare(i, i + step)
            else:
                compare(start, start + step)

        def sort(start, length):
            if length > 1:
                half = length // 2
                sort(start, half)
                sort(start + half, half)
                merge(start, length, 1)

        sort(0, size)
        self.clauses.append([-wires[k]])
        if exact:
            self.clauses.append([wires[k - 1]])

    def lex(self, left, right, strict=False):
        if not left:
            if strict:
                self.fail()
            return
        extend = self.clauses.extend
        guard = []
        for a, b in zip(left[:-1], right[:-1]):
            nxt = self.new(1).start
            extend((guard + [a, -b], guard + [a, nxt], guard + [-b, nxt]))
            guard = [-nxt]
        a, b = left[-1], right[-1]
        if strict:
            extend((guard + [a], guard + [-b]))
        else:
            self.clauses.append(guard + [a, -b])


def _load_limit(n, k, t, limit):
    """Bound the number of k-subsets with pairwise overlap at most t."""
    if n < k:
        return 0
    delta = k * k - n * t
    if delta > 0:
        limit = min(limit, n * (k - t) // delta)
    # Shorten at a coordinate of maximum load and iterate the resulting bound.
    count = 1
    for i in range(t + 1):
        count = (n - t + i) * count // (k - t + i)
        if count >= limit:
            return limit
    return count


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    original_n, w, m = instance["N"], instance["w"], instance["M"]
    cnf = _CNF()
    meta = {"coords": [], "complement": False}
    if original_n < 0 or m < 0:
        cnf.fail()
        return cnf.nvars, cnf.clauses, meta
    if m == 0:
        return 0, [], meta

    pairs = instance["forbid_pairs"]
    blocked = {a for a, b in pairs if a == b}
    coords = [i for i in range(original_n) if i not in blocked]
    n = len(coords)
    complement = w > n - w
    k = n - w if complement else w
    # A code is a set. Positive distances at constant weight are even.
    gap = (max(1, instance["d_min"]) + 1) // 2
    t = k - gap
    if k < 0 or (m > 1 and t < 0):
        cnf.fail()
        return cnf.nvars, cnf.clauses, meta

    meta = {"coords": coords, "complement": complement}
    index = {c: i for i, c in enumerate(coords)}
    edges = sorted({
        (index[min(a, b)], index[max(a, b)])
        for a, b in pairs if a not in blocked and b not in blocked
    })
    adj = [set() for _ in coords]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)

    rows = [cnf.new(n) for _ in range(m)]
    anchors = []
    if not edges:
        anchors.append(frozenset(range(k)))
        if m > 1:
            # While all overlaps are below t, a single swap can increase a
            # chosen pair's overlap without violating any bound. Thus some
            # feasible code has a pair at t, which can be relabeled as follows.
            anchors.append(frozenset(range(t)) | frozenset(range(k, 2 * k - t)))

    extend = cnf.clauses.extend
    for row, support in zip(rows, anchors):
        extend([x if c in support else -x] for c, x in enumerate(row))

    free = rows[len(anchors):]
    sign = 1 if complement else -1
    for row in free:
        cnf.bound(row, k, exact=True)
        extend([sign * row[a], sign * row[b]] for a, b in edges)

    # Overlap k-1 only requires distinctness. Strict order enforces it
    # between free rows. Distance to the anchors is enforced separately.
    strict = t == k - 1 and t > 0
    for a, b in zip(free, free[1:]):
        cnf.lex(a[:-1], b[:-1], strict)

    if free:
        # Swapping equal open or closed neighborhoods preserves the graph.
        # A row-major lexicographic maximum satisfies both orderings.
        for closed in ((False, True) if edges else (False,)):
            classes = {}
            for c, neighbors in enumerate(adj):
                key = (frozenset(neighbors | {c} if closed else neighbors),
                       tuple(c in support for support in anchors))
                classes.setdefault(key, []).append(c)
            for group in classes.values():
                for a, b in zip(group, group[1:]):
                    cnf.lex([row[a] for row in free], [row[b] for row in free])

    r = len(free)
    if m > 1 and r and not strict:
        limits = {}
        caps = []
        for c, neighbors in enumerate(adj):
            available = n - 1 if complement else n - 1 - len(neighbors)
            if t == 0:
                cap = 1
            else:
                if available not in limits:
                    limits[available] = _load_limit(available, k - 1, t - 1, m)
                cap = limits[available]
            fixed = sum(c in support for support in anchors)
            caps.append(min(r, max(0, cap - fixed)))
        slack = sum(caps) - r * k
        for c, cap in enumerate(caps):
            lower = min(cap, max(0, cap - slack))
            if cap == r and lower == 0:
                continue
            column = [row[c] for row in free]
            cnf.bound(column, cap, exact=(lower == cap))
            if 0 < lower < cap:
                cnf.bound([-x for x in column], r - lower)

    if t > 0:
        for support in anchors:
            cols = sorted(support)
            for row in free:
                cnf.bound([row[c] for c in cols], t)

        if r > 1 and not strict:
            if t <= 2 and 8 * comb(n, t + 1) < (r - 1) * (n + 2 * t * (n - t)):
                # A (t+1)-subset can occur in at most one support.
                for subset in combinations(range(n), t + 1):
                    if not complement and any(b in adj[a] for a, b in combinations(subset, 2)):
                        continue
                    if any(support.issuperset(subset) for support in anchors):
                        continue
                    used = cnf.new(r)
                    extend([-row[c] for c in subset] + [y] for row, y in zip(free, used))
                    cnf.bound(used, 1)
            else:
                for a, b in combinations(free, 2):
                    overlap = cnf.new(n)
                    extend([-x, -y, z] for x, y, z in zip(a, b, overlap))
                    cnf.bound(overlap, t)

    return cnf.nvars, cnf.clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positive = {x for x in model_lits if x > 0}
    coords = meta["coords"]
    complement = meta["complement"]
    n = len(coords)
    codewords = []
    for i in range(instance["M"]):
        word = [0] * instance["N"]
        for j, coord in enumerate(coords, start=1):
            word[coord] = int(((i * n + j) in positive) != complement)
        codewords.append(word)
    return {"codewords": codewords}
