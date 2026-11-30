"""SAT encoding for graph-constrained constant-weight binary codes."""

from functools import cache
from itertools import combinations, islice
from math import comb, isqrt


class _CNF:
    def __init__(self):
        self.nvars = 0
        self.clauses = []

    def new(self, count):
        first = self.nvars + 1
        self.nvars += count
        return list(range(first, self.nvars + 1))

    def amo(self, literals):
        n = len(literals)
        if n <= 6:
            self.clauses.extend([-a, -b] for a, b in combinations(literals, 2))
            return
        side = isqrt(n - 1) + 1
        rows = self.new((n + side - 1) // side)
        cols = self.new(side)
        for i, lit in enumerate(literals):
            r, c = divmod(i, side)
            self.clauses.extend(([-lit, rows[r]], [-lit, cols[c]]))
        self.amo(rows)
        self.amo(cols)

    def limit(self, literals, k, exact=False):
        n = len(literals)
        if exact and k > n // 2:
            literals, k = [-lit for lit in literals], n - k
        if k < 0:
            bad, = self.new(1)
            self.clauses.extend(([bad], [-bad]))
            return
        if k >= n:
            return
        if k == 0:
            self.clauses.extend([-lit] for lit in literals)
            return
        if k == 1:
            self.amo(literals)
            if exact:
                self.clauses.append(list(literals))
            return
        if k == n - 1 and not exact:
            self.clauses.append([-lit for lit in literals])
            return

        width = n - k
        power = (n - 1).bit_length()
        size = 1 << power
        comparators = size * power * (power - 1) // 4 + size - 1
        if k * width > 2 * comparators:
            self._sort_limit(literals, k, exact, power)
            return
        add = self.clauses.append
        previous = []
        # State (j, h) represents threshold j+1 on the first j+h+1 inputs.
        for j in range(k):
            states = self.new(width)
            for h, state in enumerate(states):
                lit = literals[j + h]
                if h:
                    add([-states[h - 1], state])
                add(([-previous[h]] if j else []) + [-lit, state])
                if exact:
                    tail = [-state, states[h - 1]] if h else [-state]
                    add(tail + [lit])
                    if j:
                        add(tail + [previous[h]])
            if exact:
                add([states[-1], literals[j + width]])
            previous = states
        self.clauses.extend([-state, -literals[k + h]] for h, state in enumerate(previous))

    def _sort_limit(self, literals, k, exact, power):
        size = 1 << power
        wires = list(literals) + [0] * (size - len(literals))

        def compare(i, j):
            a, b = wires[i], wires[j]
            if not a or not b:
                wires[i], wires[j] = a or b, 0
                return
            hi, lo = self.new(2)
            wires[i], wires[j] = hi, lo
            self.clauses.extend(([-a, hi], [-b, hi], [-a, -b, lo]))
            if exact:
                self.clauses.extend(([a, b, -hi], [a, -lo], [b, -lo]))

        def merge(start, length, stride):
            step = 2 * stride
            if step >= length:
                compare(start, start + stride)
                return
            merge(start, length, step)
            merge(start + stride, length, step)
            for i in range(start + stride, start + length - stride, step):
                compare(i, i + stride)

        for stage in range(1, power + 1):
            length = 1 << stage
            for start in range(0, size, length):
                merge(start, length, 1)
        self.clauses.append([-wires[k]])
        if exact:
            self.clauses.append([wires[k - 1]])

    def lex(self, left, right, strict=False):
        if not left:
            if strict:
                self.limit([], -1)
            return
        prefix = []
        for a, b, gate in zip(left, right, self.new(len(left) - 1)):
            self.clauses.extend((prefix + [a, -b], prefix + [a, gate], prefix + [-b, gate]))
            prefix = [-gate]
        if strict:
            self.clauses.extend((prefix + [left[-1]], prefix + [-right[-1]]))
        else:
            self.clauses.append(prefix + [left[-1], -right[-1]])


def _capacity(limit, n, weight, gap):
    if not 0 <= weight <= n:
        return 0
    weight = min(weight, n - weight)
    if weight < gap:
        return 1
    # Repeated coordinate projection ends at a family of disjoint supports.
    zeros = n - weight
    hi = (zeros + gap) // gap
    for level in range(gap + 1, weight + 1):
        if hi >= limit:
            break
        hi = (zeros + level) * hi // level
    low, hi = 1, min(hi, limit)
    while low < hi:
        count = (low + hi + 1) // 2
        q, r = divmod(count * weight, n)
        collisions = n * q * (q - 1) // 2 + r * q
        if collisions > (weight - gap) * comb(count, 2):
            hi = count - 1
        else:
            low = count
    return low


def _packing(cnf, n, weight, overlap, count, edges, flip):
    if count < 4 or not 0 < overlap < weight - 1 or n > 40:
        return None
    total, per_word = comb(n, weight), comb(weight, overlap + 1)
    if not count <= total <= 6000 or total * per_word > 80000:
        return None
    if total * (per_word + min(count, 12)) > 5 * count * (count - 1) * n * (overlap + 1):
        return None

    masks = [(1 << i) | (1 << j) for i, j in edges]
    polarity = (1 << n) - 1 if flip else 0
    supports = []
    for support in combinations(range(n), weight):
        ones = polarity ^ sum(1 << i for i in support)
        if all((ones & mask) != mask for mask in masks):
            supports.append(support)
    if len(supports) < count:
        return None

    selected = cnf.new(len(supports))
    buckets = {}
    for lit, support in zip(selected, supports):
        for subset in combinations(support, overlap + 1):
            buckets.setdefault(subset, []).append(lit)
    for members in buckets.values():
        cnf.amo(members)
    slack = len(buckets) - count * per_word
    if slack == 0:
        cnf.clauses.extend(buckets.values())
    elif 0 < slack <= 8 and slack * len(buckets) <= 30000:
        occupied = cnf.new(len(buckets))
        cnf.clauses.extend([-lit] + members for lit, members in zip(occupied, buckets.values()))
        cnf.limit([-lit for lit in occupied], slack)
    else:
        cnf.limit(selected, count, exact=True)
    if not edges:
        cnf.clauses.append([selected[0]])
    return supports


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n, w, m = (instance[key] for key in ("N", "w", "M"))
    if m == 0:
        return 0, [], {}
    forbids = instance["forbid_pairs"]
    blocked = {u for u, v in forbids if u == v}
    adj = {u: set() for u in range(n) if u not in blocked}
    n = len(adj)
    flip = w > n - w
    weight = min(w, n - w)
    gap = max(1, (instance["d_min"] + 1) // 2)
    overlap = weight - gap
    if m < 0 or weight < 0 or (m > 1 and overlap < 0):
        return 1, [[1], [-1]], {}
    if w > 1:
        for u, v in forbids:
            if u in adj and v in adj:
                adj[u].add(v)
                adj[v].add(u)
    cnf = _CNF()
    coordinates = list(adj)
    index = {u: i for i, u in enumerate(coordinates)}
    edges = [(u, v) for u in adj for v in sorted(adj[u]) if u < v]
    supports = _packing(cnf, n, weight, overlap, m, [(index[u], index[v]) for u, v in edges], flip)
    if supports is not None:
        return cnf.nvars, cnf.clauses, {"coordinates": coordinates, "flip": flip, "supports": supports}

    groups = []
    for closed in (False, True):
        classes = {}
        for u, neighbors in adj.items():
            signature = frozenset(neighbors | {u} if closed else neighbors)
            classes.setdefault(signature, []).append(u)
        groups.extend(group for group in classes.values() if len(group) > 1)
    grouped = {u for group in groups for u in group}
    groups.extend([u] for u in adj if u not in grouped)
    groups.sort(key=lambda g: (-len(adj[g[0]]), -len(g), g[0]))
    coordinates = [u for group in groups for u in group]
    index = {u: i for i, u in enumerate(coordinates)}
    owner = {u: group[0] for group in groups for u in group}
    cross = [(index[u], index[v]) for u, v in edges if owner[u] != owner[v]]
    cliques = [[index[u] for u in g] for g in groups if len(g) > 1 and g[1] in adj[g[0]]]
    sign = 1 if flip else -1
    rows = [cnf.new(n) for _ in range(m)]
    anchored = int(len(groups) == 1)
    free = rows[anchored:]
    for i, row in enumerate(rows):
        if anchored and i == 0:
            cnf.clauses.extend([lit if j < weight else -lit] for j, lit in enumerate(row))
        else:
            cnf.limit(row, weight, exact=True)
        cnf.clauses.extend([sign * row[u], sign * row[v]] for u, v in cross)
        for clique in cliques:
            cnf.amo([sign * row[j] for j in clique])
    if anchored and m > 1:
        cnf.clauses.extend([-lit] for lit in rows[1][overlap:weight])
        cnf.clauses.extend([lit] for lit in rows[1][weight:weight + gap])
    # A row-major lexicographic maximum orders rows and each twin class.
    columns = [column[anchored:] for column in zip(*rows)]
    for group in groups:
        for u, v in zip(group, group[1:]):
            if not anchored or index[v] != weight:
                cnf.lex(columns[index[u]], columns[index[v]])

    if m > 1:
        prefix = n - 2 * gap + 1
        for left, right in zip(free, free[1:]):
            cnf.lex(left[:prefix], right[:prefix], strict=True)
        capacity = cache(_capacity)
        shared = []
        for i, (u, column) in enumerate(zip(coordinates, columns)):
            degree = len(adj[u])
            zeros = capacity(m, n - 1 - degree * flip, weight - degree * flip, gap)
            ones = capacity(m, n - 1 - degree * (not flip), weight - 1, gap)
            fixed_one = int(anchored and i < weight)
            cnf.limit(column, ones - fixed_one)
            cnf.limit([-lit for lit in column], zeros - anchored + fixed_one)
            if ones - fixed_one > 1:
                shared.append(i)
        if anchored and overlap > 0:
            for row in free:
                cnf.limit(row[:weight], overlap)

        if gap > 1 and 0 < overlap < len(shared) and len(free) > 1:
            common_cost = len(shared) + 3 * overlap * (len(shared) - overlap)
            difference_cost = 2 * n + 3 * gap * (n - gap)
            pair_cost = min(common_cost, difference_cost) * comb(len(free), 2)
            if overlap <= 2 and 4 * len(free) * comb(len(shared), overlap + 1) < pair_cost:
                for subset in combinations(shared, overlap + 1):
                    if anchored and subset[-1] < weight:
                        continue
                    if not flip and any(coordinates[b] in adj[coordinates[a]] for a, b in combinations(subset, 2)):
                        continue
                    markers = cnf.new(len(free))
                    cnf.clauses.extend([-row[i] for i in subset] + [z] for row, z in zip(free, markers))
                    cnf.amo(markers)
            else:
                for left, right in combinations(free, 2):
                    if common_cost <= difference_cost:
                        markers = cnf.new(len(shared))
                        cnf.clauses.extend([-left[i], -right[i], z] for i, z in zip(shared, markers))
                        cnf.limit(markers, overlap)
                    else:
                        markers = cnf.new(n)
                        for a, b, z in zip(left, right, markers):
                            cnf.clauses.extend(([-z, a], [-z, -b]))
                        cnf.limit([-z for z in markers], n - gap)
    return cnf.nvars, cnf.clauses, {"coordinates": coordinates, "flip": flip}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    coordinates = meta.get("coordinates", [])
    flip = int(meta.get("flip", False))
    n = len(coordinates)
    positive = {lit for lit in model_lits if lit > 0}
    count = instance["M"]
    if "supports" in meta:
        supports = (s for i, s in enumerate(meta["supports"], 1) if i in positive)
    else:
        supports = ([j for j in range(n) if i * n + j + 1 in positive] for i in range(count))
    base = [0] * instance["N"]
    for u in coordinates:
        base[u] = flip
    words = []
    for support in islice(supports, count):
        word = base.copy()
        for j in support:
            word[coordinates[j]] = 1 - flip
        words.append(word)
    return {"codewords": words}
