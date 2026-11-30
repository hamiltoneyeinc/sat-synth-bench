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

    def amo(self, lits):
        n = len(lits)
        add = self.clauses.append
        if n <= 5:
            self.clauses.extend([-a, -b] for a, b in combinations(lits, 2))
        elif n < 16:
            state = self.new(n - 1)
            add([-lits[0], state[0]])
            for i in range(1, n - 1):
                add([-lits[i], state[i]])
                add([-lits[i], -state[i - 1]])
                add([-state[i - 1], state[i]])
            add([-lits[-1], -state[-1]])
        else:
            width = isqrt(n - 1) + 1
            rows = self.new((n + width - 1) // width)
            cols = self.new(width)
            for i, lit in enumerate(lits):
                row, col = divmod(i, width)
                add([-lit, rows[row]])
                add([-lit, cols[col]])
            self.amo(rows)
            self.amo(cols)

    def sort_limit(self, lits, k, exact, size):
        wires = list(lits) + [0] * (size - len(lits))
        add = self.clauses.append

        def compare(i, j):
            a, b = wires[i], wires[j]
            if not a or not b:
                wires[i], wires[j] = a or b, 0
                return
            high, low = self.new(2)
            wires[i], wires[j] = high, low
            add([-a, high])
            add([-b, high])
            add([-a, -b, low])
            if exact:
                add([a, b, -high])
                add([a, -low])
                add([b, -low])

        def merge(start, length, stride):
            step = 2 * stride
            if step >= length:
                compare(start, start + stride)
                return
            merge(start, length, step)
            merge(start + stride, length, step)
            for i in range(start + stride, start + length - stride, step):
                compare(i, i + stride)

        def sort(start, length):
            if length > 1:
                half = length // 2
                sort(start, half)
                sort(start + half, half)
                merge(start, length, 1)

        sort(0, size)
        add([-wires[k]])
        if exact:
            add([wires[k - 1]])

    def limit(self, lits, k, exact=False):
        n = len(lits)
        add = self.clauses.append
        if k >= n:
            if exact:
                self.clauses.extend([lit] for lit in lits)
            return
        if k == 0:
            self.clauses.extend([-lit] for lit in lits)
            return
        if k == 1:
            self.amo(lits)
            if exact:
                add(list(lits))
            return
        if not exact and k == n - 1:
            add([-lit for lit in lits])
            return
        width = n - k
        power = (n - 1).bit_length()
        size = 1 << power
        comparators = size * power * (power - 1) // 4 + size - 1
        if k * width > 2 * comparators:
            self.sort_limit(lits, k, exact, size)
            return

        # states[h] marks at least j+1 true literals in the first j+h+1.
        previous = None
        for j in range(k):
            states = self.new(width)
            for h, state in enumerate(states):
                lit = lits[j + h]
                if h:
                    add([-states[h - 1], state])
                if previous is None:
                    add([-lit, state])
                else:
                    add([-previous[h], -lit, state])
                if exact:
                    tail = [-state, states[h - 1]] if h else [-state]
                    add(tail + [lit])
                    if previous is not None:
                        add(tail + [previous[h]])
            if exact:
                add([states[-1], lits[j + width]])
            previous = states
        for h, state in enumerate(previous):
            add([-state, -lits[k + h]])

    def lex(self, left, right, strict=False):
        if not left:
            return
        add = self.clauses.append
        prefix = []
        for a, b, gate in zip(left, right, self.new(len(left) - 1)):
            add(prefix + [a, -b])
            add(prefix + [a, gate])
            add(prefix + [-b, gate])
            prefix = [-gate]
        if strict:
            add(prefix + [left[-1]])
            add(prefix + [-right[-1]])
        else:
            add(prefix + [left[-1], -right[-1]])


def _twin_groups(adj):
    open_groups, closed_groups = {}, {}
    for u, neighbors in adj.items():
        open_groups.setdefault(frozenset(neighbors), []).append(u)
        closed_groups.setdefault(frozenset(neighbors | {u}), []).append(u)
    groups = [
        group for table in (open_groups, closed_groups)
        for group in table.values() if len(group) > 1
    ]
    grouped = {u for group in groups for u in group}
    groups.extend([u] for u in adj if u not in grouped)
    groups.sort(key=lambda group: (-len(adj[group[0]]), -len(group), group[0]))
    return groups


def _distance(cnf, words, order, adj, t, k, flipped, fixed):
    n = len(order)
    delta = t - k
    active = words[1:] if fixed else words
    pairs = comb(len(active), 2)
    r = k + 1
    add = cnf.clauses.append
    if r <= 3 and (r + 4) * comb(n, r) * len(words) < (2 * k + 1) * n * pairs:
        # Each (k+1)-subset can occur in at most one support.
        for subset in combinations(range(n), r):
            if not flipped and any(
                order[j] in adj[order[i]] for i, j in combinations(subset, 2)
            ):
                continue
            if fixed and subset[-1] < t:
                cnf.clauses.extend([-row[i] for i in subset] for row in active)
                continue
            selectors = cnf.new(len(active))
            for row, selector in zip(active, selectors):
                add([selector] + [-row[i] for i in subset])
                cnf.clauses.extend([-selector, row[i]] for i in subset)
            cnf.amo(selectors)
        return
    if fixed:
        for row in active:
            cnf.limit(row[:t], k)
    for left, right in combinations(active, 2):
        bits = cnf.new(n)
        if delta + 1 < k:
            for a, b, z in zip(left, right, bits):
                add([-z, a])
                add([-z, -b])
            cnf.limit([-z for z in bits], n - delta)
        else:
            cnf.clauses.extend([-a, -b, z] for a, b, z in zip(left, right, bits))
            cnf.limit(bits, k)


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n, w, d, m = (instance[key] for key in ("N", "w", "d_min", "M"))
    if m == 0:
        return 0, [], {}
    forbids = instance["forbid_pairs"]
    loops = {u for u, v in forbids if u == v}
    adj = {u: set() for u in range(n) if u not in loops}
    n = len(adj)
    flipped = w > n - w
    t = min(w, n - w)
    # A code of size M has M different words. Its distances are even.
    distance = max(1, (d + 1) // 2)
    k = t - distance
    if m < 0 or t < 0 or (m > 1 and k < 0):
        return 1, [[1], [-1]], {}
    if w > 1:
        for u, v in forbids:
            if u in adj and v in adj:
                adj[u].add(v)
                adj[v].add(u)

    groups = _twin_groups(adj)
    order = [u for group in groups for u in group]
    pos = {u: i for i, u in enumerate(order)}
    blocks = [[pos[u] for u in group] for group in groups]
    block_id = [i for i, group in enumerate(groups) for _ in group]
    cliques = {
        i for i, group in enumerate(groups)
        if len(group) > 1 and group[1] in adj[group[0]]
    }
    neighbors = [
        sorted({block_id[pos[v]] for v in adj[group[0]]} - {i})
        for i, group in enumerate(groups)
    ]
    edges = [(i, j) for i, others in enumerate(neighbors) for j in others if i < j]
    shared = [
        len(blocks[i]) > 1 and sum(len(blocks[j]) for j in others) >= 4
        for i, others in enumerate(neighbors)
    ]

    cnf = _CNF()
    words = [cnf.new(n) for _ in range(m)]
    fixed = len(groups) == 1
    for i, row in enumerate(words):
        if fixed and i == 0:
            cnf.clauses.extend([lit if j < t else -lit] for j, lit in enumerate(row))
        else:
            cnf.limit(row, t, exact=True)
        if edges or cliques:
            graph_lits = []
            for b, block in enumerate(blocks):
                members = [-row[j] if flipped else row[j] for j in block]
                if b in cliques:
                    cnf.amo(members)
                if shared[b]:
                    gate, = cnf.new(1)
                    cnf.clauses.extend([-lit, gate] for lit in members)
                    cnf.clauses.append([-gate] + members)
                    members = [gate]
                graph_lits.append(members)
            for a, b in edges:
                cnf.clauses.extend([-x, -y] for x in graph_lits[a] for y in graph_lits[b])

    # A row-major lexicographic maximum orders rows and each twin class.
    # A pair at distance at least 2*distance differs within this prefix.
    prefix = n - 2 * distance + 1
    for left, right in zip(words, words[1:]):
        cnf.lex(left[:prefix], right[:prefix], strict=True)
    columns = list(zip(*words))
    start = int(fixed)
    for block in blocks:
        for a, b in zip(block, block[1:]):
            if fixed and b == t:
                continue
            cnf.lex(columns[a][start:], columns[b][start:])

    if m > 1 and k == 0:
        for column in columns:
            cnf.amo(column)
    elif m > 1:
        if k < t - 1:
            _distance(cnf, words, order, adj, t, k, flipped, fixed)
        # Apply the Johnson bound to supports containing each coordinate.
        caps = {}
        for u, column in zip(order, columns):
            pool = n - 1 if flipped else n - 1 - len(adj[u])
            if pool not in caps:
                cap = int(pool >= t - 1)
                if cap:
                    for j in range(k - 1, -1, -1):
                        cap = cap * (pool - j) // (t - 1 - j)
                        if cap >= m:
                            break
                caps[pool] = cap
            if caps[pool] < m:
                cnf.limit(column, caps[pool])
    return cnf.nvars, cnf.clauses, {"order": order, "flipped": flipped}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    order = meta.get("order", [])
    flipped = meta.get("flipped", False)
    size = len(order)
    positive = {lit for lit in model_lits if 0 < lit <= size * instance["M"]}
    words = []
    for i in range(instance["M"]):
        row = [0] * instance["N"]
        for j, u in enumerate(order, start=i * size + 1):
            row[u] = int((j in positive) != flipped)
        words.append(row)
    return {"codewords": words}
