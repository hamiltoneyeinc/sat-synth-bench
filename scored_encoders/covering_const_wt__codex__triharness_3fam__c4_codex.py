"""CNF encoder for a code of M distinct constant-weight binary vectors."""

from itertools import combinations
from math import comb, isqrt


class _CNF:
    def __init__(self, nvars):
        self.nvars = nvars
        self.clauses = []

    def new(self, count):
        start = self.nvars + 1
        self.nvars += count
        return range(start, self.nvars + 1)

    def conflict(self):
        lit = self.new(1)[0]
        self.clauses.extend(([lit], [-lit]))

    def amo(self, lits):
        n = len(lits)
        if n <= 7:
            self.clauses.extend([-a, -b] for a, b in combinations(lits, 2))
            return
        height = isqrt(n)
        width = (n + height - 1) // height
        rows, cols = self.new(height), self.new(width)
        for i, lit in enumerate(lits):
            r, c = divmod(i, width)
            self.clauses.extend(([-lit, rows[r]], [-lit, cols[c]]))
        self.amo(rows)
        self.amo(cols)

    def card(self, lits, lo=0, hi=None):
        """Bound a literal sum with a truncated unary totalizer."""
        n, add = len(lits), self.clauses.append
        hi = n if hi is None else min(hi, n)
        if lo > hi:
            self.conflict()
            return
        if lo == 0 and hi == n:
            return
        if (hi if hi < n else lo) > (n - lo if lo else n - hi):
            lits = [-lit for lit in lits]
            lo, hi = n - hi, n - lo
        if hi == 0 or lo == n:
            sign = 1 if lo == n else -1
            self.clauses.extend([sign * lit] for lit in lits)
            return
        if lo == 1:
            add(list(lits))
        if hi == 1:
            self.amo(lits)
            return
        if lo == 1 and hi == n:
            return
        lo = 0 if lo == 1 else lo
        upper = hi < n
        limit = hi if upper else lo

        def merge(left, right, count, guard, lower=False):
            split = count - int(lower)
            for i in range(max(0, split - len(right)), min(len(left), split) + 1):
                j = split - i
                clause = guard.copy()
                for child, k in ((left, i), (right, j)):
                    if lower and k < len(child):
                        clause.append(child[k])
                    elif not lower and k:
                        clause.append(-child[k - 1])
                add(clause)

        def build(items, root=False):
            if len(items) == 1:
                return items
            mid = len(items) // 2
            left, right = build(items[:mid]), build(items[mid:])
            if upper:
                merge(left, right, hi + 1, [])
            if root:
                if lo:
                    merge(left, right, lo, [], lower=True)
                return
            out = self.new(min(len(items), limit))
            for count, lit in enumerate(out, 1):
                if upper:
                    merge(left, right, count, [lit])
                if lo:
                    merge(left, right, count, [-lit], lower=True)
            return out

        build(lits, root=True)

    def lex(self, left, right, strict=False):
        if not left:
            if strict:
                self.conflict()
            return
        guard = []
        for a, b, follow in zip(left[:-1], right[:-1], self.new(len(left) - 1)):
            self.clauses.extend((guard + [a, -b], guard + [a, follow],
                                 guard + [-b, follow]))
            guard = [-follow]
        if strict:
            self.clauses.extend((guard + [left[-1]], guard + [-right[-1]]))
        else:
            self.clauses.append(guard + [left[-1], -right[-1]])


def _cliques(active, adj):
    remaining = active.copy()
    degree = {i: len(adj[i] & active) for i in active}

    def key(i):
        return -degree[i], i

    for seed in sorted(active, key=key):
        if seed not in remaining:
            continue
        group, candidates = [seed], adj[seed] & remaining
        while candidates:
            i = min(candidates, key=key)
            group.append(i)
            candidates &= adj[i]
        remaining.difference_update(group)
        yield sorted(group)


def _johnson(n, w, overlap):
    if n < w:
        return 0
    bound = 1
    for i in range(overlap, -1, -1):
        bound = (n - i) * bound // (w - i)
    return bound


def _column_bounds(cnf, rows, adj, w, overlap):
    n, m = len(adj), len(rows)
    compatible = None
    if overlap >= 2 and n <= 128 and any(adj):
        vertices = set(range(n))
        compatible = [vertices - nbrs - {i} for i, nbrs in enumerate(adj)]
        through_pair = [_johnson(k, w - 2, overlap - 2) for k in range(n + 1)]
    bounds = []
    for i, nbrs in enumerate(adj):
        if compatible is None:
            bound = _johnson(n - 1 - len(nbrs), w - 1, overlap - 1)
        else:
            bound = sum(through_pair[len(compatible[i] & compatible[j])]
                        for j in compatible[i]) // (w - 1)
        bounds.append(min(m, bound))
    spare = sum(bounds) - m * w
    for col, hi in zip(zip(*rows), bounds):
        lo = max(0, hi - spare) if spare >= 0 else 0
        if lo or hi <= 12 or hi == m - 1:
            cnf.card(col, lo, hi)


def _distance(cnf, rows, groups, adj, weight, delta, anchored, flip):
    n, bound = len(adj), weight - delta
    if bound == 0:
        for col in zip(*rows):
            cnf.amo(col)
        return
    if delta == 1:
        return  # Strict row order supplies distinctness.
    if anchored:
        for row in rows[1:]:
            cnf.card(row[:weight], hi=bound)
        rows = rows[1:]
    m = len(rows)
    if m < 2:
        return

    def overlap_cost(p, cap):
        return n + p * max(0, min(cap + 1, p - cap))

    partition = [[i] for i in range(n)] if flip else groups
    cost = overlap_cost(len(partition), bound)
    original_bound = n - weight - delta
    original_cost = overlap_cost(len(groups), original_bound) if flip else cost
    difference_cost = n * (2 + min(delta, n - delta + 1))
    size = bound + 1
    if size <= 4 and comb(n, size) <= 150000:
        patterns = [s for s in combinations(range(n), size)
                    if flip or all(j not in adj[i] for i, j in combinations(s, 2))]
        if len(patterns) * (m + min(comb(m, 2), 3 * m)) <= (
                comb(m, 2) * min(cost, original_cost, difference_cost)):
            for pattern in patterns:
                used = cnf.new(m)
                for row, lit in zip(rows, used):
                    cnf.clauses.append([-row[i] for i in pattern] + [lit])
                cnf.amo(used)
            return

    if original_cost < cost:
        rows = [[-lit for lit in row] for row in rows]
        partition, bound, cost = groups, original_bound, original_cost
    for left, right in combinations(rows, 2):
        if difference_cost < cost:
            # Equal weights make either directional difference half the distance.
            witnesses = cnf.new(n)
            for a, b, lit in zip(left, right, witnesses):
                cnf.clauses.extend(([-lit, a], [-lit, -b]))
            cnf.card(witnesses, lo=delta)
        elif bound < len(partition):
            overlap = cnf.new(len(partition))
            for group, lit in zip(partition, overlap):
                cnf.clauses.extend([-left[i], -right[i], lit] for i in group)
            cnf.card(overlap, hi=bound)


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    N, w, m = instance["N"], instance["w"], instance["M"]
    meta = {"coords": []}
    if m == 0:
        return 0, [], meta
    if m < 0 or not 0 <= w <= N:
        return 1, [[1], [-1]], meta

    edges = instance.get("forbid_pairs") or []
    active = set(range(N)) - {i for i, j in edges if i == j}
    graph = {i: set() for i in active}
    if w > 1:
        for i, j in edges:
            if i != j and i in active and j in active:
                graph[i].add(j)
                graph[j].add(i)
        while len(active) >= w:
            dead = {i for i in active if len(active) - len(graph[i] & active) < w}
            if not dead or len(active) - len(dead) < w:
                break
            active.difference_update(dead)

    n = len(active)
    weight = min(w, n - w)
    delta = max(1, (instance["d_min"] + 1) // 2)
    if w > n or (m > 1 and delta > weight):
        return 1, [[1], [-1]], meta

    blocks = list(_cliques(active, graph))
    coords = meta["coords"] = [i for block in blocks for i in block]
    index = {i: j for j, i in enumerate(coords)}
    adj = [{index[j] for j in graph[i] & active} for i in coords]
    groups = [[index[i] for i in block] for block in blocks]
    owner = {i: g for g, group in enumerate(groups) for i in group}
    cross = [(i, j) for i, nbrs in enumerate(adj) for j in sorted(nbrs)
             if i < j and owner[i] != owner[j]]
    anchored, flip = not any(adj), w > n - w
    rows = [range(r * n + 1, (r + 1) * n + 1) for r in range(m)]
    view = [[-lit for lit in row] for row in rows] if flip else rows
    cnf = _CNF(m * n)
    for r, row in enumerate(rows):
        if anchored and r == 0:
            cnf.clauses.extend([lit if i < weight else -lit]
                               for i, lit in enumerate(view[0]))
            continue
        occupied = []
        for group in groups:
            lits = [row[i] for i in group]
            if len(lits) == 1:
                occupied.append(lits[0])
            else:
                cnf.amo(lits)
                lit = cnf.new(1)[0]
                occupied.append(lit)
                cnf.clauses.extend([-x, lit] for x in lits)
                cnf.clauses.append([-lit] + lits)
        cnf.clauses.extend([-row[i], -row[j]] for i, j in cross)
        cnf.card(occupied, w, w)

    # A row-major orbit maximum satisfies each row, column and block order.
    for left, right in zip(view, view[1:]):
        cnf.lex(left[:-1], right[:-1], strict=True)
    if anchored:
        columns = list(zip(*view[1:]))
        twin_groups = (range(weight), range(weight, n)) if columns else ()
    else:
        columns = list(zip(*view))
        twin_groups = []
        for closed in (False, True):
            twins = {}
            for i, nbrs in enumerate(adj):
                signature = frozenset(nbrs | {i} if closed else nbrs)
                twins.setdefault(signature, []).append(i)
            twin_groups.extend(twins.values())
        previous = {}
        for group in groups:
            size = len(group)
            if size > 1 and all(len(adj[i]) == size - 1 for i in group):
                if size in previous:
                    cnf.lex([row[i] for row in view for i in previous[size]],
                            [row[i] for row in view for i in group])
                previous[size] = group
    for group in twin_groups:
        for i, j in zip(group, group[1:]):
            cnf.lex(columns[i], columns[j])

    if m > 1:
        _distance(cnf, view, groups, adj, weight, delta, anchored, flip)
        if w > delta and weight > delta:
            _column_bounds(cnf, rows, adj, w, w - delta)
    return cnf.nvars, cnf.clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    coords = meta["coords"]
    n, m = len(coords), instance["M"]
    positive = {lit for lit in model_lits if 0 < lit <= m * n}
    words = [[0] * instance["N"] for _ in range(m)]
    for r, word in enumerate(words):
        for i, coord in enumerate(coords, 1):
            word[coord] = int(r * n + i in positive)
    return {"codewords": words}
