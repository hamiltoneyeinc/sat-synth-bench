"""Sparse SAT encoding of L(2,1)-labeling with local all-different constraints."""

from bisect import bisect_right
from itertools import combinations
from math import isqrt


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n, span = instance["n"], instance["span"]
    if n == 0:
        return 0, [], {"starts": [], "labels": []}
    if span < 0:
        return 1, [[1], [-1]], {}

    adj = [set() for _ in range(n)]
    for u, v in instance["edges"]:
        if u != v:
            adj[u].add(v)
            adj[v].add(u)
    neighbors = [tuple(sorted(row)) for row in adj]
    degree = list(map(len, neighbors))
    stars, closed = {}, {}
    for u, row in enumerate(neighbors):
        if row:
            stars.setdefault(row, []).append(u)
            closed.setdefault(tuple(sorted((*row, u))), []).append(u)

    cap = [-1] * n
    components = []
    for root in range(n):
        if cap[root] >= 0 or not degree[root]:
            continue
        vertices = [root]
        cap[root] = 0
        for u in vertices:
            for v in neighbors[u]:
                if cap[v] < 0:
                    cap[v] = 0
                    vertices.append(v)
        anchor = min(vertices, key=lambda u: (-degree[u], u))
        delta = degree[anchor]
        # Even labels or greedy labeling give these two universal bounds.
        limit = min(span, 2 * (len(vertices) - 1), delta * (delta + 2))
        if sum(degree[u] for u in vertices) == 2 * (len(vertices) - 1):
            # A tree vertex's children avoid the parent window and grandparent
            # label, then use distinct labels from the remaining choices.
            limit = min(limit, delta + 2)
        for u in vertices:
            cap[u] = limit
        tie = min(neighbors[anchor], key=lambda u: (-degree[u], u))
        components.append((vertices, anchor, tie if limit % 2 == 0 else -1))

    # Reflect, shift the minimum to zero, then sort the twin classes.
    # Prioritizing the anchor and tie vertex preserves the reflection clauses.
    anchors = {a for _, a, _ in components}
    ties = {b for _, _, b in components if b >= 0}
    low, high = [0] * n, cap[:]
    for u in anchors:
        high[u] = cap[u] // 2
    orders, ordered = [], set()
    for gap, classes in ((1, stars), (2, closed)):
        for group in classes.values():
            if len(group) < 2:
                continue
            group = sorted(group, key=lambda u: (u not in anchors, u not in ties, u))
            orders.append((gap, group))
            ordered.update(group)
            for i, u in enumerate(group):
                low[u] = gap * i
                high[u] = min(high[u], cap[u] - gap * (len(group) - 1 - i))

    nvars, clauses = 0, []
    add = clauses.append

    def fresh():
        nonlocal nvars
        nvars += 1
        return nvars

    def amo(xs):
        """Enforce AMO and return literals covering any true input."""
        if len(xs) <= 8:
            clauses.extend([-x, -y] for x, y in combinations(xs, 2))
            return xs
        width = isqrt(len(xs) - 1) + 1
        rows = [fresh() for _ in range((len(xs) + width - 1) // width)]
        cols = [fresh() for _ in range(width)]
        for i, x in enumerate(xs):
            r, c = divmod(i, width)
            add([-x, rows[r]])
            add([-x, cols[c]])
        amo(rows)
        amo(cols)
        return rows

    def occurrence(xs, cover):
        if len(xs) == 1:
            return xs[0]
        p = fresh()
        clauses.extend([-x, p] for x in cover)
        add([-p] + xs)
        return p

    def at_most(xs, k):
        if k >= len(xs):
            return
        if k == 0:
            clauses.extend([-x] for x in xs)
        elif k == 1:
            amo(xs)
        else:
            prev = [xs[0]]
            for i, x in enumerate(xs[1:], 1):
                if i >= k:
                    add([-x, -prev[k - 1]])
                if i == len(xs) - 1:
                    break
                curr = [fresh() for _ in range(min(i + 1, k))]
                add([-x, curr[0]])
                clauses.extend([-y, curr[j]] for j, y in enumerate(prev))
                clauses.extend([-x, -prev[j], z] for j, z in enumerate(curr[1:]))
                prev = curr

    def ordered_amo(xs):
        if len(xs) == 1:
            add(xs)
            return []
        prefixes = [xs[0]]
        for x in xs[1:-1]:
            prev, p = prefixes[-1], fresh()
            clauses.extend(([-prev, -x], [-prev, p], [-x, p], [-p, prev, x]))
            prefixes.append(p)
        add([-prefixes[-1], -xs[-1]])
        add([prefixes[-1], xs[-1]])
        return prefixes

    starts, labels = [0] * n, [[] for _ in range(n)]
    domains = [{} for _ in range(n)]
    prefixes = {}
    for u, d in enumerate(degree):
        if not d:
            continue
        if d > cap[u] - 1:
            allowed = []
        elif d == cap[u] - 1:
            allowed = [a for a in (0, cap[u]) if low[u] <= a <= high[u]]
        else:
            allowed = list(range(low[u], high[u] + 1))
        # Keep a forbidden literal for an empty domain so every clause is nonempty.
        labels[u] = allowed or [0]
        starts[u] = nvars + 1
        domains[u] = {a: fresh() for a in labels[u]}
        xs = list(domains[u].values())
        if u in ordered:
            prefixes[u] = ordered_amo(xs)
        else:
            add(xs)
            amo(xs)
        if not allowed:
            add([-xs[0]])

    for vertices, a, b in components:
        zeros = [domains[u][0] for u in vertices if 0 in domains[u]]
        if zeros:
            add(zeros)
        mid = cap[a] // 2
        if b >= 0 and mid in domains[a]:
            clauses.extend([-domains[a][mid], -x] for c, x in domains[b].items() if c > mid)
    for gap, group in orders:
        for u, v in zip(group, group[1:]):
            tests = prefixes[v] + [domains[v][labels[v][-1]]]
            for b, p in zip(labels[v], tests):
                cut = bisect_right(labels[u], b - gap)
                if cut == len(labels[u]):
                    break
                add([-p, prefixes[u][cut - 1]] if cut else [-p])

    def columns(vertices):
        cols = {}
        for u in vertices:
            for a, x in domains[u].items():
                cols.setdefault(a, []).append(x)
        return cols

    # Generate all-different constraints on a bounded number of square cliques.
    square_pairs = set()
    for vertices, anchor, _ in components:
        k = cap[anchor] + 1
        if len(vertices) > 256 or k > len(vertices) + 3:
            continue
        square = {}
        for u in vertices:
            row = adj[u].copy()
            for v in neighbors[u]:
                row.update(adj[v])
            row.discard(u)
            square[u] = row
        order = sorted(vertices, key=lambda u: (-len(square[u]), -degree[u], u))
        candidates = set()
        for u in order[:16]:
            for seed in ((u,), (u,) + neighbors[u]):
                clique = list(seed[:k + 1])
                common = square[u].copy()
                for v in clique[1:]:
                    common.intersection_update(square[v])
                for v in order:
                    if not common or len(clique) == k + 1:
                        break
                    if v in common:
                        clique.append(v)
                        common.intersection_update(square[v])
                if len(clique) >= max(4, k - 3):
                    candidates.add(tuple(sorted(clique)))
        selected = []
        for clique in sorted(candidates, key=lambda row: (-len(row), row)):
            members = set(clique)
            if any(members <= larger for larger in selected):
                continue
            selected.append(members)
            square_pairs.update(combinations(clique, 2))
            cols = columns(clique)
            slack = len(cols) - len(clique)
            if slack <= 0:
                core = sorted(clique, key=lambda u: (len(domains[u]), u))[:len(cols)]
                for a, xs in cols.items():
                    amo(xs)
                    add([domains[u][a] for u in core if a in domains[u]] or xs)
            else:
                at_most([-occurrence(xs, amo(xs)) for xs in cols.values()], slack)
            if len(selected) == 6:
                break

    small_pairs = set()
    for row, centers in stars.items():
        d = len(row)
        large = d > 8
        if not large:
            small_pairs.update(pair for pair in combinations(row, 2)
                               if pair[1] not in adj[pair[0]] and pair not in square_pairs)
            if d < 2 or any(len(domains[u]) > d + 3 for u in row):
                continue
        cols = columns(row)
        spare = len(cols) - d
        tight_centers = []
        if spare <= 3:
            for u in centers:
                loose, tight = [], {}
                for a, x in domains[u].items():
                    excluded = sum(b in cols for b in (a - 1, a, a + 1))
                    if excluded > spare:
                        add([-x])
                    elif excluded == spare:
                        tight[a] = x
                    else:
                        loose.append(x)
                if tight and not large:
                    tight_centers.append((loose, tight))

        missing = []
        for b, xs in cols.items():
            close = (b - 1, b, b + 1)
            if not large:
                for loose, tight in tight_centers:
                    exceptions = [tight[a] for a in close if a in tight]
                    if len(exceptions) < len(tight):
                        add(xs + loose + exceptions)
                continue
            cover = amo(xs)
            blocked = [domains[u][a] for u in centers for a in close if a in domains[u]]
            if 0 <= spare <= 3:
                p = occurrence(xs, cover)
                missing.append(-p)
                cover = [p]
            elif len(cover) * len(blocked) > len(cover) + len(blocked):
                p = fresh()
                clauses.extend([-x, p] for x in cover)
                cover = [p]
            clauses.extend([-x, -y] for x in cover for y in blocked)
        if missing:
            at_most(missing, spare)

    for u, v in sorted(small_pairs):
        left, right = domains[u], domains[v]
        if len(left) > len(right):
            left, right = right, left
        clauses.extend([-x, -right[a]] for a, x in left.items() if a in right)
    for u, row in enumerate(neighbors):
        if degree[u] > 8:
            continue
        for v in row:
            if v <= u or degree[v] > 8:
                continue
            left, right = domains[u], domains[v]
            equal_covered = (u, v) in square_pairs
            for a, x in left.items():
                for b in (a - 1, a, a + 1):
                    if b in right and (a != b or not equal_covered):
                        add([-x, -right[b]])
            for src, dst in ((left, right), (right, left)):
                if len(dst) <= 5:
                    for a, x in src.items():
                        support = [y for b, y in dst.items() if abs(a - b) >= 2]
                        if len(support) <= 2 and len(support) < len(dst):
                            add([-x] + support)

    return nvars, clauses, {"starts": starts, "labels": labels}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positive = {lit for lit in model_lits if lit > 0}
    return {"labeling": [
        next(a for i, a in enumerate(allowed) if start + i in positive) if allowed else 0
        for start, allowed in zip(meta["starts"], meta["labels"])
    ]}
