from __future__ import annotations

from bisect import bisect_left
from math import isqrt


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = instance["n"]
    if n == 0:
        return 0, [], {"rows": [], "representatives": []}
    if instance["palette"] <= 0:
        return 1, [[1], [-1]], {}

    domains = [tuple(dict.fromkeys(colors)) for colors in instance["lists"]]
    adjacency = [[] for _ in range(n)]
    for u, v in instance["edges"]:
        if domains[u] and domains[v]:
            adjacency[u].append(v)
            adjacency[v].append(u)
    neighbors = [tuple(sorted(set(row))) for row in adjacency]
    del adjacency

    # Nonadjacent vertices with the same domain and open neighborhood
    # can copy the representative's color in every quotient coloring.
    open_groups = {}
    representatives = [
        open_groups.setdefault((domains[v], neighbors[v]), v)
        for v in range(n)
    ]
    del open_groups
    vertices = [v for v in range(n) if representatives[v] == v]
    if len(vertices) < n:
        neighbors = [
            tuple(w for w in neighbors[v] if representatives[w] == w)
            if representatives[v] == v else ()
            for v in range(n)
        ]

    order = sorted(vertices, key=lambda v: (len(domains[v]), -len(neighbors[v]), v))
    closed_groups = {}
    for v in order:
        adjacent = neighbors[v]
        if adjacent:
            i = bisect_left(adjacent, v)
            closed = adjacent[:i] + (v,) + adjacent[i:]
            closed_groups.setdefault((domains[v], closed), []).append(v)
    twin_groups = [group for group in closed_groups.values() if len(group) > 1]
    del closed_groups

    twin_group = [-1] * n
    for group_id, group in enumerate(twin_groups):
        for v in group:
            twin_group[v] = group_id

    rows = [{} for _ in range(n)]
    owner = []
    for v in vertices:
        start = len(owner)
        rows[v] = {color: start + i for i, color in enumerate(domains[v])}
        owner.extend([v] * len(rows[v]))

    def conflicts():
        for u in vertices:
            group_id = twin_group[u]
            for v in neighbors[u]:
                if v <= u or (group_id >= 0 and group_id == twin_group[v]):
                    continue
                a, b = rows[u], rows[v]
                if len(a) > len(b):
                    a, b = b, a
                for color, x in a.items():
                    y = b.get(color)
                    if y is not None:
                        yield x, y

    parent = [-1] * len(owner)
    degree = [0] * len(owner)

    def find(x: int) -> int:
        while parent[x] >= 0:
            p = parent[x]
            if parent[p] >= 0:
                parent[x] = parent[p]
            x = p
        return x

    def union(x: int, y: int) -> None:
        x, y = find(x), find(y)
        if x == y:
            return
        if parent[x] > parent[y]:
            x, y = y, x
        parent[x] += parent[y]
        parent[y] = x

    for x, y in conflicts():
        union(x, y)
        degree[x] += 1
        degree[y] += 1
    for group in twin_groups:
        for u, v in zip(group, group[1:]):
            for x, y in zip(rows[u].values(), rows[v].values()):
                union(x, y)

    active = bytearray(b"\x01") * len(owner)
    components = {}
    for v in order:
        choices = rows[v].values()
        free = next((x for x in choices if parent[x] == -1), None)
        if free is not None:
            for x in choices:
                active[x] = x == free
        else:
            for x in choices:
                components.setdefault(find(x), []).append(x)

    # Equal supports can exchange colors on their unfixed vertices.
    # Insertion orders the columns by their color at the first vertex.
    groups = {}
    for column in components.values():
        support = tuple(owner[x] for x in column)
        groups.setdefault(support, []).append(column)

    # The lexicographically least coloring in `order` sorts adjacent
    # twins and uses each group's colors in column order on first use.
    for columns in groups.values():
        for rank, column in enumerate(columns):
            for x in column[:rank]:
                active[x] = 0

    nvars = 0
    clauses = []
    add = clauses.append

    def new_vars(count: int) -> list[int]:
        nonlocal nvars
        first = nvars + 1
        nvars += count
        return list(range(first, nvars + 1))

    def ladder(xs: list[int]) -> list[int]:
        prefix = new_vars(len(xs) - 1)
        add([-xs[0], prefix[0]])
        for i in range(1, len(xs) - 1):
            previous, current = prefix[i - 1], prefix[i]
            add([-xs[i], current])
            add([-previous, current])
            add([-xs[i], -previous])
        add([-xs[-1], -prefix[-1]])
        return prefix

    def at_most_one(xs: list[int]) -> None:
        size = len(xs)
        if size <= 6:
            for i, x in enumerate(xs):
                for y in xs[i + 1:]:
                    add([-x, -y])
        elif size <= 15:
            ladder(xs)
        else:
            width = isqrt(size - 1) + 1
            row_vars = new_vars((size + width - 1) // width)
            col_vars = new_vars(width)
            for i, x in enumerate(xs):
                r, c = divmod(i, width)
                add([-x, row_vars[r]])
                add([-x, col_vars[c]])
            at_most_one(row_vars)
            at_most_one(col_vars)

    truth = 0
    if twin_groups:
        truth = new_vars(1)[0]
        add([truth])

    literals = [0] * len(owner)
    row_literals = [[] for _ in range(n)]
    thresholds = {}
    for v in order:
        row = rows[v]
        kept = [x for x in row.values() if active[x]]
        ordered = twin_group[v] >= 0
        prefix = []
        if len(kept) == 2:
            x = new_vars(1)[0]
            xs = [x, -x]
            prefix = [x]
        elif kept:
            xs = new_vars(len(kept))
            add(xs)
            if ordered and len(xs) > 1:
                prefix = ladder(xs)
            else:
                at_most_one(xs)
        else:
            xs = []
            x = new_vars(1)[0]
            add([x])
            add([-x])

        for x, lit in zip(kept, xs):
            literals[x] = lit
        encoded = [literals[x] for x in row.values()]
        row_literals[v] = encoded

        if ordered:
            # With exactly one choice, the ladder gives exact prefix values.
            # Entry j means the chosen color is among the first j colors.
            bounds = [-truth]
            used = 0
            for lit in encoded:
                bound = bounds[-1]
                if lit:
                    bound = prefix[used] if used < len(prefix) else truth
                    used += 1
                bounds.append(bound)
            thresholds[v] = bounds
        if len(kept) != len(row):
            rows[v] = {color: x for color, x in row.items() if active[x]}

    for group in twin_groups:
        for u, v in zip(group, group[1:]):
            previous = None
            for left, right in zip(thresholds[u], thresholds[v][1:]):
                if left == truth or right == -truth or previous == (left, right):
                    continue
                previous = (left, right)
                if right == truth:
                    add([left])
                elif left == -truth:
                    add([-right])
                else:
                    add([-right, left])

    # A full degree within a component certifies that its conflicts form
    # a clique. An AMO can replace all its edge clauses.
    packed = bytearray(len(owner))
    for root, column in components.items():
        size = -parent[root]
        if size >= 7 and len(column) == size:
            if all(degree[x] == size - 1 for x in column):
                at_most_one([literals[x] for x in column if active[x]])
                for x in column:
                    packed[x] = 1
    for x, y in conflicts():
        if not packed[x]:
            add([-literals[x], -literals[y]])

    for columns in groups.values():
        for rank in range(1, min(len(columns), len(columns[0]))):
            previous, current = columns[rank - 1], columns[rank]
            earlier = []
            for i in range(rank, len(current)):
                earlier.append(literals[previous[i - 1]])
                add([-literals[current[i]], *earlier])
                if len(earlier) == 4 and i + 1 < len(current):
                    nvars += 1
                    add([-nvars, *earlier])
                    earlier = [nvars]

    return nvars, clauses, {"rows": row_literals, "representatives": representatives}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    true_literals = set(model_lits)
    rows = meta["rows"]
    coloring = []
    for v, allowed in enumerate(instance["lists"]):
        row = rows[meta["representatives"][v]]
        coloring.append(next(
            color for color, lit in zip(dict.fromkeys(allowed), row)
            if lit and lit in true_literals
        ))
    return {"coloring": coloring}
