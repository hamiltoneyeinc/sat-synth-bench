from __future__ import annotations

from collections import deque
from itertools import combinations
from math import isqrt


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = instance["n"]
    if n == 0:
        return 0, [], {"bags": [], "rows": [], "representatives": []}
    if instance["palette"] <= 0:
        return 1, [[1], [-1]], {}

    domains = [tuple(dict.fromkeys(colors)) for colors in instance["lists"]]
    allowed = [set(colors) for colors in domains]
    neighbors = [set() for _ in range(n)]
    for u, v in instance["edges"]:
        if not allowed[u].isdisjoint(allowed[v]):
            neighbors[u].add(v)
            neighbors[v].add(u)
    del allowed

    # Equal lists and open neighborhoods let nonadjacent twins share a color.
    twins = {}
    representatives = [
        twins.setdefault((domains[v], frozenset(neighbors[v])), v)
        for v in range(n)
    ]
    del twins
    vertices = set(representatives)
    classes = {}
    for v in sorted(vertices):
        neighbors[v].intersection_update(vertices)
        classes.setdefault((domains[v], frozenset(neighbors[v] | {v})), []).append(v)

    # Adjacent twins choose a set of distinct colors. Keep oversized cliques
    # expanded so their original coloring constraints express the contradiction.
    bags = []
    for group in classes.values():
        bags.extend([group] if len(group) <= len(domains[group[0]]) else
                    [[v] for v in group])
    bags.sort(key=lambda bag: (
        len(domains[bag[0]]) - len(bag), -len(neighbors[bag[0]]), bag[0]
    ))
    del classes
    bag_of = [-1] * n
    rows, owner = [], []
    for b, bag in enumerate(bags):
        for v in bag:
            bag_of[v] = b
        colors = domains[bag[0]]
        rows.append({color: len(owner) + i for i, color in enumerate(colors)})
        owner.extend([b] * len(colors))
    graph = [
        {bag_of[v] for v in neighbors[bag[0]]} - {b}
        for b, bag in enumerate(bags)
    ]
    del domains, neighbors
    forward = [sorted(c for c in adjacent if c > b) for b, adjacent in enumerate(graph)]

    def common(a, b):
        if len(a) > len(b):
            a, b = b, a
        return (color for color in a if color in b)

    demand = [len(bag) for bag in bags]

    def conflicts():
        for b, adjacent in enumerate(forward):
            if demand[b]:
                for c in adjacent:
                    if demand[c]:
                        for color in common(rows[b], rows[c]):
                            yield rows[b][color], rows[c][color]

    degree = [0] * len(owner)
    for x, y in conflicts():
        degree[x] += 1
        degree[y] += 1

    # A bag can be removed once it can fill itself with conflict-free colors.
    # Removals preserve the available colors of every bag still in the graph.
    free_count = [sum(degree[x] == 0 for x in row.values()) for row in rows]
    ready = deque(b for b, count in enumerate(free_count) if count >= demand[b])
    while ready:
        b = ready.popleft()
        demand[b] = 0
        for c in sorted(graph[b]):
            if demand[c]:
                for color in common(rows[b], rows[c]):
                    y = rows[c][color]
                    degree[y] -= 1
                    if degree[y] == 0:
                        free_count[c] += 1
                        if free_count[c] == demand[c]:
                            ready.append(c)
    fixed = [
        [x for x in row.values() if degree[x] == 0][:len(bag)]
        for row, bag in zip(rows, bags)
    ]
    demand = [len(bag) - len(free) for bag, free in zip(bags, fixed)]

    parent = [-1] * len(owner)

    def find(x: int) -> int:
        while parent[x] >= 0:
            p = parent[x]
            if parent[p] >= 0:
                parent[x] = parent[p]
            x = p
        return x

    for x, y in conflicts():
        a, b = find(x), find(y)
        if a != b:
            if parent[a] > parent[b]:
                a, b = b, a
            parent[a] += parent[b]
            parent[b] = a

    active = bytearray(len(owner))
    components = {}
    for x, b in enumerate(owner):
        if demand[b] and degree[x]:
            active[x] = 1
            components.setdefault(find(x), []).append(x)

    # Each component uses one color. Equal bag supports induce the same
    # conflict graph, so their columns can be permuted independently.
    groups = {}
    for column in components.values():
        support = tuple(owner[x] for x in column)
        groups.setdefault(support, []).append(column)
    for support, columns in groups.items():
        capacity = 0
        for i, b in enumerate(support):
            capacity += demand[b]
            # Every earlier lexicographic column must occur in this prefix
            # if the current column has occurred there.
            for rank in range(capacity, len(columns)):
                active[columns[rank][i]] = 0

    nvars = 0
    clauses = []
    add = clauses.append

    def new_vars(count: int) -> list[int]:
        nonlocal nvars
        start = nvars + 1
        nvars += count
        return list(range(start, nvars + 1))

    def at_most_one(xs: list[int]) -> None:
        size = len(xs)
        if size <= 6:
            for x, y in combinations(xs, 2):
                add([-x, -y])
        elif size <= 15:
            prefix = new_vars(size - 1)
            add([-xs[0], prefix[0]])
            for i in range(1, size - 1):
                add([-xs[i], prefix[i]])
                add([-prefix[i - 1], prefix[i]])
                add([-xs[i], -prefix[i - 1]])
            add([-xs[-1], -prefix[-1]])
        else:
            width = isqrt(size - 1) + 1
            rr = new_vars((size + width - 1) // width)
            cc = new_vars(width)
            for i, x in enumerate(xs):
                r, c = divmod(i, width)
                add([-x, rr[r]])
                add([-x, cc[c]])
            at_most_one(rr)
            at_most_one(cc)

    def totalizer(xs: list[int], limit: int) -> list[int]:
        if len(xs) == 1:
            return xs
        middle = len(xs) // 2
        left = totalizer(xs[:middle], limit)
        right = totalizer(xs[middle:], limit)
        out = new_vars(min(limit, len(left) + len(right)))
        # out[t - 1] represents at least t true inputs.
        for i in range(len(left) + 1):
            for j in range(min(len(right), len(out) - i) + 1):
                t = i + j
                if t:
                    clause = [out[t - 1]]
                    if i:
                        clause.append(-left[i - 1])
                    if j:
                        clause.append(-right[j - 1])
                    add(clause)
                if t < len(out):
                    clause = [-out[t]]
                    if i < len(left):
                        clause.append(left[i])
                    if j < len(right):
                        clause.append(right[j])
                    add(clause)
        return out

    def exactly(xs: list[int], count: int) -> None:
        size = len(xs)
        if count > size:
            # A local impossible color requirement, including an empty list.
            x = new_vars(1)[0]
            add([x])
            add([-x])
            return
        if count > size - count:
            xs = [-x for x in xs]
            count = size - count
        if count == 0:
            for x in xs:
                add([-x])
        elif count == 1:
            add(xs)
            at_most_one(xs)
        elif size <= 6:
            for subset in combinations(xs, count + 1):
                add([-x for x in subset])
            for subset in combinations(xs, size - count + 1):
                add(list(subset))
        else:
            out = totalizer(xs, count + 1)
            add([out[count - 1]])
            add([-out[count]])

    literals = [0] * len(owner)
    residual = []
    for row, free, need in zip(rows, fixed, demand):
        for x, lit in zip(free, new_vars(len(free))):
            literals[x] = lit
            add([lit])
        choices = {color: x for color, x in row.items() if active[x]}
        residual.append(choices)
        if need == 1 and len(choices) == 2:
            x = new_vars(1)[0]
            xs = [x, -x]
        else:
            xs = new_vars(len(choices))
            exactly(xs, need)
        for x, lit in zip(choices.values(), xs):
            literals[x] = lit

    packed = [0] * len(owner)
    block_id = 0
    for support, columns in groups.items():
        size = len(support)
        degrees = [degree[x] for x in columns[0]]
        clique = min(degrees) == size - 1
        blocks = []
        if clique:
            blocks = [range(size)]
        elif size >= 7 and 2 * sum(degrees) >= size * (size - 1):
            # Share a greedy clique partition across identical supports.
            for i, b in enumerate(support):
                for block in blocks:
                    if all(support[j] in graph[b] for j in block):
                        block.append(i)
                        break
                else:
                    blocks.append([i])
        for column in columns:
            for block in blocks:
                kept = [column[i] for i in block if literals[column[i]]]
                if len(kept) >= 7:
                    block_id += 1
                    at_most_one([literals[x] for x in kept])
                    for x in kept:
                        packed[x] = block_id

        # In a clique column each color occurs at most once. Earlier use
        # of the left column then suffices whenever the right is used here.
        for previous, current in zip(columns, columns[1:]):
            if not literals[current[-1]]:
                break
            earlier = []
            for i, b in enumerate(support):
                left, right = literals[previous[i]], literals[current[i]]
                both = left and right and demand[b] > 1
                if right:
                    add([-right, left, *earlier] if both else [-right, *earlier])
                if left and i + 1 < size:
                    if both and not clique:
                        witness = new_vars(1)[0]
                        add([-witness, left])
                        add([-witness, -right])
                        left = witness
                    earlier.append(left)
                    if len(earlier) == 4 and i + 2 < size:
                        prefix = new_vars(1)[0]
                        add([-prefix, *earlier])
                        earlier = [prefix]

    for b, adjacent in enumerate(forward):
        a = residual[b]
        if not a:
            continue
        for c in adjacent:
            d = residual[c]
            overlap = 0
            for color in common(a, d):
                x, y = a[color], d[color]
                overlap += 1
                if not packed[x] or packed[x] != packed[y]:
                    add([-literals[x], -literals[y]])
            # A saturated adjacent pair must use every color in its union.
            need = demand[b] + demand[c]
            if overlap and need > 2 and need == len(a) + len(d) - overlap:
                for color, x in a.items():
                    add([literals[x], literals[d[color]]] if color in d else [literals[x]])
                for color, y in d.items():
                    if color not in a:
                        add([literals[y]])

    decoded = [[(c, literals[x]) for c, x in row.items() if literals[x]] for row in rows]
    return nvars, clauses, {"bags": bags, "rows": decoded, "representatives": representatives}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    true_literals = set(model_lits)
    coloring = [0] * instance["n"]
    for bag, row in zip(meta["bags"], meta["rows"]):
        colors = (color for color, lit in row if lit in true_literals)
        for v in bag:
            coloring[v] = next(colors)
    return {"coloring": [coloring[v] for v in meta["representatives"]]}
