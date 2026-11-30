from __future__ import annotations

from math import isqrt


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = instance["n"]
    if n == 0:
        return 0, [], {"bags": [], "rows": [], "representatives": []}
    if instance["palette"] <= 0:
        return 1, [[1], [-1]], {}

    domains = [tuple(dict.fromkeys(colors)) for colors in instance["lists"]]
    domain_sets = [set(colors) for colors in domains]
    neighbors = [set() for _ in range(n)]
    for u, v in instance["edges"]:
        if not domain_sets[u].isdisjoint(domain_sets[v]):
            neighbors[u].add(v)
            neighbors[v].add(u)
    del domain_sets

    # Equal lists and open neighborhoods allow vertices to share a color.
    open_groups = {}
    representatives = [
        open_groups.setdefault((domains[v], frozenset(neighbors[v])), v)
        for v in range(n)
    ]
    del open_groups
    vertices = set(representatives)

    # Each closed-neighborhood class needs a set of distinct colors.
    closed_groups = {}
    for v in sorted(vertices):
        neighbors[v].intersection_update(vertices)
        closed = frozenset(neighbors[v] | {v})
        closed_groups.setdefault((domains[v], closed), []).append(v)
    bags = sorted(closed_groups.values(), key=lambda bag: (
        len(domains[bag[0]]) - len(bag), -len(neighbors[bag[0]]), bag[0]
    ))
    del closed_groups

    bag_of = [-1] * n
    rows = []
    owner = []
    for b, bag in enumerate(bags):
        for v in bag:
            bag_of[v] = b
        colors = domains[bag[0]]
        start = len(owner)
        rows.append({color: start + i for i, color in enumerate(colors)})
        owner.extend([b] * len(colors))
    graph = [
        sorted({bag_of[w] for w in neighbors[bag[0]] if bag_of[w] > b})
        for b, bag in enumerate(bags)
    ]
    del domains, neighbors

    def conflicts():
        for u, adjacent in enumerate(graph):
            for v in adjacent:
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

    for x, y in conflicts():
        degree[x] += 1
        degree[y] += 1
        a, b = find(x), find(y)
        if a != b:
            if parent[a] > parent[b]:
                a, b = b, a
            parent[a] += parent[b]
            parent[b] = a

    # A color with no external conflicts can replace any color in its bag.
    fixed = []
    demand = []
    active = bytearray(len(owner))
    components = {}
    for bag, row in zip(bags, rows):
        free = [x for x in row.values() if degree[x] == 0][:len(bag)]
        fixed.append(free)
        need = len(bag) - len(free)
        demand.append(need)
        if need:
            for x in row.values():
                if degree[x]:
                    active[x] = 1
                    components.setdefault(find(x), []).append(x)

    # Columns with equal support have identical conflict edges on that support.
    groups = {}
    for column in components.values():
        support = tuple(owner[x] for x in column)
        groups.setdefault(support, []).append(column)
    for support, columns in groups.items():
        capacity = 0
        for i, b in enumerate(support):
            capacity += demand[b]
            # Lex order requires every earlier column to have appeared by here.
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
            for i, x in enumerate(xs):
                for y in xs[i + 1:]:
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
            rows_aux = new_vars((size + width - 1) // width)
            cols_aux = new_vars(width)
            for i, x in enumerate(xs):
                r, c = divmod(i, width)
                add([-x, rows_aux[r]])
                add([-x, cols_aux[c]])
            at_most_one(rows_aux)
            at_most_one(cols_aux)

    def totalizer(xs: list[int], limit: int) -> list[int]:
        if len(xs) == 1:
            return xs
        mid = len(xs) // 2
        left = totalizer(xs[:mid], limit)
        right = totalizer(xs[mid:], limit)
        out = new_vars(min(limit, len(left) + len(right)))
        # out[t - 1] is true exactly when at least t inputs are true.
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
        else:
            thresholds = totalizer(xs, count + 1)
            add([thresholds[count - 1]])
            add([-thresholds[count]])

    literals = [0] * len(owner)
    for row, free, need in zip(rows, fixed, demand):
        for x, lit in zip(free, new_vars(len(free))):
            literals[x] = lit
            add([lit])
        choices = [x for x in row.values() if active[x]]
        if need == 1 and len(choices) == 2:
            x = new_vars(1)[0]
            xs = [x, -x]
        else:
            xs = new_vars(len(choices))
            exactly(xs, need)
        for x, lit in zip(choices, xs):
            literals[x] = lit

    # Full component degree certifies adjacency between every retained pair.
    packed = bytearray(len(owner))
    for root, column in components.items():
        kept = [x for x in column if active[x]]
        if len(kept) >= 7 and all(degree[x] == -parent[root] - 1 for x in kept):
            at_most_one([literals[x] for x in kept])
            for x in kept:
                packed[x] = 1
    for x, y in conflicts():
        if literals[x] and literals[y] and not packed[x]:
            add([-literals[x], -literals[y]])

    # Sort interchangeable columns lexicographically with true before false.
    # An earlier favorable difference licenses a later reverse difference.
    for support, columns in groups.items():
        for rank in range(1, len(columns)):
            previous, current = columns[rank - 1], columns[rank]
            if not literals[current[-1]]:
                break
            earlier = []
            for i, b in enumerate(support):
                left = literals[previous[i]]
                right = literals[current[i]]
                can_coexist = left and right and demand[b] > 1
                if right:
                    if can_coexist:
                        add([-right, left, *earlier])
                    else:
                        add([-right, *earlier])
                if left and i + 1 < len(support):
                    if can_coexist:
                        witness = new_vars(1)[0]
                        add([-witness, left])
                        add([-witness, -right])
                        left = witness
                    earlier.append(left)
                    if len(earlier) == 4 and i + 2 < len(support):
                        prefix = new_vars(1)[0]
                        add([-prefix, *earlier])
                        earlier = [prefix]

    decoded_rows = [
        [(color, literals[x]) for color, x in row.items() if literals[x]]
        for row in rows
    ]
    return nvars, clauses, {
        "bags": bags,
        "rows": decoded_rows,
        "representatives": representatives,
    }


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    true_literals = set(model_lits)
    coloring = [0] * instance["n"]
    for bag, row in zip(meta["bags"], meta["rows"]):
        colors = (color for color, lit in row if lit in true_literals)
        for v in bag:
            coloring[v] = next(colors)
    return {"coloring": [coloring[v] for v in meta["representatives"]]}
