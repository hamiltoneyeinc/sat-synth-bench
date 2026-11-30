from itertools import combinations, groupby, islice
from math import isqrt


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = instance["n"]
    if n == 0:
        return 0, [], {"rows": []}
    if instance["palette"] <= 0:
        return 1, [[1], [-1]], {"rows": []}

    edges = instance["edges"]
    degree = [0] * n
    for u, v in edges:
        degree[u] += 1
        degree[v] += 1

    # A vertex can switch to one of its d + 1 retained colors in any
    # proper coloring. Applying these switches one at a time preserves it.
    domains = []
    for colors, count in zip(instance["lists"], degree):
        distinct = (color for color, _ in groupby(colors))
        domains.append(dict.fromkeys(islice(distinct, count + 1)).keys())

    neighbors = [{} for _ in range(n)]
    for u, v in edges:
        if v not in neighbors[u] and not domains[u].isdisjoint(domains[v]):
            neighbors[u][v] = None
            neighbors[v][u] = None

    # Disjoint domains remove edges from the degree bound.
    trimmed = []
    for v, domain in enumerate(domains):
        limit = len(neighbors[v]) + 1
        if len(domain) > limit:
            domains[v] = dict.fromkeys(islice(domain, limit)).keys()
            trimmed.append(v)

    for u in trimmed:
        for v in tuple(neighbors[u]):
            if domains[u].isdisjoint(domains[v]):
                del neighbors[u][v]
                del neighbors[v][u]

    rows = [{} for _ in range(n)]
    clauses = []
    add = clauses.append
    nvars = 0

    def fresh():
        nonlocal nvars
        nvars += 1
        return nvars

    def at_most_one(lits):
        count = len(lits)
        if count <= 6:
            for left, right in combinations(lits, 2):
                add([-left, -right])
        elif count < 36:
            first, second = lits[:2]
            prefix = fresh()
            clauses.extend(([-first, -second], [-first, prefix], [-second, prefix]))
            for lit in lits[2:-2]:
                extended = fresh()
                clauses.extend(([-lit, -prefix], [-lit, extended], [-prefix, extended]))
                prefix = extended
            first, second = lits[-2:]
            clauses.extend(([-first, -second], [-first, -prefix], [-second, -prefix]))
        else:
            # Distinct cells differ in at least one coordinate.
            width = isqrt(count - 1) + 1
            height = (count + width - 1) // width
            row_vars = [fresh() for _ in range(height)]
            column_vars = [fresh() for _ in range(width)]
            for index, lit in enumerate(lits):
                row, column = divmod(index, width)
                add([-lit, row_vars[row]])
                add([-lit, column_vars[column]])
            at_most_one(row_vars)
            at_most_one(column_vars)

    def encode_row(row):
        if not row:
            impossible = fresh()
            clauses.extend(([impossible], [-impossible]))
        elif len(row) == 2:
            first, second = row
            row[first] = fresh()
            row[second] = -row[first]
        else:
            for color in row:
                row[color] = fresh()
            lits = list(row.values())
            add(lits)
            at_most_one(lits)

    def add_precedence(vertices, colors):
        limit = min(len(vertices), max(32, 2 * len(colors)))
        for rank in range(1, len(colors)):
            lower, higher = colors[rank - 1], colors[rank]
            earliest = rows[vertices[rank - 1]]
            if len(earliest) == 1:
                continue
            prefix = [earliest[lower]]
            for index in range(rank, limit):
                row = rows[vertices[index]]
                add([-row[higher], *prefix])
                if index + 1 == limit:
                    break
                prefix.append(row[lower])
                if len(prefix) == 4:
                    used = fresh()
                    add([-used, *prefix])
                    for lit in prefix:
                        add([-lit, used])
                    prefix = [used]

    def priority(v):
        return len(domains[v]), -len(neighbors[v]), v

    visited = bytearray(n)
    for root in range(n):
        if visited[root]:
            continue
        visited[root] = 1
        if not neighbors[root]:
            if domains[root]:
                rows[root][next(iter(domains[root]))] = 0
            encode_row(rows[root])
            continue

        component = [root]
        for u in component:
            for v in neighbors[u]:
                if not visited[v]:
                    visited[v] = 1
                    component.append(v)
        component.sort(key=priority)
        complete = all(len(neighbors[v]) == len(component) - 1 for v in component)

        supports = {}
        for v in component:
            for color in domains[v]:
                supports.setdefault(color, []).append(v)
        equivalent = {}
        for color, support in supports.items():
            equivalent.setdefault(tuple(support), []).append(color)

        # Equal supports allow independent color renaming by first use.
        # Color rank r can first occur at support position r or later.
        groups = []
        for support, colors in equivalent.items():
            vertices = list(support)
            if len(colors) > 1 and len(vertices) > 2:
                adjacent = neighbors[vertices[0]]
                for index in range(1, len(vertices)):
                    if vertices[index] in adjacent:
                        if index > 1:
                            vertices.insert(1, vertices.pop(index))
                        break
            colors.sort()
            del colors[len(vertices):]
            for rank, color in enumerate(colors):
                for v in vertices[rank:]:
                    rows[v][color] = 0
            groups.append((vertices, colors))

        for v in component:
            encode_row(rows[v])

        require_every_color = complete and (
            sum(len(colors) for _, colors in groups) == len(component)
        )
        clique_colors = set()
        for vertices, colors in groups:
            size = len(vertices)
            # A complete support permits one AMO per color on that support.
            complete_support = complete or (
                size >= 8
                and all(len(neighbors[v]) >= size - 1 for v in vertices)
                and all(v in neighbors[u] for u, v in combinations(vertices, 2))
            )
            if complete_support:
                for rank, color in enumerate(colors):
                    lits = [rows[v][color] for v in vertices[rank:]]
                    at_most_one(lits)
                    if require_every_color:
                        add(lits)
                clique_colors.update(colors)

        if not complete:
            edge_rows = rows
            if clique_colors:
                edge_rows = {
                    v: {color: lit for color, lit in rows[v].items()
                        if color not in clique_colors}
                    for v in component
                }
            for u in component:
                left = edge_rows[u]
                if not left:
                    continue
                for v in neighbors[u]:
                    if v <= u:
                        continue
                    right = edge_rows[v]
                    smaller, larger = left, right
                    if len(smaller) > len(larger):
                        smaller, larger = larger, smaller
                    for color, lit in smaller.items():
                        other = larger.get(color)
                        if other is not None:
                            add([-lit, -other])

        # On a uniform clique, triangular domains and distinctness already
        # force color r at position r for each retained rank.
        if not (complete and len(groups) == 1):
            for vertices, colors in groups:
                if len(colors) > 1:
                    add_precedence(vertices, colors)

    return nvars, clauses, {"rows": rows}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positive = {lit for lit in model_lits if lit > 0}
    return {
        "coloring": [
            next(
                int(color)
                for color, lit in row.items()
                if (abs(lit) in positive) == (lit > 0)
            )
            for row in meta["rows"]
        ]
    }
