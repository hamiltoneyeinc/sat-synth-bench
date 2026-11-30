from math import isqrt


def _at_most_one(literals, add, new_var):
    size = len(literals)
    if size <= 6:
        for i, literal in enumerate(literals):
            for j in range(i):
                add([-literal, -literals[j]])
        return

    if size < 32:
        previous = literals[0]
        for literal in literals[1:-1]:
            prefix = new_var()
            add([-previous, -literal])
            add([-previous, prefix])
            add([-literal, prefix])
            previous = prefix
        add([-previous, -literals[-1]])
        return

    width = isqrt(size - 1) + 1
    height = (size + width - 1) // width
    row_vars = [new_var() for _ in range(height)]
    column_vars = [new_var() for _ in range(width)]
    for index, literal in enumerate(literals):
        row, column = divmod(index, width)
        add([-literal, row_vars[row]])
        add([-literal, column_vars[column]])
    _at_most_one(row_vars, add, new_var)
    _at_most_one(column_vars, add, new_var)


def _first_use_order(rows, vertices, colors, add, new_var):
    for rank in range(1, len(colors)):
        color = colors[rank]
        predecessor = colors[rank - 1]
        prefix = [rows[vertices[rank - 1]][predecessor]]
        for vertex in vertices[rank:]:
            if len(prefix) == 4:
                used = new_var()
                add([-used, *prefix])
                for literal in prefix:
                    add([-literal, used])
                prefix = [used]

            row = rows[vertex]
            add([-row[color], *prefix])
            prefix.append(row[predecessor])


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = instance["n"]
    domains = [dict.fromkeys(colors) for colors in instance["lists"]]
    if any(not domain for domain in domains):
        return 1, [[1], [-1]], {"rows": []}

    # An edge with disjoint domains cannot constrain either endpoint.
    domain_keys = [domain.keys() for domain in domains]
    neighbors = [{} for _ in range(n)]
    for u, v in instance["edges"]:
        if not domain_keys[u].isdisjoint(domain_keys[v]):
            neighbors[u][v] = None
            neighbors[v][u] = None

    rows = [{} for _ in range(n)]
    clauses = []
    add = clauses.append
    nvars = 0

    def new_var():
        nonlocal nvars
        nvars += 1
        return nvars

    def priority(vertex):
        return len(domains[vertex]), -len(neighbors[vertex]), vertex

    visited = bytearray(n)
    for root in range(n):
        if visited[root]:
            continue
        visited[root] = 1

        if not neighbors[root]:
            color = next(iter(domains[root]))
            literal = new_var()
            rows[root][color] = literal
            add([literal])
            continue

        component = [root]
        for vertex in component:
            for neighbor in neighbors[vertex]:
                if not visited[neighbor]:
                    visited[neighbor] = 1
                    component.append(neighbor)

        component.sort(key=priority)
        second = min(neighbors[component[0]], key=priority)
        component.remove(second)
        component.insert(1, second)

        # Colors with identical availability can be renamed independently
        # within this component, in the order of their first use.
        supports = {}
        for vertex in component:
            for color in domains[vertex]:
                supports.setdefault(color, []).append(vertex)

        equivalent = {}
        for color, vertices in supports.items():
            equivalent.setdefault(tuple(vertices), []).append(color)

        for vertices, colors in equivalent.items():
            del colors[len(vertices):]
            for rank, color in enumerate(colors):
                for vertex in vertices[rank:]:
                    rows[vertex][color] = 0

        for vertex in component:
            row = rows[vertex]
            if len(row) == 2:
                first, second = row
                literal = new_var()
                row[first] = literal
                row[second] = -literal
                continue

            for color in row:
                row[color] = new_var()
            literals = list(row.values())
            add(literals)
            _at_most_one(literals, add, new_var)

        for vertices, colors in equivalent.items():
            _first_use_order(rows, vertices, colors, add, new_var)

        size = len(component)
        if size > 2 and all(len(neighbors[v]) == size - 1 for v in component):
            by_color = {}
            for vertex in component:
                for color, literal in rows[vertex].items():
                    by_color.setdefault(color, []).append(literal)

            # A clique using exactly as many available colors as vertices
            # must use each color once.
            require_every_color = len(by_color) == size
            for literals in by_color.values():
                _at_most_one(literals, add, new_var)
                if require_every_color:
                    add(literals)
            continue

        for u in component:
            left = rows[u]
            for v in neighbors[u]:
                if v <= u:
                    continue
                right = rows[v]
                if len(left) <= len(right):
                    smaller, larger = left, right
                else:
                    smaller, larger = right, left
                for color, literal in smaller.items():
                    other = larger.get(color)
                    if other is not None:
                        add([-literal, -other])

    return nvars, clauses, {"rows": rows}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    true_vars = {literal for literal in model_lits if literal > 0}
    coloring = [
        next(
            int(color)
            for color, literal in row.items()
            if (literal > 0) == (abs(literal) in true_vars)
        )
        for row in meta["rows"]
    ]
    return {"coloring": coloring}
