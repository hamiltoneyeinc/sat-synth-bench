from itertools import combinations
from math import isqrt


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = instance["n"]
    domains = [dict.fromkeys(colors) for colors in instance["lists"]]
    clauses = []
    emit = clauses.append
    nvars = 0

    def fresh():
        nonlocal nvars
        nvars += 1
        return nvars

    def at_most_one(lits):
        count = len(lits)
        if count <= 6:
            for left, right in combinations(lits, 2):
                emit([-left, -right])
        elif count < 48:
            first, second, *middle, penultimate, last = lits
            previous = fresh()
            emit([-first, -second])
            emit([-first, previous])
            emit([-second, previous])
            for lit in middle:
                current = fresh()
                emit([-lit, -previous])
                emit([-lit, current])
                emit([-previous, current])
                previous = current
            emit([-penultimate, -last])
            emit([-penultimate, -previous])
            emit([-last, -previous])
        else:
            # Distinct cells differ in their row, column, or both.
            width = isqrt(count - 1) + 1
            rows = [fresh() for _ in range((count + width - 1) // width)]
            columns = [fresh() for _ in range(width)]
            for index, lit in enumerate(lits):
                row, column = divmod(index, width)
                emit([-lit, rows[row]])
                emit([-lit, columns[column]])
            at_most_one(rows)
            at_most_one(columns)

    def encode_domain(domain):
        size = len(domain)
        if size == 0:
            # Represent the impossible local choice with nonempty clauses.
            lit = fresh()
            emit([lit])
            emit([-lit])
        elif size == 2:
            first, second = domain
            lit = fresh()
            domain[first] = lit
            domain[second] = -lit
        else:
            for color in domain:
                domain[color] = fresh()
            lits = list(domain.values())
            emit(lits)
            if size > 2:
                at_most_one(lits)

    parent = list(range(n))
    component_size = [1] * n
    degree = [0] * n
    neighbor = [-1] * n
    active_edges = []

    def find(vertex):
        while parent[vertex] != vertex:
            parent[vertex] = parent[parent[vertex]]
            vertex = parent[vertex]
        return vertex

    for edge in instance["edges"]:
        u, v = edge
        if domains[u].keys().isdisjoint(domains[v].keys()):
            continue
        active_edges.append(edge)
        if degree[u] == 0:
            neighbor[u] = v
        if degree[v] == 0:
            neighbor[v] = u
        degree[u] += 1
        degree[v] += 1
        left, right = find(u), find(v)
        if left != right:
            if component_size[left] < component_size[right]:
                left, right = right, left
            parent[right] = left
            component_size[left] += component_size[right]

    components = {}
    for vertex, count in enumerate(degree):
        if count:
            components.setdefault(find(vertex), []).append(vertex)
        else:
            encode_domain(domains[vertex])

    for vertices in components.values():
        vertices.sort(key=lambda vertex: (-degree[vertex], len(domains[vertex])))
        second = neighbor[vertices[0]]
        vertices.remove(second)
        vertices.insert(1, second)

        occurrences = {}
        for vertex in vertices:
            for color in domains[vertex]:
                occurrences.setdefault(color, []).append(vertex)

        groups = {}
        for color, support in occurrences.items():
            groups.setdefault(tuple(support), []).append(color)
        interchangeable = [
            (support, sorted(colors))
            for support, colors in groups.items()
            if len(colors) > 1
        ]

        # Equal supports permit an independent color permutation per group
        # and component. Label the used colors in order of first occurrence.
        for support, colors in interchangeable:
            for index, vertex in enumerate(support[:len(colors) - 1]):
                domain = domains[vertex]
                for color in colors[index + 1:]:
                    del domain[color]

        for vertex in vertices:
            encode_domain(domains[vertex])

        for support, colors in interchangeable:
            # Bound the extra clauses on large components. First-use
            # renaming satisfies precedence over any prefix.
            limit = min(len(support), max(32, 2 * len(colors)))
            for rank in range(1, min(limit, len(colors))):
                lower, higher = colors[rank - 1], colors[rank]
                first_domain = domains[support[rank - 1]]
                if len(first_domain) == 1:
                    continue
                seen = first_domain[lower]
                for index in range(rank, limit):
                    domain = domains[support[index]]
                    emit([-domain[higher], seen])
                    if index + 1 < limit:
                        # A true flag requires a real earlier occurrence.
                        extended = fresh()
                        emit([-extended, seen, domain[lower]])
                        seen = extended

    for u, v in active_edges:
        left, right = domains[u], domains[v]
        if len(left) > len(right):
            left, right = right, left
        lookup = right.get
        for color, lit in left.items():
            other = lookup(color)
            if other is not None:
                emit([-lit, -other])

    return nvars, clauses, {"domains": domains}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positive = {lit for lit in model_lits if lit > 0}
    coloring = [
        next(
            int(color)
            for color, lit in domain.items()
            if (abs(lit) in positive) == (lit > 0)
        )
        for domain in meta["domains"]
    ]
    return {"coloring": coloring}
