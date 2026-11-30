from collections import defaultdict
from itertools import combinations
from math import isqrt


def _at_most_one(literals, clauses, nvars):
    size = len(literals)
    if size <= 8:
        clauses.extend([-a, -b] for a, b in combinations(literals, 2))
        return nvars

    # Each choice selects a distinct pair of row and column variables.
    width = isqrt(size - 1) + 1
    height = (size + width - 1) // width
    rows = list(range(nvars + 1, nvars + height + 1))
    columns = list(range(nvars + height + 1, nvars + height + width + 1))
    for index, literal in enumerate(literals):
        row, column = divmod(index, width)
        clauses.append([-literal, rows[row]])
        clauses.append([-literal, columns[column]])

    nvars = _at_most_one(rows, clauses, nvars + height + width)
    return _at_most_one(columns, clauses, nvars)


def _restrict_interchangeable_colors(domains, edges):
    supports = defaultdict(list)
    for vertex, domain in enumerate(domains):
        for color in domain:
            supports[color].append(vertex)

    by_support = defaultdict(list)
    for color, vertices in supports.items():
        by_support[tuple(vertices)].append(color)
    del supports
    groups = [
        (vertices, colors)
        for vertices, colors in by_support.items()
        if len(colors) > 1
    ]
    del by_support

    vertex_key = None
    if any(len(vertices) > 1 for vertices, _ in groups):
        degree = [0] * len(domains)
        for u, v in edges:
            degree[u] += 1
            degree[v] += 1
        priority = [(len(domain), -degree[v]) for v, domain in enumerate(domains)]
        vertex_key = priority.__getitem__

    precedence = []
    for vertices, colors in groups:
        if len(vertices) > 1:
            vertices = sorted(vertices, key=vertex_key)
        colors.sort()

        # Equal supports permit arbitrary color permutations within the group.
        # In first-use order, color r cannot occur before support position r.
        for rank, color in enumerate(colors[1:], 1):
            for vertex in vertices[:rank]:
                del domains[vertex][color]

        if len(vertices) > 1:
            precedence.append((vertices, colors[:len(vertices)]))
    return precedence


def _add_precedence(groups, domains, clauses, nvars):
    for vertices, colors in groups:
        for rank, (earlier, later) in enumerate(zip(colors, colors[1:])):
            prefix = [domains[vertices[rank]][earlier]]
            for position in range(rank + 1, len(vertices)):
                # A true prefix auxiliary certifies an earlier occurrence.
                # Share it across multiple clauses to keep prefixes short.
                if len(prefix) == 3 and position + 1 < len(vertices):
                    nvars += 1
                    clauses.append([-nvars, *prefix])
                    prefix = [nvars]
                domain = domains[vertices[position]]
                clauses.append([-domain[later], *prefix])
                prefix.append(domain[earlier])
    return nvars


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    """Encode list coloring with one selected color per vertex."""
    domains = [dict.fromkeys(colors) for colors in instance["lists"]]
    if any(not domain for domain in domains):
        return 1, [[1], [-1]], {"domains": []}

    edges = instance["edges"]
    precedence = _restrict_interchangeable_colors(domains, edges)
    clauses = []
    nvars = 0

    for domain in domains:
        size = len(domain)
        if size == 2:
            first, second = domain
            nvars += 1
            domain[first] = nvars
            domain[second] = -nvars
            continue

        literals = list(range(nvars + 1, nvars + size + 1))
        nvars += size
        for color, literal in zip(domain, literals):
            domain[color] = literal
        clauses.append(literals)
        nvars = _at_most_one(literals, clauses, nvars)

    for u, v in edges:
        left, right = domains[u], domains[v]
        if len(left) > len(right):
            left, right = right, left
        for color, literal in left.items():
            other = right.get(color)
            if other is not None:
                clauses.append([-literal, -other])

    nvars = _add_precedence(precedence, domains, clauses, nvars)
    return nvars, clauses, {"domains": domains}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    """Read the selected color for each vertex from a satisfying model."""
    positive = {literal for literal in model_lits if literal > 0}
    return {
        "coloring": [
            next(
                int(color)
                for color, literal in domain.items()
                if (abs(literal) in positive) == (literal > 0)
            )
            for domain in meta["domains"]
        ]
    }
