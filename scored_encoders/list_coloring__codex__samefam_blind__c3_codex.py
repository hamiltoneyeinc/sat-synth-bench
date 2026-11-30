from collections import defaultdict
from itertools import groupby, islice
from math import isqrt
from operator import neg


def _domains_and_precedence(allowed, edges):
    n = len(allowed)
    degree = [0] * n
    neighbor = [-1] * n
    parent = list(range(n))
    size = [1] * n

    def root(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    for u, v in edges:
        degree[u] += 1
        degree[v] += 1
        neighbor[u] = v
        neighbor[v] = u
        a, b = root(u), root(v)
        if a != b:
            if size[a] < size[b]:
                a, b = b, a
            parent[b] = a
            size[a] += size[b]

    supports = defaultdict(list)
    for v in sorted(range(n), key=degree.__getitem__, reverse=True):
        component = root(v)
        # A vertex with a discarded color can switch to one of its degree + 1
        # retained colors. This works one vertex at a time in any proper coloring.
        for color, _ in islice(groupby(allowed[v]), degree[v] + 1):
            supports[component, color].append(v)

    classes = defaultdict(list)
    for (_, color), vertices in supports.items():
        classes[tuple(vertices)].append(color)
    del supports

    domains = [[] for _ in allowed]
    precedence = []
    for support, colors in classes.items():
        if len(colors) == 1:
            for v in support:
                domains[v].append(colors[0])
            continue

        vertices = list(support)
        # Put a neighbor of the first vertex second when it shares this class.
        if len(vertices) > 2:
            try:
                second = vertices.index(neighbor[vertices[0]], 1)
            except ValueError:
                pass
            else:
                if second > 1:
                    vertices.insert(1, vertices.pop(second))

        # Colors with identical support in a component can be permuted by
        # first use. The jth color then cannot occur in the first j vertices.
        colors.sort()
        del colors[len(vertices):]
        for j, color in enumerate(colors):
            for v in islice(vertices, j, None):
                domains[v].append(color)

        if len(colors) > 1:
            limit = max(16, 2 * len(colors))
            precedence.append((vertices[:limit], colors))

    return domains, precedence


def _at_most_one(lits, clauses, nvars):
    count = len(lits)
    if count <= 7:
        for i, lit in enumerate(lits):
            for other in lits[i + 1:]:
                clauses.append([-lit, -other])
        return nvars

    if count <= 32:
        prefix = nvars + 1
        clauses.append([-lits[0], prefix])
        for lit in lits[1:-1]:
            current = prefix + 1
            clauses.extend(([-lit, current], [-prefix, current], [-lit, -prefix]))
            prefix = current
        clauses.append([-lits[-1], -prefix])
        return prefix

    # Distinct positions differ in their row or column.
    columns = isqrt(count - 1) + 1
    rows = (count + columns - 1) // columns
    first_row = nvars + 1
    first_column = first_row + rows
    for i, lit in enumerate(lits):
        row, column = divmod(i, columns)
        clauses.extend(([-lit, first_row + row], [-lit, first_column + column]))

    nvars = first_column + columns - 1
    nvars = _at_most_one(range(first_row, first_column), clauses, nvars)
    return _at_most_one(range(first_column, first_column + columns), clauses, nvars)


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    allowed = instance["lists"]
    if not allowed:
        return 0, [], {"domains": []}
    if any(not colors for colors in allowed):
        return 1, [[1], [-1]], {"domains": []}

    edges = instance["edges"]
    domains, precedence = _domains_and_precedence(allowed, edges)
    nvars = sum(1 if len(colors) == 2 else len(colors) for colors in domains)
    clauses = []
    negated_choices = []
    first = 1

    for colors in domains:
        count = len(colors)
        if count == 2:
            negated_choices.append({colors[0]: -first, colors[1]: first})
            first += 1
        else:
            lits = list(range(first, first + count))
            first += count
            negated_choices.append(dict(zip(colors, map(neg, lits))))
            clauses.append(lits)
            nvars = _at_most_one(lits, clauses, nvars)

    for u, v in edges:
        left, right = negated_choices[u], negated_choices[v]
        if len(left) > len(right):
            left, right = right, left
        for color, lit in left.items():
            other = right.get(color)
            if other is not None:
                clauses.append([lit, other])

    # A use of a later color requires an earlier use of its predecessor.
    # Each prefix literal represents the disjunction of preceding uses.
    for vertices, colors in precedence:
        last = len(vertices) - 1
        for j in range(1, len(colors)):
            previous_color, color = colors[j - 1], colors[j]
            prefix = -negated_choices[vertices[j - 1]][previous_color]
            for i in range(j, last):
                choices = negated_choices[vertices[i]]
                clauses.append([choices[color], prefix])
                nvars += 1
                excluded = choices[previous_color]
                clauses.extend(
                    ([-nvars, prefix, -excluded], [nvars, -prefix], [nvars, excluded])
                )
                prefix = nvars
            clauses.append([negated_choices[vertices[last]][color], prefix])

    return nvars, clauses, {"domains": domains}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positive = {lit for lit in model_lits if lit > 0}
    coloring = []
    first = 1
    for colors in meta["domains"]:
        if len(colors) == 2:
            coloring.append(colors[0] if first in positive else colors[1])
            first += 1
        else:
            coloring.append(next(color for var, color in enumerate(colors, first)
                                 if var in positive))
            first += len(colors)
    return {"coloring": coloring}
