from itertools import combinations
from math import isqrt


def _shared_entries(left, right):
    if len(left) > len(right):
        left, right = right, left
    for key, entry in left.items():
        other = right.get(key)
        if other is not None:
            yield entry, other


def _color_regions(lists, edges, order):
    support_by_color = {}
    for vertex in order:
        for color in dict.fromkeys(lists[vertex]):
            support_by_color.setdefault(color, []).append(vertex)

    colors_by_support = {}
    for color, support in support_by_color.items():
        colors_by_support.setdefault(tuple(support), []).append(color)
    del support_by_color

    # Colors with identical supports share the same component computation.
    occurrences = [{} for _ in lists]
    offsets = []
    count = 0
    for family, support in enumerate(colors_by_support):
        offsets.append(count)
        for vertex in support:
            occurrences[vertex][family] = count
            count += 1

    parents = [-1] * count

    def find(node):
        while parents[node] >= 0:
            parent = parents[node]
            if parents[parent] >= 0:
                parents[node] = parents[parent]
            node = parents[node]
        return node

    for u, v in edges:
        for a, b in _shared_entries(occurrences[u], occurrences[v]):
            a = find(a)
            b = find(b)
            if a != b:
                if parents[a] > parents[b]:
                    a, b = b, a
                parents[a] += parents[b]
                parents[b] = a

    # A color can be relabeled inside its induced component. An edge
    # leaving that component has no endpoint outside it that allows the color.
    regions = {}
    for offset, (support, colors) in zip(offsets, colors_by_support.items()):
        components = {}
        for node, vertex in enumerate(support, offset):
            components.setdefault(find(node), []).append(vertex)
        for component in components.values():
            regions.setdefault(tuple(component), []).extend(colors)
    return regions


def _pairwise(literals, clauses):
    clauses.extend([-a, -b] for a, b in combinations(literals, 2))


def _at_most_one(literals, clauses, nvars):
    size = len(literals)
    if size <= 6:
        _pairwise(literals, clauses)
        return nvars

    if size <= 8:
        selector = nvars + 1
        middle = size // 2
        left, right = literals[:middle], literals[middle:]
        _pairwise(left, clauses)
        _pairwise(right, clauses)
        clauses.extend([-literal, selector] for literal in left)
        clauses.extend([-literal, -selector] for literal in right)
        return selector

    # Each choice implies one row selector and one column selector.
    width = isqrt(size - 1) + 1
    height = (size + width - 1) // width
    row_start = nvars + 1
    column_start = row_start + height
    for index, literal in enumerate(literals):
        row, column = divmod(index, width)
        clauses.append([-literal, row_start + row])
        clauses.append([-literal, column_start + column])

    nvars = column_start + width - 1
    nvars = _at_most_one(range(row_start, column_start), clauses, nvars)
    return _at_most_one(
        range(column_start, column_start + width), clauses, nvars
    )


def _value_precedence(group, vertices, color_count, rows, fixed, clauses, nvars):
    # Each use of color j+1 requires an earlier use of color j.
    # Short prefixes are inlined. Longer prefixes share OR variables.
    for color in range(color_count - 1):
        vertex = vertices[color]
        first = rows[vertex][group][0] + color
        if fixed[vertex] == first:
            continue

        prefix = [first]
        for position in range(color + 1, len(vertices)):
            vertex = vertices[position]
            current = rows[vertex][group][0] + color
            clauses.append([-(current + 1), *prefix])
            if fixed[vertex] == current or position + 1 == len(vertices):
                break

            prefix.append(current)
            if len(prefix) == 4 and position + 2 < len(vertices):
                nvars += 1
                clauses.append([-nvars, *prefix])
                clauses.extend([-literal, nvars] for literal in prefix)
                prefix = [nvars]
    return nvars


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = instance["n"]
    lists = instance["lists"]
    if n == 0:
        return 0, [], {"rows": [], "colors": [], "primary": 0}
    if any(not allowed for allowed in lists):
        # A vertex with zero allowed colors has no possible choice.
        return 1, [[1], [-1]], {}

    edges = instance["edges"]
    neighbors = [set() for _ in range(n)]
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    order = sorted(range(n), key=lambda v: (len(lists[v]), -len(neighbors[v])))

    rows = [{} for _ in range(n)]
    colors_by_group = []
    vertices_by_group = []
    private = [0] * n
    nvars = 0

    for vertices, colors in _color_regions(lists, edges, order).items():
        colors = sorted(colors)[:len(vertices)]
        if len(colors) > 1 and len(vertices) > 2:
            # Start with adjacent vertices so their first choices interact.
            adjacent = neighbors[vertices[0]]
            if vertices[1] not in adjacent:
                second = next(
                    i for i in range(2, len(vertices)) if vertices[i] in adjacent
                )
                vertices = (
                    vertices[:1] + vertices[second:second + 1]
                    + vertices[1:second] + vertices[second + 1:]
                )

        group = len(colors_by_group)
        colors_by_group.append(colors)
        vertices_by_group.append(vertices)
        if len(vertices) == 1:
            private[vertices[0]] = nvars + 1

        # In first-use order, position i can use at most the first i+1 colors.
        for position, vertex in enumerate(vertices):
            width = min(position + 1, len(colors))
            rows[vertex][group] = (nvars + 1, width)
            nvars += width

    del neighbors
    primary = nvars
    clauses = []
    fixed = [0] * n

    for vertex, entries in enumerate(rows):
        literals = []
        for first, width in entries.values():
            literals.extend(range(first, first + width))
        clauses.append(literals)

        if len(literals) == 1:
            fixed[vertex] = literals[0]
        elif private[vertex]:
            # This choice cannot conflict with any neighbor.
            fixed[vertex] = private[vertex]
            clauses.append([fixed[vertex]])
        nvars = _at_most_one(literals, clauses, nvars)

    for u, v in edges:
        # Any color shared by the endpoints belongs to the same region there.
        for (a, a_width), (b, b_width) in _shared_entries(rows[u], rows[v]):
            clauses.extend(
                [-(a + offset), -(b + offset)]
                for offset in range(min(a_width, b_width))
            )

    for group, vertices in enumerate(vertices_by_group):
        color_count = len(colors_by_group[group])
        if color_count > 1:
            nvars = _value_precedence(
                group, vertices, color_count, rows, fixed, clauses, nvars
            )

    return nvars, clauses, {
        "rows": rows,
        "colors": colors_by_group,
        "primary": primary,
    }


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    primary = meta["primary"]
    selected = {literal for literal in model_lits if 0 < literal <= primary}
    colors = meta["colors"]
    coloring = [
        next(
            colors[int(group)][offset]
            for group, (first, width) in entries.items()
            for offset in range(width)
            if first + offset in selected
        )
        for entries in meta["rows"]
    ]
    return {"coloring": coloring}
