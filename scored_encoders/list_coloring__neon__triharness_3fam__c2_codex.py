from __future__ import annotations

from math import isqrt


def _exchangeable_colors(domains, edges):
    """Group monochromatic connected components with identical vertex sets."""
    parent = []
    for domain in domains:
        for color in domain:
            choice = len(parent)
            domain[color] = choice
            parent.append(choice)
    size = [1] * len(parent)
    degree = [0] * len(domains)

    def find(choice):
        while parent[choice] != choice:
            parent[choice] = parent[parent[choice]]
            choice = parent[choice]
        return choice

    for u, v in edges:
        degree[u] += 1
        degree[v] += 1
        left, right = domains[u], domains[v]
        if len(left) > len(right):
            left, right = right, left
        for color, choice in left.items():
            other = right.get(color)
            if other is None:
                continue
            a, b = find(choice), find(other)
            if a == b:
                continue
            if size[a] < size[b]:
                a, b = b, a
            parent[b] = a
            size[a] += size[b]

    order = sorted(
        range(len(domains)), key=lambda v: (len(domains[v]), -degree[v], v)
    )
    components = {}
    for v in order:
        for color, choice in domains[v].items():
            root = find(choice)
            component = components.get(root)
            if component is None:
                components[root] = (color, [v])
            else:
                component[1].append(v)

    by_support = {}
    for color, vertices in components.values():
        by_support.setdefault(tuple(vertices), []).append(color)
    return [
        (support, sorted(colors))
        for support, colors in by_support.items()
        if len(colors) > 1
    ]


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = instance["n"]
    if n == 0:
        return 0, [], {"choices": []}
    if instance["palette"] <= 0:
        return 1, [[1], [-1]], {"choices": []}

    edges = instance["edges"]
    domains = [dict.fromkeys(colors) for colors in instance["lists"]]
    groups = _exchangeable_colors(domains, edges)

    # An edge sharing a group color stays inside its monochromatic component.
    # Swapping two group colors therefore preserves feasibility. The
    # lexicographically least coloring uses group colors in first-use order,
    # so color j can only occur at support positions j or later.
    for support, colors in groups:
        for j, color in enumerate(colors):
            for i in range(min(j, len(support))):
                del domains[support[i]][color]

    clauses = [[1], [-1]] if any(not domain for domain in domains) else []
    nvars = int(bool(clauses))
    add = clauses.append

    def fresh():
        nonlocal nvars
        nvars += 1
        return nvars

    def at_most_one(lits):
        count = len(lits)
        if count <= 6:
            for i, lit in enumerate(lits):
                for j in range(i):
                    add([-lit, -lits[j]])
        elif count < 36:
            previous = fresh()
            add([-lits[0], previous])
            for lit in lits[1:-1]:
                current = fresh()
                add([-lit, current])
                add([-previous, current])
                add([-lit, -previous])
                previous = current
            add([-lits[-1], -previous])
        else:
            width = isqrt(count - 1) + 1
            rows = [fresh() for _ in range((count + width - 1) // width)]
            columns = [fresh() for _ in range(width)]
            for i, lit in enumerate(lits):
                row, column = divmod(i, width)
                add([-lit, rows[row]])
                add([-lit, columns[column]])
            at_most_one(rows)
            at_most_one(columns)

    for domain in domains:
        if len(domain) == 2:
            first, second = domain
            var = fresh()
            domain[first] = var
            domain[second] = -var
        else:
            for color in domain:
                domain[color] = fresh()

    for domain in domains:
        if domain and len(domain) != 2:
            lits = list(domain.values())
            add(lits)
            at_most_one(lits)

    # Keep short clauses that require a neighbor to block the cheapest color.
    # Recoloring one vertex to an unblocked cheaper color would improve the
    # same lexicographic minimum used for first-use ordering.
    preferred = [next(iter(d)) if len(d) > 1 else None for d in domains]
    blockers = [[] for _ in domains]
    blocker_limit = 4

    for u, v in edges:
        if len(domains[u]) > len(domains[v]):
            u, v = v, u
        left, right = domains[u], domains[v]
        for color, lit in left.items():
            other = right.get(color)
            if other is not None:
                add([-lit, -other])

        if preferred[u] is not None and len(blockers[u]) <= blocker_limit:
            other = right.get(preferred[u])
            if other is not None:
                blockers[u].append(other)
        if preferred[v] is not None and len(blockers[v]) <= blocker_limit:
            other = left.get(preferred[v])
            if other is not None:
                blockers[v].append(other)

    for v, color in enumerate(preferred):
        if color is not None and len(blockers[v]) <= blocker_limit:
            add([domains[v][color], *blockers[v]])

    for support, colors in groups:
        last = len(support) - 1
        for j in range(1, min(len(support), len(colors))):
            prior_color, color = colors[j - 1], colors[j]
            seen = domains[support[j - 1]][prior_color]
            for i in range(j, last):
                domain = domains[support[i]]
                add([-domain[color], seen])
                occurrence = domain[prior_color]
                current = fresh()
                add([-current, seen, occurrence])
                add([current, -seen])
                add([current, -occurrence])
                seen = current
            add([-domains[support[last]][color], seen])

    return nvars, clauses, {"choices": [list(d.items()) for d in domains]}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positive = {lit for lit in model_lits if lit > 0}
    return {
        "coloring": [
            next(
                color
                for color, lit in choices
                if (abs(lit) in positive) == (lit > 0)
            )
            for choices in meta["choices"]
        ]
    }
