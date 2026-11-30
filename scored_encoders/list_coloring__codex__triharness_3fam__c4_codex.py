"""Encode list coloring with reversible vertex reductions and local color symmetry.

Equal-list vertices with equal open neighborhoods can share a color. A peeled
vertex can be restored in reverse order because it had a private color or
more choices than remaining neighbors when removed.

A color can be relabeled within one connected component of its support
alongside colors with that same component. Ordering each group's colors by
first use justifies the domain restrictions and the precedence clauses.
"""

from itertools import combinations
from math import isqrt


def _peel(vertices, domains, graph):
    degree = {v: len(graph[v]) for v in vertices}
    counts = {}
    pending = []
    for v in vertices:
        if degree[v] >= len(domains[v]):
            count = dict.fromkeys(domains[v], 0)
            for u in graph[v]:
                for color in domains[v] & domains[u]:
                    count[color] += 1
            if all(count.values()):
                counts[v] = count
                continue
        pending.append(v)

    peeled = []
    while pending:
        v = pending.pop()
        peeled.append(v)
        for u in sorted(graph[v]):
            count = counts.get(u)
            if count is None:
                continue
            degree[u] -= 1
            if degree[u] >= len(count):
                for color in domains[v] & domains[u]:
                    count[color] -= 1
                    if count[color] == 0:
                        break
                else:
                    continue
            del counts[u]
            pending.append(u)
    return peeled


def _regions(order, domains, graph):
    support = {}
    for v in order:
        for color in domains[v]:
            support.setdefault(color, []).append(v)
    families = {}
    for color in sorted(support):
        families.setdefault(tuple(support[color]), []).append(color)

    position = {v: i for i, v in enumerate(order)}
    regions = {}
    for vertices, colors in families.items():
        unseen = set(vertices)
        for root in vertices:
            if root not in unseen:
                continue
            unseen.remove(root)
            component = [root]
            for v in component:
                if not unseen:
                    break
                reached = graph[v] & unseen
                unseen.difference_update(reached)
                component.extend(reached)
            key = (vertices if len(component) == len(vertices)
                   else tuple(sorted(component, key=position.__getitem__)))
            regions.setdefault(key, []).extend(colors)
    return regions


def _region_order(vertices, colors, domains, graph):
    # These vertices must use this group, so a clique prefix uses distinct ranks.
    pure = [v for v in vertices if len(domains[v]) == len(colors)]
    candidates = set(pure)
    pinned = []
    for v in pure:
        if v in candidates:
            pinned.append(v)
            candidates.intersection_update(graph[v])
            if not candidates or len(pinned) == len(colors):
                break
    prefix = set(pinned)
    rest = [v for v in vertices if v not in prefix]
    if pinned:
        rest.sort(key=lambda v: -len(graph[v] & prefix))
    elif len(rest) > 2 and rest[1] not in graph[rest[0]]:
        adjacent = graph[rest[0]]
        second = next(i for i in range(2, len(rest)) if rest[i] in adjacent)
        rest.insert(1, rest.pop(second))
    return pinned + rest, len(pinned)


def _amo(literals, clauses, nvars):
    size = len(literals)
    if size <= 6:
        clauses.extend([-a, -b] for a, b in combinations(literals, 2))
        return nvars
    if size <= 8:
        selector = nvars + 1
        middle = size // 2
        nvars = _amo([*literals[:middle], selector], clauses, selector)
        return _amo([*literals[middle:], -selector], clauses, nvars)
    if size < 16:
        selectors = []
        for start in range(0, size, 3):
            block = literals[start:start + 3]
            if len(block) == 1:
                selectors.append(block[0])
            else:
                nvars += 1
                selectors.append(nvars)
                nvars = _amo([*block, -nvars], clauses, nvars)
        return _amo(selectors, clauses, nvars)

    width = isqrt(size - 1) + 1
    height = (size + width - 1) // width
    row_start = nvars + 1
    column_start = row_start + height
    for i, literal in enumerate(literals):
        row, column = divmod(i, width)
        clauses.append([-literal, row_start + row])
        clauses.append([-literal, column_start + column])
    nvars = column_start + width - 1
    nvars = _amo(range(row_start, column_start), clauses, nvars)
    return _amo(range(column_start, column_start + width), clauses, nvars)


def _precedence(vertices, colors, pinned, rows, clauses, nvars):
    # Lower ranks in the pinned prefix already have their first use.
    unpinned = len(colors) - pinned
    limit = min(len(vertices), pinned + max(16, 8192 // unpinned))
    for rank in range(pinned, min(len(colors) - 1, limit - 1)):
        lower, higher = colors[rank:rank + 2]
        prefix = [rows[vertices[rank]][lower]]
        for i in range(rank + 1, limit):
            row = rows[vertices[i]]
            clauses.append([-row[higher], *prefix])
            prefix.append(row[lower])
            if len(prefix) == 4 and i + 2 < limit:
                # A true summary must have a witness in the earlier prefix.
                nvars += 1
                clauses.append([-nvars, *prefix])
                prefix = [nvars]
    return nvars


def _edge_constraints(order, graph, rows, clauses, nvars):
    position = {v: i for i, v in enumerate(order)}
    uncovered = {v: {u for u in graph[v] if position[v] < position[u]}
                 for v in order}
    work = 120_000
    for u in order:
        for v in sorted(uncovered[u], key=position.__getitem__):
            if v not in uncovered[u]:
                continue
            clique = [u, v]
            if work > 0:
                work -= 1
                candidates = uncovered[u] & uncovered[v]
                used = rows[u].keys() | rows[v].keys() if candidates else set()
                while candidates and work > 0 and len(clique) < 64:
                    work -= len(candidates)
                    if len(candidates) > 32:
                        w = min(candidates, key=position.__getitem__)
                    else:
                        w = min(candidates, key=lambda x: (
                            len(rows[x].keys() - used), position[x]))
                    clique.append(w)
                    used.update(rows[w])
                    candidates.intersection_update(uncovered[w])

            if len(clique) == 2:
                left, right = rows[u], rows[v]
                if len(left) > len(right):
                    left, right = right, left
                clauses.extend([-lit, -right[c]] for c, lit in left.items()
                               if c in right)
                continue

            by_color = {}
            for size, w in enumerate(clique, 1):
                for color, lit in rows[w].items():
                    by_color.setdefault(color, []).append(lit)
                if size >= 3 and len(by_color) == size:
                    # A tight clique uses every color in its domain union.
                    clauses.extend(lits.copy() for lits in by_color.values())
                uncovered[w].difference_update(clique)
            for literals in by_color.values():
                nvars = _amo(literals, clauses, nvars)
    return nvars


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = instance["n"]
    empty = {"rows": [], "peeled": [], "twins": []}
    if n == 0:
        return 0, [], empty
    domains = [set(allowed) for allowed in instance["lists"]]
    if any(not domain for domain in domains):
        return 1, [[1], [-1]], empty

    graph = [set() for _ in range(n)]
    for u, v in instance["edges"]:
        if not domains[u].isdisjoint(domains[v]):
            graph[u].add(v)
            graph[v].add(u)

    representatives = {}
    twins = []
    for v in range(n):
        key = (frozenset(domains[v]), frozenset(graph[v]))
        rep = representatives.setdefault(key, v)
        if rep != v:
            twins.append((v, rep))
    vertices = set(representatives.values())
    del representatives
    core = {v: graph[v] & vertices for v in vertices} if twins else graph
    peeled = _peel(sorted(vertices), domains, core)
    if len(peeled) == len(vertices):
        # Keep an explicit graph encoding when the entire quotient peels.
        vertices, core = range(n), graph
        peeled, twins = [], []
    elif peeled:
        vertices.difference_update(peeled)
        core = {v: core[v] & vertices for v in vertices}
    del graph

    order = sorted(vertices, key=lambda v: (len(domains[v]), -len(core[v]), v))
    rows = {v: {} for v in order}
    precedence = []
    for members, colors in _regions(order, domains, core).items():
        colors.sort()
        if len(members) == 1 or len(colors) == 1:
            for v in members:
                rows[v].update(dict.fromkeys(colors, 0))
            continue
        members, pinned = _region_order(members, colors, domains, core)
        colors = colors[:len(members)]
        for i, v in enumerate(members):
            choices = colors[i:i + 1] if i < pinned else colors[:i + 1]
            rows[v].update(dict.fromkeys(choices, 0))
        if pinned + 1 < len(colors):
            precedence.append((members, colors, pinned))

    clauses = []
    nvars = 0
    for row in rows.values():
        if len(row) == 2:
            first, second = row
            nvars += 1
            row[first], row[second] = -nvars, nvars
        else:
            literals = list(range(nvars + 1, nvars + len(row) + 1))
            nvars += len(literals)
            for color, literal in zip(row, literals):
                row[color] = literal
            clauses.append(literals)
            nvars = _amo(literals, clauses, nvars)

    nvars = _edge_constraints(order, core, rows, clauses, nvars)
    for members, colors, pinned in precedence:
        nvars = _precedence(members, colors, pinned, rows, clauses, nvars)

    return nvars, clauses, {
        "rows": [(v, list(row.items())) for v, row in rows.items()],
        "peeled": peeled,
        "twins": twins,
    }


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    assignment = set(model_lits)
    coloring = [None] * instance["n"]
    for v, choices in meta["rows"]:
        coloring[v] = next(color for color, lit in choices if lit in assignment)

    peeled = meta["peeled"]
    if peeled:
        neighbors = {v: [] for v in peeled}
        for u, v in instance["edges"]:
            if u in neighbors:
                neighbors[u].append(v)
            if v in neighbors:
                neighbors[v].append(u)
        for v in reversed(peeled):
            used = {coloring[u] for u in neighbors[v]}
            coloring[v] = next(c for c in instance["lists"][v] if c not in used)

    for v, rep in meta["twins"]:
        coloring[v] = coloring[rep]
    return {"coloring": coloring}
