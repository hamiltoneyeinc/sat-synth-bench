from bisect import bisect_left
from itertools import combinations
from math import isqrt


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n, span = instance["n"], instance["span"]
    if n == 0:
        return 0, [], {"domains": []}
    if span < 0:
        return 1, [[1], [-1]], {"domains": []}

    adjacency = [set() for _ in range(n)]
    for u, v in instance["edges"]:
        if u != v:
            adjacency[u].add(v)
            adjacency[v].add(u)
    neighbors = [tuple(sorted(row)) for row in adjacency]
    del adjacency

    groups = {}
    for v, row in enumerate(neighbors):
        if row:
            groups.setdefault(row, []).append(v)

    ranks = [(0, 0)] * n
    for group in groups.values():
        for i, v in enumerate(group):
            ranks[v] = i, len(group) - i - 1

    nvars = 0
    clauses = []
    add = clauses.append

    def fresh():
        nonlocal nvars
        nvars += 1
        return nvars

    def amo(lits, summarize=False):
        size = len(lits)
        if size == 1:
            return lits[0]
        if size <= 6:
            for a, b in combinations(lits, 2):
                add([-a, -b])
            inputs = lits
        else:
            width = isqrt(size - 1) + 1
            rows = [fresh() for _ in range((size + width - 1) // width)]
            cols = [fresh() for _ in range(width)]
            for i, lit in enumerate(lits):
                row, col = divmod(i, width)
                add([-lit, rows[row]])
                add([-lit, cols[col]])
            amo(rows)
            amo(cols)
            inputs = rows
        if summarize:
            used = fresh()
            for lit in inputs:
                add([-lit, used])
            return used

    def at_most(lits, limit):
        if limit == 0:
            for lit in lits:
                add([-lit])
        elif limit == 1:
            amo(lits)
        elif limit < len(lits):
            previous = []
            for i, lit in enumerate(lits):
                if len(previous) == limit:
                    add([-lit, -previous[-1]])
                if i == len(lits) - 1:
                    break
                current = [fresh() for _ in range(min(limit, i + 1))]
                add([-lit, current[0]])
                for j, threshold in enumerate(previous):
                    add([-threshold, current[j]])
                    if j + 1 < limit:
                        add([-lit, -threshold, current[j + 1]])
                previous = current

    domains = [{} for _ in range(n)]
    seen = bytearray(n)
    for start in range(n):
        if seen[start]:
            continue
        component = [start]
        seen[start] = 1
        for v in component:
            for u in neighbors[v]:
                if not seen[u]:
                    seen[u] = 1
                    component.append(u)

        root = max(component, key=lambda v: (len(neighbors[v]), -v))
        degree = len(neighbors[root])
        # Occupied label gaps can be capped at two. A greedy existence
        # bound also follows from at most 3*degree + degree*(degree-1) bans.
        top = min(span, 2 * (len(component) - 1), degree * (degree + 2))
        root_has_twins = ranks[root] != (0, 0)

        for v in component:
            d = len(neighbors[v])
            colors = [
                c for c in range(top + 1)
                if top - (c > 0) - (c < top) >= d
            ]
            before, after = ranks[v]
            colors = colors[before:len(colors) - after]
            if v == root and degree:
                # Reflect the component, then sort each class of twins.
                ceiling = (top - root_has_twins) // 2
                colors = [c for c in colors if c <= ceiling]
            domain = {c: fresh() for c in colors}
            if not domain:
                # Encode a vertex with no feasible label using opposite units.
                lit = fresh()
                domain[0] = lit
                add([-lit])
            domains[v] = domain
            add(list(domain.values()))

        if degree and not root_has_twins and top % 2 == 0:
            mid = top // 2
            middle = domains[root].get(mid)
            if middle is not None:
                first = neighbors[root][0]
                add([-middle] + [lit for c, lit in domains[first].items() if c < mid])

    prefixes = [[] for _ in range(n)]
    for v, domain in enumerate(domains):
        lits = list(domain.values())
        if ranks[v] == (0, 0):
            amo(lits)
        else:
            # With the vertex's at-least-one clause, prefix[i] means
            # its selected label is at most the label at index i.
            prefix = [fresh() for _ in lits[1:]]
            for i, p in enumerate(prefix):
                add([-lits[i], p])
                add([-p, -lits[i + 1]])
                if i + 1 < len(prefix):
                    add([-p, prefix[i + 1]])
            prefixes[v] = prefix

    packed = bytearray(n)
    for row, centers in groups.items():
        # Vertices with identical nonempty neighborhoods are interchangeable
        # and must have distinct labels. Order their labels by vertex index.
        for left, right in zip(centers, centers[1:]):
            left_colors = list(domains[left])
            right_prefix = prefixes[right]
            for i, (c, lit) in enumerate(domains[right].items()):
                count = bisect_left(left_colors, c)
                if count == len(left_colors):
                    continue
                if i == len(right_prefix) and count:
                    add([prefixes[left][count - 1]])
                else:
                    trigger = right_prefix[i] if i < len(right_prefix) else lit
                    clause = [-trigger]
                    if count:
                        clause.append(prefixes[left][count - 1])
                    add(clause)

        if len(row) == 1:
            continue
        summarize = len(row) >= 6 or len(centers) >= 3
        by_color = {}
        for u in row:
            for c, lit in domains[u].items():
                by_color.setdefault(c, []).append(lit)

        # Every open neighborhood is an all-different constraint, including
        # when two of its vertices are adjacent.
        occupied = {}
        for c, lits in by_color.items():
            used = amo(lits, summarize)
            if summarize:
                occupied[c] = used

        slack = len(by_color) - len(row)
        if summarize and 0 <= slack <= 4:
            # Exactly len(row) different colors must appear in the neighborhood.
            for c, lits in by_color.items():
                if len(lits) > 1:
                    add([-occupied[c]] + lits)
            at_most([-lit for lit in occupied.values()], slack)

        for v in centers:
            domain = domains[v]
            if summarize:
                packed[v] = 1
                for c, lit in domain.items():
                    for b in (c - 1, c, c + 1):
                        if b in occupied:
                            add([-lit, -occupied[b]])
            if slack > 3:
                continue

            tight = {}
            relaxed = []
            for c, lit in domain.items():
                available_slack = slack - sum(b in by_color for b in (c - 1, c, c + 1))
                if available_slack < 0:
                    add([-lit])
                elif available_slack == 0:
                    tight[c] = lit
                else:
                    relaxed.append(lit)
            if not tight:
                continue

            # A tight center label requires every compatible neighborhood color.
            if len(relaxed) > 3:
                active = fresh()
                for lit in tight.values():
                    add([-lit, active])
                relaxed = [-active]
            for c, lits in by_color.items():
                blocked = [tight[b] for b in (c - 1, c, c + 1) if b in tight]
                if len(blocked) == len(tight):
                    continue
                if summarize and 0 <= slack <= 4:
                    demand = [occupied[c]]
                else:
                    demand = lits
                add(relaxed + blocked + demand)

    for u, row in enumerate(neighbors):
        for v in row:
            if v <= u or packed[u] or packed[v]:
                continue
            for c, x in domains[u].items():
                for b in (c - 1, c, c + 1):
                    y = domains[v].get(b)
                    if y is not None:
                        add([-x, -y])

            # Short support clauses propagate when several incompatible
            # target labels remain and all compatible labels have been removed.
            for source, target in ((domains[u], domains[v]), (domains[v], domains[u])):
                if 2 <= len(target) <= 5:
                    for c, x in source.items():
                        support = [y for b, y in target.items() if abs(c - b) >= 2]
                        if len(support) <= 2 and len(target) - len(support) >= 2:
                            add([-x] + support)

    return nvars, clauses, {"domains": [list(domain.items()) for domain in domains]}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    selected = {lit for lit in model_lits if lit > 0}
    return {
        "labeling": [
            next(color for color, lit in domain if lit in selected)
            for domain in meta["domains"]
        ]
    }
