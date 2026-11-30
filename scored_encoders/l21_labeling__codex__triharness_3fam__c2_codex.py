from bisect import bisect_right
from itertools import combinations
from math import isqrt


_PAIRWISE_LIMIT = 8


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = instance["n"]
    span = instance["span"]
    if n == 0:
        return 0, [], {"starts": [], "labels": []}
    if span < 0:
        return 1, [[1], [-1]], {}

    adjacency = [set() for _ in range(n)]
    for u, v in instance["edges"]:
        if u != v:
            adjacency[u].add(v)
            adjacency[v].add(u)

    neighborhoods = [tuple(sorted(row)) for row in adjacency]
    groups = {}
    for v, neighbors in enumerate(neighborhoods):
        if neighbors:
            groups.setdefault(neighbors, []).append(v)

    limits = [-1] * n
    anchors = [False] * n
    components = []
    for root in range(n):
        if limits[root] >= 0 or not neighborhoods[root]:
            continue
        component = [root]
        limits[root] = 0
        for u in component:
            for v in neighborhoods[u]:
                if limits[v] < 0:
                    limits[v] = 0
                    component.append(v)

        anchor = min(component, key=lambda v: (-len(neighborhoods[v]), v))
        delta = len(neighborhoods[anchor])
        # Even labels suffice for distinct vertices. Greedy labeling
        # excludes at most 3*delta + delta*(delta-1) labels per vertex.
        cap = min(span, 2 * (len(component) - 1), delta * (delta + 2))
        if sum(len(neighborhoods[v]) for v in component) == 2 * (len(component) - 1):
            # A tree's children avoid up to three labels from their parent
            # and one from their grandparent, then take distinct labels.
            cap = min(cap, delta + 2)

        for v in component:
            limits[v] = cap
        anchors[anchor] = True
        components.append(component)

    clauses = []
    nvars = 0

    def fresh():
        nonlocal nvars
        nvars += 1
        return nvars

    def at_most_one(lits):
        """Return literals of which at least one is true whenever an input is true."""
        if len(lits) <= _PAIRWISE_LIMIT:
            clauses.extend([-x, -y] for x, y in combinations(lits, 2))
            return lits

        width = isqrt(len(lits) - 1) + 1
        rows = [fresh() for _ in range((len(lits) + width - 1) // width)]
        cols = [fresh() for _ in range(width)]
        for i, lit in enumerate(lits):
            row, col = divmod(i, width)
            clauses.append([-lit, rows[row]])
            clauses.append([-lit, cols[col]])
        at_most_one(rows)
        at_most_one(cols)
        return rows

    starts = [0] * n
    labels = [[] for _ in range(n)]
    domains = [{} for _ in range(n)]
    for neighbors, twins in groups.items():
        cap = limits[twins[0]]
        degree = len(neighbors)
        if degree > cap - 1:
            base = ()
        elif degree == cap - 1:
            base = (0, cap)
        else:
            base = range(cap + 1)

        # Nonisolated vertices with identical neighborhoods have distinct
        # labels and can permute them. Their rank bounds follow from sorting.
        width = len(base) - len(twins) + 1
        for rank, v in enumerate(twins):
            allowed = base[rank:rank + width] if width > 0 else ()
            if anchors[v]:
                allowed = [a for a in allowed if a <= cap // 2]
            impossible = not allowed
            labels[v] = list(allowed) if allowed else [0]
            starts[v] = nvars + 1
            domain = {a: fresh() for a in labels[v]}
            domains[v] = domain
            lits = list(domain.values())
            clauses.append(lits)
            at_most_one(lits)
            if impossible:
                clauses.append([-lits[0]])

    # Reflect each component to put its anchor in the lower half, then
    # subtract the minimum. Sorting twins can only lower the anchor because
    # it has the smallest index in its twin group.
    for component in components:
        clauses.append([domains[v][0] for v in component if 0 in domains[v]])

    for twins in groups.values():
        for u, v in zip(twins, twins[1:]):
            left = list(domains[u].values())
            right = list(domains[v].values())
            cuts = [bisect_right(labels[v], a) for a in labels[u]]
            pair_cost = sum(cut for cut in cuts if cut < len(right))
            prefix_cost = 2 * max(0, len(right) - 2) + sum(
                0 < cut < len(right) for cut in cuts
            )

            prefixes = []
            if prefix_cost < pair_cost:
                # Each prefix is forced true when a label in that prefix
                # is chosen. The strict ordering uses it only negatively.
                prefixes.append(right[0])
                for y in right[1:-1]:
                    prefix = fresh()
                    clauses.append([-prefixes[-1], prefix])
                    clauses.append([-y, prefix])
                    prefixes.append(prefix)

            for x, cut in zip(left, cuts):
                if cut == len(right):
                    clauses.append([-x])
                elif cut:
                    if prefixes:
                        clauses.append([-x, -prefixes[cut - 1]])
                    else:
                        clauses.extend([-x, -y] for y in right[:cut])

    # Every distance-two pair shares a neighborhood. Deduplicate the binary
    # clauses from small neighborhoods and let edge clauses cover triangles.
    small_pairs = set()
    for neighbors in groups:
        if len(neighbors) <= _PAIRWISE_LIMIT:
            small_pairs.update(
                (u, v) for u, v in combinations(neighbors, 2)
                if v not in adjacency[u]
            )

    for u, v in sorted(small_pairs):
        left, right = domains[u], domains[v]
        if len(left) > len(right):
            left, right = right, left
        for a, x in left.items():
            y = right.get(a)
            if y is not None:
                clauses.append([-x, -y])

    for u, neighbors in enumerate(neighborhoods):
        if len(neighbors) > _PAIRWISE_LIMIT:
            continue
        for v in neighbors:
            if v <= u or len(neighborhoods[v]) > _PAIRWISE_LIMIT:
                continue
            left, right = domains[u], domains[v]
            if len(left) > len(right):
                left, right = right, left
            for a, x in left.items():
                for b in (a - 1, a, a + 1):
                    y = right.get(b)
                    if y is not None:
                        clauses.append([-x, -y])

    for neighbors, centers in groups.items():
        degree = len(neighbors)
        large = degree > _PAIRWISE_LIMIT
        if not large and any(len(domains[v]) > degree + 3 for v in neighbors):
            continue

        columns = {}
        for v in neighbors:
            for a, x in domains[v].items():
                columns.setdefault(a, []).append(x)

        # The neighbors must take distinct labels. When a center label
        # leaves exactly enough choices, every remaining label must occur.
        spare = len(columns) - degree
        tight_centers = []
        if spare <= 3:
            for v in centers:
                loose = []
                tight = {}
                for a, x in domains[v].items():
                    excluded = (
                        (a - 1 in columns) + (a in columns) + (a + 1 in columns)
                    )
                    if excluded > spare:
                        clauses.append([-x])
                    elif excluded == spare:
                        tight[a] = x
                    else:
                        loose.append(x)
                if tight:
                    tight_centers.append((loose, tight))

        for b, lits in columns.items():
            close = (b - 1, b, b + 1)
            exceptions = []
            for loose, tight in tight_centers:
                forbidden = [tight[a] for a in close if a in tight]
                if len(forbidden) < len(tight):
                    exceptions.append(loose + forbidden)

            if not large:
                clauses.extend(lits + reason for reason in exceptions)
                continue

            # Share each large neighborhood's per-label AMO across its
            # centers. Its row indicators also cover incident edge conflicts.
            occupied = at_most_one(lits)
            blocked = [
                domains[v][a] for v in centers for a in close
                if a in domains[v]
            ]
            support = lits
            if len(occupied) > 1 and (
                len(occupied) * len(blocked) > len(occupied) + len(blocked)
                or (len(exceptions) - 1) * (len(lits) - 1) > len(occupied)
            ):
                used = fresh()
                clauses.extend([-x, used] for x in occupied)
                if exceptions:
                    clauses.append([-used] + lits)
                occupied = [used]
                support = [used]

            clauses.extend([-x, -y] for x in occupied for y in blocked)
            clauses.extend(support + reason for reason in exceptions)

    return nvars, clauses, {"starts": starts, "labels": labels}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positive = {lit for lit in model_lits if lit > 0}
    labeling = [
        next(a for i, a in enumerate(allowed) if start + i in positive)
        if allowed else 0
        for start, allowed in zip(meta["starts"], meta["labels"])
    ]
    return {"labeling": labeling}
