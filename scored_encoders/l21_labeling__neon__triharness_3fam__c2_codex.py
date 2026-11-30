"""Direct SAT encoding of graph L(2,1)-labeling."""

from bisect import bisect_left, bisect_right
from itertools import combinations
from math import isqrt


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n, span = instance["n"], instance["span"]
    if n == 0:
        return 0, [], {"rows": []}
    if span < 0:
        return 1, [[1], [-1]], {"rows": []}

    clauses = []
    nvars = 0

    def allocate(count=1):
        nonlocal nvars
        first = nvars + 1
        nvars += count
        return first

    def require(lits):
        if lits:
            clauses.append(lits)
        else:
            x = allocate()
            clauses.extend(([x], [-x]))

    def ladder(lits):
        # With exactly one input true, the ladder variables are prefix ORs.
        first = allocate(len(lits) - 1)
        clauses.append([-lits[0], first])
        for i in range(1, len(lits) - 1):
            previous, current = first + i - 1, first + i
            x = lits[i]
            clauses.extend(([-x, current], [-previous, current], [-x, -previous]))
        clauses.append([-lits[-1], -(first + len(lits) - 2)])
        return first

    def amo(lits):
        size = len(lits)
        if size <= 7:
            clauses.extend([-x, -y] for x, y in combinations(lits, 2))
        elif size < 24:
            ladder(lits)
        else:
            width = isqrt(size - 1) + 1
            height = (size + width - 1) // width
            first_row, first_col = allocate(height), allocate(width)
            for i, x in enumerate(lits):
                row, col = divmod(i, width)
                clauses.extend(([-x, first_row + row], [-x, first_col + col]))
            amo(range(first_row, first_row + height))
            amo(range(first_col, first_col + width))

    neighbors = [set() for _ in range(n)]
    for u, v in instance["edges"]:
        if u != v:
            neighbors[u].add(v)
            neighbors[v].add(u)
    adjacency = [tuple(sorted(hood)) for hood in neighbors]
    del neighbors
    degree = [len(hood) for hood in adjacency]

    # Vertices with the same nonempty open neighborhood are interchangeable.
    groups = {}
    for v, hood in enumerate(adjacency):
        if hood:
            groups.setdefault(hood, []).append(v)
    twins = [(v, 0, 1) for v in range(n)]
    for group in groups.values():
        for rank, v in enumerate(group):
            twins[v] = (group[0], rank, len(group))

    domains = [()] * n
    rows = [None] * n
    starts = [0] * n
    spans = [0] * n
    seen = bytearray(n)
    for root in range(n):
        if seen[root]:
            continue
        component = [root]
        seen[root] = 1
        for u in component:
            for v in adjacency[u]:
                if not seen[v]:
                    seen[v] = 1
                    component.append(v)

        pivot = max(component, key=lambda v: (degree[v], twins[v][2], -v))
        delta = degree[pivot]
        # Even labels give the first bound. A greedy existence bound counts
        # three exclusions per neighbor and one per distance-two vertex.
        s = min(span, 2 * (len(component) - 1), delta * (delta + 2))
        middle = s // 2
        for v in component:
            spans[v] = s
            _, rank, size = twins[v]
            # Neighbors need distinct labels outside the center's forbidden band.
            if degree[v] and degree[v] > s - 1:
                allowed = ()
            elif degree[v] and degree[v] == s - 1:
                allowed = (0, s)
            else:
                allowed = range(s + 1)
            if len(allowed) >= size:
                allowed = allowed[rank : len(allowed) - size + rank + 1]
            else:
                allowed = ()

            # After shifting the minimum to zero, reflection about the attained
            # span t exchanges a twin group's minimum a with t minus its maximum.
            if v == pivot:
                bound = (s - size + 1) // 2
                allowed = allowed[:bisect_right(allowed, bound)]
            domain = tuple(allowed)
            first = allocate(len(domain) or 1)
            if not domain:
                # Keep an explicit, forbidden choice for an empty local domain.
                domain = (0,)
                clauses.append([-first])
            domains[v], starts[v] = domain, first
            row = dict(zip(domain, range(first, first + len(domain))))
            rows[v] = row
            clauses.append(list(row.values()))

        if len(component) > 1:
            require([rows[v][0] for v in component if 0 in rows[v]])
            if s % 2 == 0 and twins[pivot][2] == 1 and middle in rows[pivot]:
                # If the attained span is smaller, reflection lowers the pivot.
                # Otherwise it can put the first neighbor's twin-group minimum
                # below the midpoint while keeping the pivot fixed.
                x = rows[pivot][middle]
                neighbor = adjacency[pivot][0]
                clauses.extend([-x, y] for a, y in rows[neighbor].items() if a > middle)

    prefixes = [0] * n
    for v, row in enumerate(rows):
        lits = list(row.values())
        if twins[v][2] > 1 and len(lits) > 1:
            prefixes[v] = ladder(lits)
        else:
            amo(lits)

    # The sorted twin labels satisfy label(u) < label(v) for consecutive twins.
    for group in groups.values():
        for u, v in zip(group, group[1:]):
            left, right = domains[u], domains[v]
            for j, a in enumerate(right):
                i = bisect_left(left, a)
                if i == len(left):
                    break
                if j == len(right) - 1:
                    lit = prefixes[u] + i - 1 if i else -rows[v][a]
                    clauses.append([lit])
                else:
                    clause = [-(prefixes[v] + j)]
                    if i:
                        clause.append(prefixes[u] + i - 1)
                    clauses.append(clause)

    def edge_support(source, target):
        if not 2 <= len(target) <= 6:
            return
        nearby = {b + offset for b in target for offset in (-1, 0, 1)}
        for a in sorted(nearby):
            x = source.get(a)
            if x is not None:
                support = [y for b, y in target.items() if abs(a - b) >= 2]
                if len(support) <= len(target) - 2:
                    clauses.append([-x, *support])

    for u, hood in enumerate(adjacency):
        for v in hood:
            if u >= v:
                continue
            left, right = rows[u], rows[v]
            if len(left) > len(right):
                left, right = right, left
            for a, x in left.items():
                for b in (a - 1, a, a + 1):
                    y = right.get(b)
                    if y is not None:
                        clauses.append([-x, -y])
            edge_support(left, right)
            edge_support(right, left)

    # Each open neighborhood is all-different. Share the encoding across
    # identical neighborhoods and deduplicate pairs from small neighborhoods.
    pairs = set()
    for hood, centers in groups.items():
        d = len(hood)
        s = spans[centers[0]]
        coverage = d >= 2 and s - 3 <= d <= s - 1
        if d <= 7:
            pairs.update((u, v) for u, v in combinations(hood, 2)
                         if twins[u][0] != twins[v][0])
            column_amo = False
        else:
            first_group = twins[hood[0]][0]
            column_amo = any(twins[v][0] != first_group for v in hood)
        if not column_amo and not coverage:
            continue

        columns = [[] for _ in range(s + 1)]
        for v in hood:
            for a, x in rows[v].items():
                columns[a].append(x)
        if column_amo:
            for lits in columns:
                amo(lits)
        if not coverage:
            continue

        if len(centers) > 1:
            for a, lits in enumerate(columns):
                if len(lits) > 4:
                    used = allocate()
                    clauses.append([-used, *lits])
                    clauses.extend([-x, used] for x in lits)
                    columns[a] = [used]

        for v in centers:
            row = rows[v]
            one_spare = []
            loose_labels = set()
            loose_lits = []
            for a, x in row.items():
                spare = s - (a > 0) - (a < s) - d
                if spare == 1:
                    one_spare.append(x)
                elif spare >= 2:
                    loose_labels.add(a)
                    loose_lits.append(x)
            if len(loose_lits) == len(row):
                continue

            # With zero spare labels, every unblocked label must occur.
            # With one spare label, at most one unblocked label may be absent.
            missing = []
            has_tight_choice = len(one_spare) + len(loose_lits) < len(row)
            for a, lits in enumerate(columns):
                cover = lits + loose_lits
                for b in (a - 1, a, a + 1):
                    x = row.get(b)
                    if x is not None and b not in loose_labels:
                        cover.append(x)
                if one_spare:
                    z = allocate()
                    missing.append(z)
                    cover.append(z)
                    if has_tight_choice:
                        clauses.append([-z, *one_spare])
                require(cover)
            amo(missing)

    for u, v in sorted(pairs):
        left, right = rows[u], rows[v]
        if len(left) > len(right):
            left, right = right, left
        for a, x in left.items():
            y = right.get(a)
            if y is not None:
                clauses.append([-x, -y])

    return nvars, clauses, {"rows": list(zip(starts, domains))}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positive = {lit for lit in model_lits if lit > 0}
    labeling = [
        next(label for var, label in enumerate(domain, start) if var in positive)
        for start, domain in meta["rows"]
    ]
    return {"labeling": labeling}
