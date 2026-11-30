from itertools import combinations
from math import isqrt


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = instance["n"]
    span = instance["span"]
    if n == 0:
        return 0, [], {"rows": []}
    if span < 0:
        return 1, [[1], [-1]], {}

    clauses = []
    add = clauses.append
    nvars = 0

    def fresh(count):
        nonlocal nvars
        first = nvars + 1
        nvars += count
        return range(first, nvars + 1)

    def prefix_amo(lits):
        prefix = fresh(len(lits) - 1)
        add([-lits[0], prefix[0]])
        for i in range(1, len(lits) - 1):
            add([-lits[i], prefix[i]])
            add([-prefix[i - 1], prefix[i]])
            add([-lits[i], -prefix[i - 1]])
        add([-lits[-1], -prefix[-1]])
        # With exactly one input true, prefix[i] means its index is at most i.
        return prefix

    def amo(lits):
        count = len(lits)
        if count <= 7:
            clauses.extend([-a, -b] for a, b in combinations(lits, 2))
        elif count < 48:
            prefix_amo(lits)
        else:
            width = isqrt(count - 1) + 1
            row_select = fresh((count + width - 1) // width)
            col_select = fresh(width)
            for i, lit in enumerate(lits):
                r, c = divmod(i, width)
                add([-lit, row_select[r]])
                add([-lit, col_select[c]])
            amo(row_select)
            amo(col_select)

    def occupied(lits):
        if not lits:
            return 0
        if len(lits) == 1:
            return lits[0]
        use = fresh(1).start
        clauses.extend([-lit, use] for lit in lits)
        add([-use, *lits])
        return use

    graph = [set() for _ in range(n)]
    for u, v in instance["edges"]:
        if u != v:
            graph[u].add(v)
            graph[v].add(u)

    # Nonisolated vertices with identical open neighborhoods are interchangeable
    # and pairwise at distance two. Quotient edges represent complete joins.
    groups = []
    by_neighborhood = {}
    group_of = [0] * n
    for v, adj in enumerate(graph):
        key = tuple(sorted(adj))
        g = by_neighborhood.get(key) if key else None
        if g is None:
            g = len(groups)
            groups.append([])
            if key:
                by_neighborhood[key] = g
        groups[g].append(v)
        group_of[v] = g

    neighbors = [
        tuple(sorted({group_of[w] for w in graph[members[0]]}))
        for members in groups
    ]
    degree = [len(graph[members[0]]) for members in groups]
    group_count = len(groups)
    colors = [None] * group_count
    active = [None] * group_count
    rows = [None] * n
    tight = [False] * group_count
    seen = [False] * group_count

    for start in range(group_count):
        if seen[start]:
            continue
        component = [start]
        seen[start] = True
        for g in component:
            for h in neighbors[g]:
                if not seen[h]:
                    seen[h] = True
                    component.append(h)

        total = sum(len(groups[g]) for g in component)
        root = min(component, key=lambda g: (-degree[g], groups[g][0]))
        delta = degree[root]
        # Distinct even labels give the first bound. In a greedy existence
        # proof, previously labeled vertices forbid at most delta*(delta+2)
        # labels per step, which gives the second bound.
        limit = min(span, 2 * (total - 1), delta * (delta + 2))

        for g in component:
            members = groups[g]
            size = len(members)
            local_size = degree[g] + size

            # The class and its neighbors use distinct labels. A transition
            # between the two sides in sorted label order requires a gap.
            # With exactly one gap available, each side is a contiguous block.
            tight[g] = bool(degree[g]) and local_size == limit
            class_rows = []
            previous_prefix = ()
            for rank, v in enumerate(members):
                options = (rank, limit - size + 1 + rank) if tight[g] else None
                lits = fresh(2 if options is not None else limit + 1)
                rows[v] = (lits.start, len(lits), options)
                add(list(lits))

                if tight[g]:
                    amo(lits)
                    if class_rows:
                        first_low = class_rows[0][0]
                        add([-first_low, lits[0]])
                        add([first_low, -lits[0]])
                elif size > 1:
                    current_prefix = prefix_amo(lits) if limit else ()
                    if class_rows:
                        add([-lits[0]])
                        add([-class_rows[-1][-1]])
                        for i in range(1, limit):
                            add([-current_prefix[i], previous_prefix[i - 1]])
                    previous_prefix = current_prefix
                else:
                    amo(lits)
                class_rows.append(lits)

            if degree[g] and local_size > limit:
                clauses.extend([-lit] for lit in class_rows[0])

            if tight[g]:
                buckets = [[] for _ in range(limit + 1)]
                for rank, lits in enumerate(class_rows):
                    buckets[rank].append(lits[0])
                    buckets[limit - size + 1 + rank].append(lits[1])
                colors[g] = [occupied(bucket) for bucket in buckets]
                active[g] = tuple(c for c, lit in enumerate(colors[g]) if lit)
            else:
                colors[g] = (
                    class_rows[0] if size == 1
                    else [occupied(column) for column in zip(*class_rows)]
                )
                active[g] = range(limit + 1)

        if delta:
            # Moving the minimum to zero and the maximum to the limit can
            # only increase differences. Reflection preserves all constraints.
            add([colors[g][0] for g in component if colors[g][0]])
            if limit:
                add([colors[g][limit] for g in component if colors[g][limit]])
            if tight[root]:
                add([rows[groups[root][0]][0]])
            else:
                # Reflection followed by reordering the class exchanges the
                # lower and upper medians and complements their labels.
                median = groups[root][(len(groups[root]) - 1) // 2]
                first = rows[median][0]
                clauses.extend([-first - c] for c in range(limit // 2 + 1, limit + 1))

    def forbid_close(a, b):
        if len(active[a]) > len(active[b]):
            a, b = b, a
        left, right = colors[a], colors[b]
        last = len(right) - 1
        for c in active[a]:
            neg = -left[c]
            if c and right[c - 1]:
                add([neg, -right[c - 1]])
            if right[c]:
                add([neg, -right[c]])
            if c < last and right[c + 1]:
                add([neg, -right[c + 1]])

    for g, adj in enumerate(neighbors):
        for h in adj:
            if g < h:
                forbid_close(g, h)

    # Small neighborhoods share deduplicated binary clauses. Large ones use
    # a separate AMO for each label, with one input per neighboring class.
    large = [len(adj) > 10 for adj in neighbors]
    large_centers = [set() for _ in groups]
    for g, adj in enumerate(neighbors):
        if large[g]:
            for h in adj:
                large_centers[h].add(g)

    pairs = set()
    for g, adj in enumerate(neighbors):
        if large[g]:
            continue
        for a, b in combinations(adj, 2):
            key = (a, b)
            if key in pairs or not large_centers[a].isdisjoint(large_centers[b]):
                continue
            pairs.add(key)
            if len(active[a]) > len(active[b]):
                a, b = b, a
            left, right = colors[a], colors[b]
            clauses.extend([-left[c], -right[c]] for c in active[a] if right[c])

    for g, adj in enumerate(neighbors):
        own = colors[g]
        limit = len(own) - 1
        size = len(groups[g])
        interior_tight = size == 1 and 0 < degree[g] == limit - 2
        if not (large[g] or tight[g] or interior_tight):
            continue

        first_low = rows[groups[g][0]][0]
        for c, column in enumerate(zip(*(colors[h] for h in adj))):
            present = [lit for lit in column if lit]
            if large[g]:
                amo(present)

            if tight[g]:
                # Every label in the opposite block must occur at a neighbor.
                required_if_low = c > size
                required_if_high = c < limit - size
                if required_if_low and required_if_high and present:
                    add(present)
                else:
                    if required_if_low:
                        add([-first_low, *present])
                    if required_if_high:
                        add([first_low, *present])
            elif interior_tight:
                # An interior center leaves exactly degree[g] available
                # labels. Each must occur unless the center exempts it.
                exempt = [own[0], own[limit]]
                lo, hi = max(1, c - 1), min(limit, c + 2)
                exempt.extend(own[lo:hi])
                if len(exempt) < len(own):
                    add(present + exempt)

    return nvars, clauses, {"rows": rows}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positive = {lit for lit in model_lits if lit > 0}
    labeling = []
    for first, count, options in meta["rows"]:
        index = next(i for i in range(count) if first + i in positive)
        labeling.append(index if options is None else options[index])
    return {"labeling": labeling}
