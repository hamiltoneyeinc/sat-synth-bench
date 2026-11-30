from itertools import combinations
from math import isqrt


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = instance["n"]
    span = instance["span"]
    blocks = [(0, 0)] * n
    meta = {"blocks": blocks}
    if n == 0:
        return 0, [], meta
    if span < 0:
        return 1, [[1], [-1]], meta

    adjacency = [set() for _ in range(n)]
    for u, v in instance["edges"]:
        if u != v:
            adjacency[u].add(v)
            adjacency[v].add(u)
    neighbors = [tuple(sorted(adj)) for adj in adjacency]
    degree = [len(adj) for adj in neighbors]
    clauses = []
    nvars = 0

    def allocate(count):
        nonlocal nvars
        first = nvars + 1
        nvars += count
        return range(first, first + count)

    def at_most_one(lits):
        size = len(lits)
        if size <= 7:
            clauses.extend([-a, -b] for a, b in combinations(lits, 2))
            return
        width = isqrt(size - 1) + 1
        horizontal = allocate((size + width - 1) // width)
        vertical = allocate(width)
        for index, lit in enumerate(lits):
            row, col = divmod(index, width)
            clauses.append([-lit, horizontal[row]])
            clauses.append([-lit, vertical[col]])
        at_most_one(horizontal)
        at_most_one(vertical)

    def label_prefixes(row):
        # Entry i is true exactly when the chosen label is at most i.
        if len(row) == 2:
            clauses.append([-row[0], -row[1]])
            return [row[0]]
        prefix = [row[0], *allocate(len(row) - 3), -row[-1]]
        for i in range(1, len(row) - 1):
            below, through, value = prefix[i - 1], prefix[i], row[i]
            clauses.extend((
                [-below, through],
                [-value, -below],
                [-value, through],
                [-through, below, value],
            ))
        return prefix

    def enforce_order(left, right, gap):
        # A right label at most i requires a left label at most i - gap.
        clauses.append([-right[gap - 1]])
        clauses.append([left[len(left) - gap]])
        for i in range(gap, len(right)):
            clauses.append([-right[i], left[i - gap]])

    def interval_literals(row):
        intervals = allocate(len(row) - 1)
        for i, both in enumerate(intervals):
            a, b = row[i], row[i + 1]
            clauses.extend(([-a, both], [-b, both], [-both, a, b]))
        return intervals

    def square_is_complete(vertices):
        size = len(vertices)
        if size > 384:
            return False
        probe = min(vertices, key=degree.__getitem__)
        if sum(degree[w] for w in neighbors[probe]) < size - 1:
            return False
        for v in vertices:
            reached = adjacency[v] | {v}
            for w in neighbors[v]:
                reached.update(adjacency[w])
                if len(reached) == size:
                    break
            if len(reached) != size:
                return False
        return True

    seen = bytearray(n)
    for root in range(n):
        if seen[root] or not neighbors[root]:
            continue
        seen[root] = 1
        frontier = [root]
        vertices = []
        while frontier:
            u = frontier.pop()
            vertices.append(u)
            for v in neighbors[u]:
                if not seen[v]:
                    seen[v] = 1
                    frontier.append(v)
        vertices.sort()

        size = len(vertices)
        edge_count = sum(degree[v] for v in vertices) // 2
        pivot = max(vertices, key=lambda v: (degree[v], -v))
        width = min(span + 1, 2 * size - 1)
        # A neighbor w accounts for at most 3 + (degree[w] - 1)
        # forbidden labels when extending a partial labeling.
        greedy_bound = max(
            sum(degree[w] + 2 for w in neighbors[v]) for v in vertices
        )
        width = min(width, greedy_bound + 1)
        if edge_count == size - 1:
            # Rooted tree: exclude the parent band, the grandparent label,
            # and labels already used by siblings.
            width = min(width, degree[pivot] + 3)

        twins = {}
        for v in vertices:
            twins.setdefault(neighbors[v], []).append(v)

        orders = []
        if width > 1:
            for members in twins.values():
                orders.extend((u, v, 1) for u, v in zip(members, members[1:]))
        if width > 2:
            # Reflect about the largest used label after translating to zero.
            # Sorting twins then only lowers the left label and raises the right.
            neighbor = max(neighbors[pivot], key=lambda v: (degree[v], -v))
            orders.append((pivot, twins[neighbors[neighbor]][-1], 2))
        ordered = {v for u, w, _ in orders for v in (u, w)}

        rows = {}
        domains = {}
        prefixes = {}
        for v in vertices:
            row = tuple(allocate(width))
            blocks[v] = (row[0], width)
            rows[v] = row
            clauses.append(list(row))
            domain = row

            # The neighbors need distinct labels outside the forbidden band.
            if degree[v] > width - 2:
                clauses.extend([-lit] for lit in row)
            elif degree[v] == width - 2:
                clauses.extend([-lit] for lit in row[1:-1])
                domain = (row[0],) + (0,) * (width - 2) + (row[-1],)
            domains[v] = domain

            if v in ordered:
                prefixes[v] = label_prefixes(row)
            else:
                at_most_one([lit for lit in domain if lit])
        for u, v, gap in orders:
            enforce_order(prefixes[u], prefixes[v], gap)

        complete = square_is_complete(vertices)
        if complete:
            for color in range(width):
                at_most_one([domains[v][color] for v in vertices
                             if domains[v][color]])
            if size > width:
                # Fixing any pivot label leaves fewer slots than vertices.
                clauses.extend([-lit] for lit in rows[pivot])
        if complete and size == width:
            for color in range(width):
                clauses.append([rows[v][color] for v in vertices])
        else:
            clauses.append([rows[v][0] for v in vertices])

        use_intervals = width >= 4 and edge_count >= 4 * size
        intervals = {}
        for u in vertices:
            for v in neighbors[u]:
                if u >= v:
                    continue
                narrow_u = degree[u] == width - 2
                narrow_v = degree[v] == width - 2
                if use_intervals and not (narrow_u or narrow_v):
                    for w in (u, v):
                        if w not in intervals:
                            intervals[w] = interval_literals(rows[w])
                    clauses.extend([-a, -b] for a, b in
                                   zip(intervals[u], intervals[v]))
                    continue

                left, right = domains[u], domains[v]
                if narrow_v:
                    left, right = right, left
                colors = (0, width - 1) if narrow_u or narrow_v else range(width)
                for color in colors:
                    lit = -left[color]
                    if not complete and right[color]:
                        clauses.append([lit, -right[color]])
                    if color and right[color - 1]:
                        clauses.append([lit, -right[color - 1]])
                    if color + 1 < width and right[color + 1]:
                        clauses.append([lit, -right[color + 1]])

        if not complete:
            seen_pairs = set()
            for group in twins:
                if len(group) < 2:
                    continue
                if width > 1 and all(neighbors[v] == neighbors[group[0]]
                                     for v in group):
                    continue
                if len(group) <= 7:
                    for u, v in combinations(group, 2):
                        if v in adjacency[u] or (u, v) in seen_pairs:
                            continue
                        seen_pairs.add((u, v))
                        clauses.extend([-a, -b] for a, b in
                                       zip(domains[u], domains[v]) if a and b)
                else:
                    for color in range(width):
                        at_most_one([domains[v][color] for v in group
                                     if domains[v][color]])

        for v in vertices:
            if degree[v] not in (width - 2, width - 3):
                continue
            row = rows[v]
            for color in range(width):
                # If the band leaves exactly degree[v] choices, every
                # compatible color must occur among the neighbors.
                cover = list(row[max(0, color - 1):color + 2])
                if degree[v] == width - 3:
                    if color > 1:
                        cover.append(row[0])
                    if color + 2 < width:
                        cover.append(row[-1])
                cover.extend(domains[w][color] for w in neighbors[v]
                             if domains[w][color])
                clauses.append(cover)

    return nvars, clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positive = {lit for lit in model_lits if lit > 0}
    labeling = [
        next(color for color in range(width) if first + color in positive)
        if width else 0
        for first, width in meta["blocks"]
    ]
    return {"labeling": labeling}
