from __future__ import annotations

from collections import defaultdict
from itertools import combinations
from math import isqrt


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = instance["n"]
    span = instance["span"]
    if n == 0:
        return 0, [], {"rows": []}
    if span < 0:
        return 1, [[1], [-1]], {"rows": []}

    neighbor_sets = [set() for _ in range(n)]
    for u, v in instance["edges"]:
        if u != v:
            neighbor_sets[u].add(v)
            neighbor_sets[v].add(u)
    neighbors = [tuple(sorted(group)) for group in neighbor_sets]
    del neighbor_sets
    degree = list(map(len, neighbors))

    clauses = []
    nvars = 0
    domains = [{} for _ in range(n)]
    rows = [None] * n

    def fresh():
        nonlocal nvars
        nvars += 1
        return nvars

    def amo(lits):
        size = len(lits)
        if size <= 6:
            clauses.extend([-a, -b] for a, b in combinations(lits, 2))
        elif size < 12:
            previous = fresh()
            clauses.append([-lits[0], previous])
            for lit in lits[1:-1]:
                current = fresh()
                clauses.extend([
                    [-lit, current], [-previous, current], [-lit, -previous]
                ])
                previous = current
            clauses.append([-lits[-1], -previous])
        else:
            width = isqrt(size - 1) + 1
            row_lits = [fresh() for _ in range((size + width - 1) // width)]
            col_lits = [fresh() for _ in range(width)]
            for index, lit in enumerate(lits):
                row, col = divmod(index, width)
                clauses.extend([[-lit, row_lits[row]], [-lit, col_lits[col]]])
            amo(row_lits)
            amo(col_lits)

    def all_different(vertices):
        columns = defaultdict(list)
        for v in vertices:
            for label, lit in domains[v].items():
                columns[label].append(lit)
        for column in columns.values():
            amo(column)
        if len(columns) == len(vertices):
            clauses.extend(columns.values())
        elif len(columns) < len(vertices):
            # Every choice in this row would require more distinct labels
            # than the union of the domains provides.
            clauses.extend([-lit] for lit in domains[vertices[0]].values())

    def increasing(left, right):
        entries = iter(left.items())
        entry = next(entries, None)
        prefix = None
        for label, lit in right.items():
            while entry is not None and entry[0] < label:
                source = entry[1]
                if prefix is None:
                    prefix = source
                else:
                    combined = fresh()
                    clauses.extend([
                        [-prefix, combined], [-source, combined],
                        [-combined, prefix, source],
                    ])
                    prefix = combined
                entry = next(entries, None)
            clauses.append([-lit, prefix] if prefix is not None else [-lit])

    def square_is_complete(vertices, groups, two_step_bound):
        # Two open-neighborhood classes in a connected graph give a biclique.
        if len(groups) == 2:
            return True
        size = len(vertices)
        if size > 1024 or any(two_step_bound[v] < size - 1 for v in vertices):
            return False
        bits = {v: 1 << i for i, v in enumerate(vertices)}
        closed = {
            v: bits[v] | sum(bits[w] for w in neighbors[v]) for v in vertices
        }
        full = (1 << size) - 1
        for v in vertices:
            reached = closed[v]
            for w in neighbors[v]:
                reached |= closed[w]
                if reached == full:
                    break
            if reached != full:
                return False
        return True

    seen = [False] * n
    for root in range(n):
        if seen[root]:
            continue
        seen[root] = True
        if not neighbors[root]:
            lit = fresh()
            clauses.append([lit])
            rows[root] = (lit, [0])
            continue

        component = [root]
        for v in component:
            for w in neighbors[v]:
                if not seen[w]:
                    seen[w] = True
                    component.append(w)
        component.sort()
        size = len(component)
        two_step_bound = {
            v: sum(degree[w] for w in neighbors[v]) for v in component
        }
        # In greedy order, each earlier neighbor forbids at most three
        # labels and each earlier distance-two vertex forbids one.
        greedy_bound = max(
            3 * degree[v] + min(size - 1, two_step_bound[v]) - degree[v]
            for v in component
        )
        limit = min(span, 2 * (size - 1), greedy_bound)
        anchor = max(component, key=lambda v: (degree[v], -v))
        groups = defaultdict(list)
        for v in component:
            groups[neighbors[v]].append(v)

        def neighbor_capacity(label):
            return limit - (label > 0) - (label < limit)

        # Translate the minimum to zero and reflect about the actual
        # maximum if needed. Sorting twins can only lower the anchor,
        # since it is the first vertex of its twin class.
        zeroes = []
        for twins in groups.values():
            last_rank = len(twins) - 1
            for rank, v in enumerate(twins):
                upper = limit - (last_rank - rank)
                if v == anchor:
                    upper = min(upper, limit // 2)
                labels = [
                    label for label in range(rank, upper + 1)
                    if degree[v] <= neighbor_capacity(label)
                ]
                blocked = not labels
                if blocked:
                    labels = [0]
                start = nvars + 1
                row = {label: fresh() for label in labels}
                domains[v] = row
                rows[v] = (start, labels)
                lits = list(row.values())
                clauses.append(lits)
                amo(lits)
                if blocked:
                    clauses.append([-lits[0]])
                if 0 in row:
                    zeroes.append(row[0])
            for u, v in zip(twins, twins[1:]):
                increasing(domains[u], domains[v])
        if zeroes:
            clauses.append(zeroes)

        complete = square_is_complete(component, groups, two_step_bound)
        if complete:
            all_different(component)
        else:
            pairs = defaultdict(set)
            for group in groups:
                if len(group) <= 6:
                    for u, v in combinations(group, 2):
                        pairs[u].add(v)
                else:
                    all_different(group)
            for u, partners in pairs.items():
                for v in sorted(partners):
                    left, right = domains[u], domains[v]
                    if len(left) > len(right):
                        left, right = right, left
                    clauses.extend(
                        [-lit, -right[label]]
                        for label, lit in left.items() if label in right
                    )

        # On higher-degree vertices share the indicators for intervals
        # {t - 1, t} across incident edges.
        windows = {}
        for v in component:
            row = domains[v]
            if degree[v] < 4 or len(row) < 4:
                continue
            slots = {}
            for label, lit in row.items():
                previous = row.get(label - 1)
                if previous is None:
                    slots[label] = lit
                else:
                    slot = fresh()
                    slots[label] = slot
                    clauses.extend([
                        [-previous, slot], [-lit, slot], [-slot, previous, lit]
                    ])
                slots[label + 1] = lit
            windows[v] = slots

        offsets = (-1, 1) if complete else (-1, 0, 1)
        for u in component:
            for v in neighbors[u]:
                if v <= u:
                    continue
                left_slots, right_slots = windows.get(u), windows.get(v)
                if left_slots is not None and right_slots is not None:
                    if len(left_slots) > len(right_slots):
                        left_slots, right_slots = right_slots, left_slots
                    previous_pair = None
                    for slot, a in left_slots.items():
                        b = right_slots.get(slot)
                        if b is not None and (a, b) != previous_pair:
                            clauses.append([-a, -b])
                            previous_pair = (a, b)
                elif left_slots is not None or right_slots is not None:
                    slots, row = (
                        (left_slots, domains[v]) if left_slots is not None
                        else (right_slots, domains[u])
                    )
                    for label, lit in row.items():
                        a, b = slots.get(label), slots.get(label + 1)
                        if a is not None:
                            clauses.append([-lit, -a])
                        if b is not None and b != a:
                            clauses.append([-lit, -b])
                else:
                    left, right = domains[u], domains[v]
                    if len(left) > len(right):
                        left, right = right, left
                    for label, lit in left.items():
                        for offset in offsets:
                            other = right.get(label + offset)
                            if other is not None:
                                clauses.append([-lit, -other])

        # A tight neighborhood uses every label available to its neighbors.
        for v in component:
            if degree[v] < limit - 2:
                continue
            row = domains[v]
            slack = [
                lit for label, lit in row.items()
                if degree[v] != neighbor_capacity(label)
            ]
            if len(slack) == len(row):
                continue
            hits = defaultdict(list)
            for w in neighbors[v]:
                for label, lit in domains[w].items():
                    hits[label].append(lit)
            for label in range(limit + 1):
                support = slack + hits.get(label, [])
                for candidate in (label - 1, label, label + 1):
                    lit = row.get(candidate)
                    if lit is not None:
                        support.append(lit)
                if support:
                    clauses.append(support)

    return nvars, clauses, {"rows": rows}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positive = {lit for lit in model_lits if lit > 0}
    labeling = [
        next(label for lit, label in enumerate(labels, start) if lit in positive)
        for start, labels in meta["rows"]
    ]
    return {"labeling": labeling}
