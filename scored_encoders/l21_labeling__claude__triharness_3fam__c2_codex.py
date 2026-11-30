from itertools import combinations
from math import isqrt


class _CNF:
    def __init__(self):
        self.nvars = 0
        self.clauses = []

    def var(self):
        self.nvars += 1
        return self.nvars

    def at_most_one(self, literals):
        size = len(literals)
        add = self.clauses.append
        if size <= 7:
            self.clauses.extend([-a, -b] for a, b in combinations(literals, 2))
        elif size <= 16:
            previous = self.var()
            add([-literals[0], previous])
            for literal in literals[1:-1]:
                current = self.var()
                add([-literal, current])
                add([-previous, current])
                add([-literal, -previous])
                previous = current
            add([-literals[-1], -previous])
        else:
            width = isqrt(size - 1) + 1
            rows = [self.var() for _ in range((size + width - 1) // width)]
            columns = [self.var() for _ in range(width)]
            for index, literal in enumerate(literals):
                row, column = divmod(index, width)
                add([-literal, rows[row]])
                add([-literal, columns[column]])
            self.at_most_one(rows)
            self.at_most_one(columns)

    def _compare(self, a, b, limit):
        high = self.var()
        self.clauses.extend(([-a, high], [-b, high], [a, b, -high]))
        if limit == 1:
            return [high]
        low = self.var()
        self.clauses.extend(([a, -low], [b, -low], [-a, -b, low]))
        return [high, low]

    def _merge(self, left, right, limit):
        # Odd-even merge, retaining only the leading requested outputs.
        if not limit or not left or not right:
            return (left or right)[:limit]
        if len(left) == len(right) == 1:
            return self._compare(left[0], right[0], min(2, limit))
        odd = self._merge(left[::2], right[::2], (limit + 2) // 2)
        even = self._merge(left[1::2], right[1::2], limit // 2)
        result = [odd[0]]
        for index, literal in enumerate(even, 1):
            if index == len(odd):
                result.append(literal)
            else:
                result.extend(self._compare(literal, odd[index],
                                            min(2, limit - len(result))))
        if len(result) < limit and len(odd) > len(even) + 1:
            result.append(odd[-1])
        return result

    def _top(self, literals, limit):
        if len(literals) <= 1:
            return literals
        mid = len(literals) // 2
        return self._merge(self._top(literals[:mid], limit),
                           self._top(literals[mid:], limit), limit)

    def exactly(self, literals, count):
        if count == len(literals):
            self.clauses.extend([literal] for literal in literals)
            return
        if count > len(literals) - count:
            count = len(literals) - count
            literals = [-literal for literal in literals]
        if count == 1:
            self.clauses.append(literals)
            self.at_most_one(literals)
        else:
            thresholds = self._top(literals, count + 1)
            self.clauses.extend(([thresholds[count - 1]], [-thresholds[count]]))


def _quotient(n, edges):
    neighbors = [set() for _ in range(n)]
    for u, v in edges:
        if u != v:
            neighbors[u].add(v)
            neighbors[v].add(u)
    by_neighborhood = {}
    for v, row in enumerate(neighbors):
        if row:
            by_neighborhood.setdefault(tuple(sorted(row)), []).append(v)
    # Vertices with the same nonempty open neighborhood are independent
    # and have identical external constraints. Store their set of labels.
    groups = list(by_neighborhood.values())
    owner = [-1] * n
    for index, members in enumerate(groups):
        for v in members:
            owner[v] = index
    graph = [tuple(sorted({owner[v] for v in row})) for row in by_neighborhood]
    return groups, graph, -1 in owner


def _components(graph):
    seen = bytearray(len(graph))
    for start in range(len(graph)):
        if seen[start]:
            continue
        component = [start]
        seen[start] = 1
        for v in component:
            for w in graph[v]:
                if not seen[w]:
                    seen[w] = 1
                    component.append(w)
        yield sorted(component)


def _complete_square(component, graph):
    if len(component) > 256:
        return False
    for v in component:
        reachable = set(graph[v])
        reachable.add(v)
        for w in graph[v]:
            reachable.update(graph[w])
        if len(reachable) != len(component):
            return False
    return True


def _columns(vertices, choices, slots):
    columns = [[] for _ in range(slots)]
    for v in vertices:
        for label, literal in choices[v].items():
            columns[label].append(literal)
    return columns


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n, span = instance["n"], instance["span"]
    meta = {"groups": []}
    if n == 0:
        return 0, [], meta
    if span < 0:
        return 1, [[1], [-1]], meta

    groups, graph, has_isolates = _quotient(n, instance["edges"])
    sizes = [len(group) for group in groups]
    degrees = [sum(sizes[w] for w in row) for row in graph]
    cnf = _CNF()
    add = cnf.clauses.append
    if has_isolates:
        # One normalized label choice represents all isolated vertices.
        zero, one = cnf.var(), cnf.var()
        cnf.clauses.extend(([zero, one], [-zero, -one], [-one]))

    for component in _components(graph):
        population = sum(sizes[v] for v in component)
        # Each earlier neighbor forbids at most three labels. Each
        # distance-two vertex forbids one and is counted by a two-step walk.
        greedy_span = max(2 * degrees[v] + sum(sizes[w] * degrees[w]
                          for w in graph[v]) for v in component)
        slots = 1 + min(span, 2 * (population - 1), greedy_span)
        last = slots - 1
        middle = last // 2
        complete = _complete_square(component, graph)
        tight = {v for v in component if sizes[v] + degrees[v] == last}
        anchor = max(component, key=lambda v: (v in tight, sizes[v] == 1,
                                               degrees[v], -v))
        choices = {}
        for v in component:
            count = sizes[v]
            # The group and its neighbors are all different. At equality
            # in the one-gap bound, the group occupies a prefix or suffix.
            if v in tight:
                labels = list(range(count))
                if v != anchor:
                    labels.extend(range(max(count, slots - count), slots))
            elif v == anchor and count == 1:
                labels = list(range(middle + 1))
            else:
                labels = list(range(slots))
            row = {label: cnf.var() for label in labels}
            choices[v] = row
            meta["groups"].append((groups[v], row[0], labels))
            literals = list(row.values())

            if sizes[v] + degrees[v] >= slots or (complete and population > slots):
                # A closed neighborhood needs an unused label between the
                # group's labels and its neighbors' labels.
                add(literals)
                cnf.clauses.extend([-literal] for literal in literals)
            elif v in tight and v != anchor and count > 1:
                left, right = row[0], row[last]
                add([left, right])
                add([-left, -right])
                for label, literal in row.items():
                    if label != 0 and label != last:
                        add([-left, literal if label < count else -literal])
                        add([-right, literal if label >= slots - count else -literal])
            else:
                cnf.exactly(literals, count)

        # Translate the minimum to zero, then choose an orientation by
        # reflecting within the used interval.
        if not (complete and population == slots):
            add([choices[v][0] for v in component])
        if anchor not in tight and sizes[anchor] > 1:
            add([literal for label, literal in choices[anchor].items() if label <= middle])

        if complete:
            for column in _columns(component, choices, slots):
                cnf.at_most_one(column)
                if population == slots and column:
                    add(column)

        pairs = set()
        for v in component:
            neighbors = graph[v]
            row = choices[v]
            near_tight = sizes[v] == 1 and degrees[v] + 3 == slots
            if v in tight or near_tight or (not complete and len(neighbors) > 7):
                columns = _columns(neighbors, choices, slots)
                if not complete and len(neighbors) > 7:
                    for column in columns:
                        cnf.at_most_one(column)
                if v in tight:
                    count = sizes[v]
                    for label in range(count + 1, slots):
                        add([-row[0]] + columns[label])
                    if last in row:
                        for label in range(slots - count - 1):
                            add([-row[last]] + columns[label])
                elif near_tight:
                    ends = [row[label] for label in (0, last) if label in row]
                    for label, column in enumerate(columns):
                        adjacent = [row[k] for k in (label - 1, label, label + 1)
                                    if 0 < k < last and k in row]
                        add(column + ends + adjacent)
            if not complete and len(neighbors) <= 7:
                pairs.update(combinations(neighbors, 2))

        offsets = (-1, 1) if complete else (-1, 0, 1)
        for v in component:
            for w in graph[v]:
                if v >= w:
                    continue
                pairs.discard((v, w))
                left, right = choices[v], choices[w]
                if len(left) > len(right):
                    left, right = right, left
                for label, literal in left.items():
                    for offset in offsets:
                        other = right.get(label + offset)
                        if other is not None:
                            add([-literal, -other])

        for v, w in sorted(pairs):
            left, right = choices[v], choices[w]
            if len(left) > len(right):
                left, right = right, left
            for label, literal in left.items():
                other = right.get(label)
                if other is not None:
                    add([-literal, -other])

    return cnf.nvars, cnf.clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positive = {literal for literal in model_lits if literal > 0}
    labeling = [0] * instance["n"]
    for vertices, first, labels in meta["groups"]:
        selected = (label for index, label in enumerate(labels)
                    if first + index in positive)
        for vertex, label in zip(vertices, selected):
            labeling[vertex] = label
    return {"labeling": labeling}
