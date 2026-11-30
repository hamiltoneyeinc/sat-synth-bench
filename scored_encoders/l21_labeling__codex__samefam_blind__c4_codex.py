from itertools import combinations
from math import isqrt


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n, span = instance["n"], instance["span"]
    meta = {"classes": []}
    if n == 0:
        return 0, [], meta
    if span < 0:
        return 1, [[1], [-1]], meta

    clauses = []
    add = clauses.append
    nvars = 0

    def fresh(count):
        nonlocal nvars
        first = nvars + 1
        nvars += count
        return range(first, nvars + 1)

    def amo(lits):
        size = len(lits)
        if size <= 7:
            clauses.extend([-a, -b] for a, b in combinations(lits, 2))
        elif size < 16:
            prefix = fresh(size - 1)
            add([-lits[0], prefix[0]])
            for i in range(1, size - 1):
                add([-lits[i], prefix[i]])
                add([-prefix[i - 1], prefix[i]])
                add([-lits[i], -prefix[i - 1]])
            add([-lits[-1], -prefix[-1]])
        else:
            width = isqrt(size - 1) + 1
            horizontal = fresh((size + width - 1) // width)
            vertical = fresh(width)
            for i, lit in enumerate(lits):
                row, col = divmod(i, width)
                add([-lit, horizontal[row]])
                add([-lit, vertical[col]])
            amo(horizontal)
            amo(vertical)

    def totalizer(lits, cap):
        if len(lits) == 1:
            return lits
        mid = len(lits) // 2
        left = totalizer(lits[:mid], cap)
        right = totalizer(lits[mid:], cap)
        out = fresh(min(cap, len(left) + len(right)))
        for i in range(len(left) + 1):
            for j in range(min(len(right), len(out) - i) + 1):
                level = i + j
                if level:
                    add([out[level - 1], *([-left[i - 1]] if i else []),
                         *([-right[j - 1]] if j else [])])
                if level < len(out):
                    add([-out[level], *left[i:i + 1], *right[j:j + 1]])
        clauses.extend([-b, a] for a, b in zip(out, out[1:]))
        return out

    def exactly(lits, count):
        if 2 * count > len(lits):
            lits = [-lit for lit in lits]
            count = len(lits) - count
        if count == 0:
            clauses.extend([-lit] for lit in lits)
        elif count == 1:
            add(lits)
            amo(lits)
        else:
            sums = totalizer(lits, count + 1)
            add([sums[count - 1]])
            add([-sums[count]])

    def occupied(lits):
        if len(lits) < 2:
            return lits[0] if lits else 0
        out = fresh(1).start
        clauses.extend([-lit, out] for lit in lits)
        add([-out, *lits])
        return out

    def exclude(pairs, deduplicate=False):
        present = ((a, b) for a, b in pairs if a and b)
        if deduplicate:
            present = dict.fromkeys(present)
        clauses.extend([-a, -b] for a, b in present)

    graph = [set() for _ in range(n)]
    for u, v in instance["edges"]:
        if u != v:
            graph[u].add(v)
            graph[v].add(u)
    groups, twins = [], {}
    group_of = [-1] * n
    for v, adj in enumerate(graph):
        if not adj:
            add([fresh(1).start])
            continue
        key = tuple(sorted(adj))
        g = twins.get(key)
        if g is None:
            g = twins[key] = len(groups)
            groups.append([])
        groups[g].append(v)
        group_of[v] = g

    neighbors = [
        tuple(sorted({group_of[w] for w in graph[members[0]]}))
        for members in groups
    ]
    size = list(map(len, groups))
    degree = [len(graph[members[0]]) for members in groups]

    def square_complete(component):
        count = len(component)
        if count > 2048 or any(
            sum(len(neighbors[h]) for h in neighbors[g]) < count - 1
            for g in component
        ):
            return False
        bit = {g: 1 << i for i, g in enumerate(component)}
        closed = {g: bit[g] | sum(bit[h] for h in neighbors[g]) for g in component}
        full = (1 << count) - 1
        for g in component:
            reached = closed[g]
            for h in neighbors[g]:
                reached |= closed[h]
                if reached == full:
                    break
            if reached != full:
                return False
        return True

    rows = [None] * len(groups)
    active = [None] * len(groups)
    tight = [False] * len(groups)

    def columns(vertices):
        return [[lit for lit in col if lit] for col in zip(*(rows[g] for g in vertices))]

    def distinct(cols, count, witness, bands=None):
        for c, col in enumerate(cols):
            band = bands[c] if bands is not None else 0
            amo([*col, band] if band else col)
        used = [col for col in cols if col]
        if len(used) == count:
            clauses.extend(used)
        elif len(used) < count:
            clauses.extend([-lit] for lit in dict.fromkeys(witness) if lit)

    seen = bytearray(len(groups))
    for start in range(len(groups)):
        if seen[start]:
            continue
        seen[start] = 1
        component = [start]
        for g in component:
            for h in neighbors[g]:
                if not seen[h]:
                    seen[h] = 1
                    component.append(h)

        total = sum(size[g] for g in component)
        # Each already labeled neighbor forbids up to two extra labels.
        greedy = max(
            2 * degree[g] + min(total - 1, sum(size[h] * degree[h] for h in neighbors[g]))
            for g in component
        )
        limit = min(span, 2 * (total - 1), greedy)
        if sum(size[g] * degree[g] for g in component) == 2 * (total - 1):
            # In a rooted tree, exclude the parent band and grandparent label.
            limit = min(limit, max(degree[g] for g in component) + 2)

        for g in component:
            tight[g] = size[g] + degree[g] == limit
        root = min(component, key=lambda g: (not tight[g], size[g] != 1, -degree[g], g))

        for g in component:
            if tight[g]:
                # The class and its neighbors fill two blocks with one gap.
                low = fresh(1).start
                high_start = limit - size[g] + 1
                common = fresh(1).start if high_start < size[g] else 0
                if common:
                    add([common])
                row = [
                    common if high_start <= c < size[g] else
                    low if c < size[g] else -low if c >= high_start else 0
                    for c in range(limit + 1)
                ]
            else:
                width = limit // 2 + 1 if g == root and size[g] == 1 else limit + 1
                lits = list(fresh(width))
                row = lits + [0] * (limit + 1 - width)
                if size[g] + degree[g] > limit:
                    add(lits)
                    clauses.extend([-lit] for lit in lits)
                else:
                    exactly(lits, size[g])
            rows[g] = row
            active[g] = [c for c, lit in enumerate(row) if lit]
            meta["classes"].append((groups[g], row))

        # Stretch the extrema to the endpoints, then choose a reflection.
        add([rows[g][0] for g in component if rows[g][0]])
        if limit:
            add([rows[g][limit] for g in component if rows[g][limit]])
        if tight[root]:
            add([rows[root][0]])
        elif size[root] > 1:
            guard = []
            for c in range((limit + 1) // 2):
                low, high = rows[root][c], rows[root][limit - c]
                add(guard + [low, -high])
                if 2 * (c + 1) < limit:
                    equal = fresh(1).start
                    add(guard + [-high, equal])
                    add(guard + [low, equal])
                    guard = [-equal]

        complete = square_complete(component)
        if complete:
            distinct(columns(component), total, rows[root])
        large = {g for g in component if len(neighbors[g]) > 10 and not complete}
        threshold = 7 if complete else 4
        dense = {
            g for g in component if limit >= 3 and g not in large and not tight[g]
            and sum(h not in large and not tight[h] for h in neighbors[g]) >= threshold
        }
        windows = {}
        for g in component:
            if g in dense and any(h in dense for h in neighbors[g]):
                row = rows[g]
                windows[g] = [row[0], *(
                    occupied([lit for lit in (a, b) if lit])
                    for a, b in zip(row, row[1:])
                ), row[-1]]

        offsets = (-1, 1) if complete else (-1, 0, 1)
        for g in component:
            for h in neighbors[g]:
                if g >= h or g in large or h in large:
                    continue
                a, b = (h, g) if h in windows and g not in windows else (g, h)
                if b in windows:
                    exclude(zip(windows[a][1:-1], windows[b][1:-1]))
                elif a in windows:
                    slots = windows[a]
                    exclude(((slots[i], rows[b][c])
                             for c in active[b] for i in (c, c + 1)), True)
                else:
                    if len(active[a]) > len(active[b]):
                        a, b = b, a
                    exclude(((rows[a][c], rows[b][c + offset])
                             for c in active[a] for offset in offsets
                             if 0 <= c + offset <= limit), tight[a] or tight[b])

        if not complete:
            pairs = set()
            covered = {g: large.intersection(neighbors[g]) for g in component}
            for g in component:
                if g in large:
                    continue
                for a, b in combinations(neighbors[g], 2):
                    if ((a, b) in pairs or groups[b][0] in graph[groups[a][0]]
                            or not covered[a].isdisjoint(covered[b])):
                        continue
                    pairs.add((a, b))
                    if len(active[a]) > len(active[b]):
                        a, b = b, a
                    exclude(((rows[a][c], rows[b][c]) for c in active[a]),
                            tight[a] or tight[b])

        for g in component:
            interior = size[g] == 1 and degree[g] == limit - 2
            if g not in large and not tight[g] and not interior:
                continue
            row, cols = rows[g], columns(neighbors[g])
            if g in large:
                # A center band and its neighbors compete for each label.
                bands = [occupied(list(dict.fromkeys(
                    lit for lit in row[max(0, c - 1):c + 2] if lit
                ))) for c in range(limit + 1)]
                distinct(cols, degree[g], rows[neighbors[g][0]], bands)
            for c, hits in enumerate(cols):
                if tight[g]:
                    need_low = c > size[g]
                    need_high = c < limit - size[g]
                    if need_low and need_high and hits:
                        add(hits)
                    else:
                        if need_low:
                            add([-row[0], *hits])
                        if need_high:
                            add([row[0], *hits])
                elif interior:
                    band = row[max(1, c - 1):min(limit, c + 2)]
                    exempt = [lit for lit in (row[0], *band, row[-1]) if lit]
                    if len(exempt) < len(active[g]):
                        add(exempt + hits)

    return nvars, clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positive = {lit for lit in model_lits if lit > 0}
    labeling = [0] * instance["n"]
    for members, row in meta["classes"]:
        labels = [c for c, lit in enumerate(row)
                  if lit and (lit > 0) == (abs(lit) in positive)]
        for v, label in zip(members, labels):
            labeling[v] = label
    return {"labeling": labeling}
