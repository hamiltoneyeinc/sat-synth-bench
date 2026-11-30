from bisect import bisect_right
from itertools import combinations
from math import isqrt


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n, span = instance["n"], instance["span"]
    if n == 0:
        return 0, [], {"groups": []}
    if span < 0:
        return 1, [[1], [-1]], {"groups": []}

    adjacency = [set() for _ in range(n)]
    for u, v in instance["edges"]:
        if u != v:
            adjacency[u].add(v)
            adjacency[v].add(u)

    # Nonisolated vertices with identical open neighborhoods share a set
    # of distinct labels. Their edges to any other group are complete.
    members, owner, groups = [], [], {}
    for v, row in enumerate(adjacency):
        key = tuple(sorted(row)) if row else (-v - 1,)
        group = groups.setdefault(key, len(members))
        if group == len(members):
            members.append([])
        members[group].append(v)
        owner.append(group)
    rows = [sorted({owner[u] for u in adjacency[g[0]]}) for g in members]
    sizes = [len(g) for g in members]
    degrees = [sum(sizes[u] for u in row) for row in rows]
    del adjacency, groups

    nvars, clauses = 0, []
    add = clauses.append

    def fresh():
        nonlocal nvars
        nvars += 1
        return nvars

    def require(lits):
        if lits:
            add(lits)
        else:
            x = fresh()
            clauses.extend(([x], [-x]))

    def disjunction(lits):
        if len(lits) < 2:
            return lits[0] if lits else 0
        used = fresh()
        for x in lits:
            add([-x, used])
        add([-used] + lits)
        return used

    def join(a, b):
        return disjunction([x for x in (a, b) if x])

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
            blocks = [fresh() for _ in range((size + width - 1) // width)]
            columns = [fresh() for _ in range(width)]
            for i, x in enumerate(lits):
                r, c = divmod(i, width)
                clauses.extend(([-x, blocks[r]], [-x, columns[c]]))
            amo(blocks)
            amo(columns)
            inputs = blocks
        if summarize:
            used = fresh()
            for x in inputs:
                add([-x, used])
            return used

    def compare(a, b, exact):
        if not a or not b:
            return a or b, 0
        high, low = fresh(), fresh()
        clauses.extend(([-a, high], [-b, high], [-a, -b, low]))
        if exact:
            clauses.extend(([-high, a, b], [-low, a], [-low, b]))
        return high, low

    def cardinality(lits, k, exact=False):
        size = len(lits)
        if k < 0 or (exact and k > size):
            require([])
            return
        if not exact and k >= size:
            return
        if exact and 2 * k > size:
            lits, k = [-x for x in lits], size - k
        if k == 0:
            clauses.extend([-x] for x in lits)
        elif k == 1:
            amo(lits)
            if exact:
                add(lits)
        else:
            cap = k + 1
            if cap <= size.bit_length() ** 2 // 4:
                ranked = []
                for x in lits:
                    updated = []
                    for y in ranked:
                        high, x = compare(y, x, exact)
                        updated.append(high)
                    if len(updated) < cap:
                        updated.append(x)
                    ranked = updated
            else:
                # A bitonic network bounds the cost of wider counters.
                width = 1 << (size - 1).bit_length()
                ranked = lits + [0] * (width - size)
                block = 2
                while block <= width:
                    step = block // 2
                    while step:
                        for i in range(width):
                            j = i ^ step
                            if i < j:
                                high, low = compare(ranked[i], ranked[j], exact)
                                ranked[i], ranked[j] = (low, high) if i & block else (high, low)
                        step //= 2
                    block *= 2
            add([-ranked[k]])
            if exact:
                add([ranked[k - 1]])

    def compatible(palette, demand):
        # A center label removes at most three colors from this palette.
        slack = palette.bit_count() - demand
        if slack < 0:
            return 0
        left, right = palette << 1, palette >> 1
        if slack == 0:
            return ~(left | palette | right)
        if slack == 1:
            return ~((left & palette) | (left & right) | (palette & right))
        if slack == 2:
            return ~(left & palette & right)
        return -1

    domains = [{} for _ in members]
    seen = bytearray(len(members))
    for start in range(len(members)):
        if seen[start]:
            continue
        component = [start]
        seen[start] = 1
        for v in component:
            for u in rows[v]:
                if not seen[u]:
                    seen[u] = 1
                    component.append(u)

        root = max(component, key=lambda v: (degrees[v], -v))
        degree = degrees[root]
        # Gap compression and the greedy count of at most Δ(Δ+2) bans.
        top = min(span, 2 * (sum(sizes[v] for v in component) - 1), degree * (degree + 2))
        full = (1 << (top + 1)) - 1
        palette = {v: full & compatible(full, degrees[v]) for v in component}
        if sizes[root] == 1:
            palette[root] &= (1 << (top // 2 + 1)) - 1

        for _ in range(2):
            allowed = {v: compatible(palette[v], sizes[v]) for v in component}
            updated = {}
            for v in component:
                mask, union = palette[v], 0
                for u in rows[v]:
                    mask &= allowed[u]
                    union |= palette[u]
                updated[v] = mask & compatible(union, degrees[v])
            palette = updated

        colors = {}
        for v in component:
            mask = palette[v]
            while mask:
                bit = mask & -mask
                c, x = bit.bit_length() - 1, fresh()
                domains[v][c] = x
                colors.setdefault(c, []).append(x)
                mask ^= bit
            cardinality(list(domains[v].values()), sizes[v], exact=True)

        if not degree:
            continue
        used = {c: disjunction(lits) for c, lits in colors.items()}
        require([used[0]] if 0 in used else [])
        for c, x in used.items():
            if c:
                add([-x] + [used[b] for b in (c - 2, c - 1) if b in used])

        # Reflect about the normalized component's actual maximum label.
        if sizes[root] == 1:
            suffix = [0] * (top + 2)
            for c in range(top, -1, -1):
                suffix[c] = join(used.get(c, 0), suffix[c + 1])
            neighbor = iter(domains[rows[root][0]].items())
            item, lower = next(neighbor, None), 0
            for c, x in domains[root].items():
                if c:
                    while item is not None and item[0] < c:
                        lower = join(lower, item[1])
                        item = next(neighbor, None)
                    add([-x] + ([suffix[2 * c]] if suffix[2 * c] else []))
                    add([-x] + [y for y in (suffix[2 * c + 1], lower) if y])
        else:
            # The root set's extreme labels can sum to at most the width.
            low_colors, prefix = [], []
            for c, x in domains[root].items():
                if 2 * c <= top:
                    low_colors.append(c)
                    prefix.append(join(prefix[-1] if prefix else 0, x))
                else:
                    i = bisect_right(low_colors, top - c)
                    add([-x] + ([prefix[i - 1]] if i else []))
            ceiling = (top - sizes[root] + 1) // 2
            require([x for c, x in domains[root].items() if c <= ceiling])

    packed = bytearray(len(members))
    for v, row in enumerate(rows):
        if not row:
            continue
        colors = {}
        for u in row:
            for c, x in domains[u].items():
                colors.setdefault(c, []).append(x)
        slack = len(colors) - degrees[v]
        tight_count = 0 <= slack <= 4
        packed[v] = len(row) > 1 and (len(row) >= 6 or tight_count)
        occupied = {}
        for c, lits in colors.items():
            used = amo(lits, packed[v])
            if packed[v]:
                occupied[c] = used
                if tight_count and len(lits) > 1:
                    add([-used] + lits)
        if packed[v]:
            for c, x in domains[v].items():
                for b in (c - 1, c, c + 1):
                    if b in occupied:
                        add([-x, -occupied[b]])
            if tight_count:
                cardinality([-x for x in occupied.values()], slack)

        if sizes[v] == 1 and 0 <= slack <= 3:
            # A center that uses up the slack forces every compatible color.
            tight = {c: x for c, x in domains[v].items()
                     if sum(b in colors for b in (c - 1, c, c + 1)) == slack}
            if tight:
                relaxed = [x for c, x in domains[v].items() if c not in tight]
                if len(relaxed) > 3:
                    active = fresh()
                    clauses.extend([-x, active] for x in tight.values())
                    relaxed = [-active]
                for c, lits in colors.items():
                    blocked = [tight[b] for b in (c - 1, c, c + 1) if b in tight]
                    if len(blocked) < len(tight):
                        add(relaxed + blocked + ([occupied[c]] if packed[v] else lits))

    for u, row in enumerate(rows):
        for v in row:
            if v <= u or packed[u] or packed[v]:
                continue
            for c, x in domains[u].items():
                for b in (c - 1, c, c + 1):
                    y = domains[v].get(b)
                    if y is not None:
                        add([-x, -y])
            for source, target in ((domains[u], domains[v]), (domains[v], domains[u])):
                if 2 <= len(target) <= 5:
                    for c, x in source.items():
                        support = [y for b, y in target.items() if abs(c - b) >= 2]
                        if len(support) <= 2 and len(target) - len(support) >= 2:
                            add([-x] + support)

    return nvars, clauses, {"groups": [(g, list(d.items())) for g, d in zip(members, domains)]}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    selected = {lit for lit in model_lits if lit > 0}
    labeling = [0] * instance["n"]
    for vertices, domain in meta["groups"]:
        chosen = (c for c, x in domain if x in selected)
        for v in vertices:
            labeling[v] = next(chosen)
    return {"labeling": labeling}
