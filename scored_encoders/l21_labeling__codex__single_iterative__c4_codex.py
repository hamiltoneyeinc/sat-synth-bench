from itertools import combinations
from math import isqrt


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n, span = instance["n"], instance["span"]
    if not n:
        return 0, [], {"groups": []}
    if span < 0:
        return 1, [[1], [-1]], {"groups": []}

    adjacency = [set() for _ in range(n)]
    for u, v in instance["edges"]:
        if u != v:
            adjacency[u].add(v)
            adjacency[v].add(u)
    buckets = {}
    for v, neighbors in enumerate(adjacency):
        key = tuple(sorted(neighbors)) if neighbors else (-v - 1,)
        buckets.setdefault(key, []).append(v)
    width = span + 1
    members = [group[i:i + width] for group in buckets.values()
               for i in range(0, len(group), width)]
    owner = [0] * n
    for g, vertices in enumerate(members):
        for v in vertices:
            owner[v] = g
    rows = [sorted({owner[u] for u in adjacency[group[0]]}) for group in members]
    sizes = [len(group) for group in members]
    degrees = [sum(sizes[u] for u in row) for row in rows]
    del adjacency, buckets, owner

    nvars, clauses, occupancy = 0, [], {}
    add = clauses.append

    def fresh():
        nonlocal nvars
        nvars += 1
        return nvars

    def either(lits):
        lits = [x for x in lits if x]
        if len(lits) < 2:
            return lits[0] if lits else 0
        out = fresh()
        clauses.extend([-x, out] for x in lits)
        add([-out] + lits)
        return out

    def amo(lits):
        size = len(lits)
        if size <= 6:
            clauses.extend([-a, -b] for a, b in combinations(lits, 2))
            return lits
        width = isqrt(size - 1) + 1
        blocks = [fresh() for _ in range((size + width - 1) // width)]
        columns = [fresh() for _ in range(width)]
        for i, x in enumerate(lits):
            r, c = divmod(i, width)
            clauses.extend(([-x, blocks[r]], [-x, columns[c]]))
        amo(blocks)
        amo(columns)
        return blocks

    def occupied(lits):
        if len(lits) == 1:
            return lits[0]
        key = tuple(lits)
        if key not in occupancy:
            parts = amo(lits)
            out = occupancy[key] = fresh()
            clauses.extend([-x, out] for x in parts)
            add([-out] + lits)
        return occupancy[key]

    def totalizer(lits, cap, exact):
        if len(lits) == 1:
            return lits
        mid = len(lits) // 2
        left = totalizer(lits[:mid], cap, exact)
        right = totalizer(lits[mid:], cap, exact)
        out = [fresh() for _ in range(min(cap, len(left) + len(right)))]
        for i in range(len(left) + 1):
            for j in range(min(len(right), len(out) - i) + 1):
                s = i + j
                if s:
                    add(([-left[i - 1]] if i else []) +
                        ([-right[j - 1]] if j else []) + [out[s - 1]])
                if exact and s < len(out):
                    add(left[i:i + 1] + right[j:j + 1] + [-out[s]])
        return out

    def cardinality(lits, k, exact=False):
        size = len(lits)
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
        elif not exact and k == size - 1:
            add([-x for x in lits])
        else:
            if k + 1 <= size.bit_length() ** 2 // 4:
                ranked = totalizer(lits, k + 1, exact)
            else:
                width = 1 << (size - 1).bit_length()
                ranked = lits + [0] * (width - size)
                for level in range(1, width.bit_length()):
                    block = 1 << level
                    for shift in range(level - 1, -1, -1):
                        step = 1 << shift
                        for i in range(width):
                            if i & step:
                                continue
                            j = i | step
                            a, b = ranked[i], ranked[j]
                            high, low = a or b, 0
                            if a and b:
                                high, low = fresh(), fresh()
                                clauses.extend(([-a, high], [-b, high], [-a, -b, low]))
                                if exact:
                                    clauses.extend(([-high, a, b], [-low, a], [-low, b]))
                            ranked[i], ranked[j] = (low, high) if i & block else (high, low)
            add([-ranked[k]])
            if exact:
                add([ranked[k - 1]])

    def compatible(mask, demand):
        slack = mask.bit_count() - demand
        left, right = mask << 1, mask >> 1
        if slack < 0:
            return 0
        if slack == 0:
            return ~(left | mask | right)
        if slack == 1:
            return ~((left & mask) | (left & right) | (mask & right))
        if slack == 2:
            return ~(left & mask & right)
        return -1

    domains = [{} for _ in members]
    seen = bytearray(len(members))
    for start in range(len(members)):
        if seen[start]:
            continue
        seen[start] = 1
        component = [start]
        for v in component:
            for u in rows[v]:
                if not seen[u]:
                    seen[u] = 1
                    component.append(u)
        root = max(component, key=lambda v: (degrees[v] + sizes[v], sizes[v] == 1, -v))
        delta = max(degrees[v] for v in component)
        order = sum(sizes[v] for v in component)
        top = min(span, 2 * (order - 1), order - 1 + 2 * delta, delta * (delta + 2))
        full, lower = (1 << (top + 1)) - 1, degrees[root] + sizes[root]
        palette = {}
        for v in component:
            size = sizes[v]
            base = (1 << (top // 2 + 1)) - 1 if v == root and size == 1 else full
            # At equality, the chosen labels form a block at an endpoint.
            if degrees[v] and top == degrees[v] + size:
                low = (1 << size) - 1
                base &= low if v == root else low | (low << (top + 1 - size))
            allowed = base & compatible(full, degrees[v])
            palette[v] = allowed if allowed.bit_count() >= size else base

        for _ in range(8):
            updated = palette.copy()
            for v in component:
                demands, union, reserved = {}, 0, 0
                for u in rows[v]:
                    mask = palette[u]
                    demands[mask] = demands.get(mask, 0) + sizes[u]
                    union |= mask
                updated[v] &= compatible(union, degrees[v])
                for mask, demand in demands.items():
                    updated[v] &= compatible(mask, demand)
                    if mask.bit_count() == demand:
                        reserved |= mask
                if reserved:
                    for u in rows[v]:
                        mask = palette[u]
                        if mask.bit_count() != demands[mask]:
                            updated[u] &= ~reserved
            for v in component:
                if updated[v].bit_count() < sizes[v]:
                    updated[v] = palette[v]
            if updated == palette:
                break
            palette = updated

        colors = {}
        for v, mask in palette.items():
            while mask:
                bit = mask & -mask
                c, x = bit.bit_length() - 1, fresh()
                domains[v][c] = x
                colors.setdefault(c, []).append(x)
                mask ^= bit
            cardinality(list(domains[v].values()), sizes[v], exact=True)
        if not delta:
            continue

        used = {c: either(lits) for c, lits in colors.items()}
        if 0 in used:
            add([used[0]])
        for c, x in used.items():
            if c:
                add([-x] + [used[b] for b in (c - 2, c - 1) if b in used])
        suffix = [0] * (top + 2)
        for c in range(top, -1, -1):
            suffix[c] = either((used.get(c, 0), suffix[c + 1]))
        if lower <= top and suffix[lower]:
            add([suffix[lower]])
        domain, size = domains[root], sizes[root]
        if lower < top:
            for c, x in domain.items():
                if size <= c <= lower:
                    add([-x] + ([suffix[lower + 1]] if suffix[lower + 1] else []))

        # Orient the root labels by reflection about the actual maximum.
        if size == 1:
            neighbor = min(rows[root], key=lambda u: len(domains[u]) - sizes[u])
            items = iter(domains[neighbor].items())
            item, below = next(items, None), 0
            for c, x in domain.items():
                if c:
                    while item is not None and item[0] < c:
                        below = either((below, item[1]))
                        item = next(items, None)
                    add([-x] + [y for y in (suffix[2 * c],) if y])
                    add([-x] + [y for y in (suffix[2 * c + 1], below) if y])
        else:
            prefix, below = [], 0
            for c in range(top + 1):
                below = either((below, domain.get(c, 0)))
                prefix.append(below)
            for bound in range(min(top, max(lower, top - 2)), top + 1):
                for c, x in domain.items():
                    if bound // 2 < c <= bound:
                        add([-x] + [y for y in (prefix[bound - c], suffix[bound + 1]) if y])

    packed, loose = bytearray(len(members)), set()
    for v, row in enumerate(rows):
        if len(row) < 2:
            continue
        colors = {}
        for u in row:
            for c, x in domains[u].items():
                colors.setdefault(c, []).append(x)
        slack = len(colors) - degrees[v]
        closed_slack = slack + sum(c not in colors for c in domains[v]) - sizes[v]
        closed = 0 <= closed_slack < slack
        if closed:
            slack = closed_slack
        tight = 0 <= slack <= 4
        if len(row) < 6 and not tight:
            loose.update(combinations(row, 2))
            continue
        packed[v] = 1
        used = {c: occupied(lits) for c, lits in colors.items()}
        for c, x in domains[v].items():
            clauses.extend([-x, -used[b]] for b in (c - 1, c, c + 1) if b in used)
        if not tight:
            continue
        if closed:
            for c, x in domains[v].items():
                used[c] = either((used.get(c, 0), x))
        cardinality([-x for x in used.values()], slack)
        if sizes[v] == 1:
            offsets = (-1, 1) if closed else (-1, 0, 1)
            fixed = {c: x for c, x in domains[v].items()
                     if sum(c + d in used for d in offsets) == slack}
            if fixed:
                other = either(x for c, x in domains[v].items() if c not in fixed)
                for c, y in used.items():
                    blocked = [fixed[c + d] for d in offsets if c + d in fixed]
                    if len(blocked) < len(fixed):
                        add(([other] if other else []) + blocked + [y])

    for u, row in enumerate(rows):
        for v in row:
            if v > u:
                loose.discard((u, v))
                if not (packed[u] or packed[v]):
                    for c, x in domains[u].items():
                        clauses.extend([-x, -domains[v][b]] for b in (c - 1, c, c + 1)
                                       if b in domains[v])
    centers = [{v for v in row if packed[v]} for row in rows]
    for u, v in sorted(loose):
        if centers[u].isdisjoint(centers[v]):
            clauses.extend([-x, -domains[v][c]] for c, x in domains[u].items() if c in domains[v])
    return nvars, clauses, {"groups": [(g, list(d.items())) for g, d in zip(members, domains)]}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    selected = {lit for lit in model_lits if lit > 0}
    labeling = [0] * instance["n"]
    for vertices, domain in meta["groups"]:
        chosen = (c for c, x in domain if x in selected)
        for v in vertices:
            labeling[v] = next(chosen)
    return {"labeling": labeling}
