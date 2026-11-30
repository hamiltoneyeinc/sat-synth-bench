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
    buckets = {}
    for v, row in enumerate(adjacency):
        key = tuple(sorted(row)) if row else (-v - 1,)
        buckets.setdefault(key, []).append(v)
    members = [part for group in buckets.values()
               for part in ([group] if len(group) <= span + 1 else [[v] for v in group])]
    owner = [0] * n
    for g, vertices in enumerate(members):
        for v in vertices:
            owner[v] = g
    rows = [sorted({owner[u] for u in adjacency[g[0]]}) for g in members]
    sizes = [len(g) for g in members]
    degrees = [sum(sizes[u] for u in row) for row in rows]
    del adjacency, buckets

    nvars, clauses = 0, []
    add = clauses.append

    def fresh():
        nonlocal nvars
        nvars += 1
        return nvars

    def disjunction(lits):
        lits = [x for x in lits if x]
        if len(lits) < 2:
            return lits[0] if lits else 0
        used = fresh()
        clauses.extend([-x, used] for x in lits)
        add([-used] + lits)
        return used

    def amo(lits, summarize=False):
        size = len(lits)
        if size == 1:
            return lits[0]
        if size <= 6:
            clauses.extend([-a, -b] for a, b in combinations(lits, 2))
        else:
            width = isqrt(size - 1) + 1
            blocks = [fresh() for _ in range((size + width - 1) // width)]
            columns = [fresh() for _ in range(width)]
            for i, x in enumerate(lits):
                r, c = divmod(i, width)
                clauses.extend(([-x, blocks[r]], [-x, columns[c]]))
            amo(blocks)
            amo(columns)
            lits = blocks
        if summarize:
            used = fresh()
            clauses.extend([-x, used] for x in lits)
            return used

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
        else:
            cap = k + 1
            if cap <= size.bit_length() ** 2 // 4:
                ranked = totalizer(lits, cap, exact)
            else:
                width = 1 << (size - 1).bit_length()
                ranked = lits + [0] * (width - size)
                for level in range(1, width.bit_length()):
                    block = 1 << level
                    for shift in range(level - 1, -1, -1):
                        step = 1 << shift
                        for i in range(width):
                            j = i ^ step
                            if i >= j:
                                continue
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

    def compatible(palette, demand):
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
        seen[start] = 1
        component = [start]
        for v in component:
            for u in rows[v]:
                if not seen[u]:
                    seen[u] = 1
                    component.append(u)
        root = max(component, key=lambda v: (degrees[v], sizes[v] == 1, -v))
        degree = degrees[root]
        # Injective even labels and the greedy bound both cap the span.
        top = min(span, 2 * (sum(sizes[v] for v in component) - 1), degree * (degree + 2))
        full = (1 << (top + 1)) - 1
        palette = {}
        for v in component:
            base = (1 << (top // 2 + 1)) - 1 if v == root and sizes[v] == 1 else full
            mask = base & compatible(full, degrees[v])
            palette[v] = mask if mask.bit_count() >= sizes[v] else base

        # Every neighbor set has distinct labels, including labels fixed by quotas.
        for _ in range(6):
            updated = palette.copy()
            forced = {v: p if p.bit_count() == sizes[v] else 0 for v, p in palette.items()}
            allowed = {v: compatible(p, sizes[v]) for v, p in palette.items()}
            for v in component:
                union = occupied = 0
                for u in rows[v]:
                    updated[v] &= allowed[u]
                    union |= palette[u]
                    occupied |= forced[u]
                updated[v] &= compatible(union, degrees[v])
                if occupied:
                    for u in rows[v]:
                        updated[u] &= ~(occupied & ~forced[u])
            if updated == palette or any(p.bit_count() < sizes[v] for v, p in updated.items()):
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
        if not degree:
            continue
        used = {c: disjunction(lits) for c, lits in colors.items()}
        if 0 in used:
            add([used[0]])
        for c, x in used.items():
            if c:
                add([-x] + [used[b] for b in (c - 2, c - 1) if b in used])

        # Reflect about the actual maximum after compressing gaps.
        suffix = [0] * (top + 2)
        for c in range(top, -1, -1):
            suffix[c] = disjunction((used.get(c, 0), suffix[c + 1]))
        if degree < top and suffix[degree + 1]:
            add([suffix[degree + 1]])
        if sizes[root] == 1:
            neighbor = iter(domains[rows[root][0]].items())
            item, lower = next(neighbor, None), 0
            for c, x in domains[root].items():
                if c:
                    while item is not None and item[0] < c:
                        lower = disjunction((lower, item[1]))
                        item = next(neighbor, None)
                    add([-x] + [y for y in (suffix[2 * c],) if y])
                    add([-x] + [y for y in (suffix[2 * c + 1], lower) if y])
        else:
            low_colors, prefix = [], []
            ceiling = (top - sizes[root] + 1) // 2
            for c, x in domains[root].items():
                if c <= ceiling:
                    needed = 2 * c + sizes[root] - 1
                    if needed > degree + 1:
                        bound = prefix[-1:] + ([suffix[needed]] if suffix[needed] else [])
                        if bound:
                            add(bound)
                    low_colors.append(c)
                    prefix.append(disjunction((prefix[-1] if prefix else 0, x)))
                else:
                    i = bisect_right(low_colors, top - c)
                    add([-x] + prefix[i - 1:i])
            if prefix:
                add([prefix[-1]])

    packed, loose = bytearray(len(members)), set()
    for v, row in enumerate(rows):
        if len(row) < 2:
            continue
        colors = {}
        for u in row:
            for c, x in domains[u].items():
                colors.setdefault(c, []).append(x)
        slack = len(colors) - degrees[v]
        tight_count = 0 <= slack <= 4
        if len(row) < 6 and not tight_count:
            loose.update(combinations(row, 2))
            continue
        packed[v] = 1
        occupied = {}
        for c, lits in colors.items():
            used = occupied[c] = amo(lits, summarize=True)
            if tight_count and len(lits) > 1:
                add([-used] + lits)
        for c, x in domains[v].items():
            clauses.extend([-x, -occupied[b]] for b in (c - 1, c, c + 1) if b in occupied)
        if tight_count:
            cardinality([-x for x in occupied.values()], slack)
        if sizes[v] == 1 and 0 <= slack <= 3:
            tight = {c: x for c, x in domains[v].items()
                     if sum(b in colors for b in (c - 1, c, c + 1)) == slack}
            relaxed = disjunction(x for c, x in domains[v].items() if c not in tight) if tight else 0
            for c, y in occupied.items():
                blocked = [tight[b] for b in (c - 1, c, c + 1) if b in tight]
                if len(blocked) < len(tight):
                    add(([relaxed] if relaxed else []) + blocked + [y])

    for u, row in enumerate(rows):
        for v in row:
            if v <= u:
                continue
            loose.discard((u, v))
            if not (packed[u] or packed[v]):
                for c, x in domains[u].items():
                    clauses.extend([-x, -domains[v][b]] for b in (c - 1, c, c + 1)
                                   if b in domains[v])
            for a, b in ((u, v), (v, u)):
                target, demand = domains[b], sizes[b]
                if 2 <= len(target) <= min(12, demand + 4):
                    for c, x in domains[a].items():
                        support = [y for d, y in target.items() if abs(c - d) >= 2]
                        if len(support) < demand or (demand == 1 and len(support) <= min(2, len(target) - 2)):
                            add([-x] + support if demand == 1 else [-x])
                        elif demand > 1 and len(support) == demand < len(target):
                            clauses.extend([-x, y] for y in support)
    for u, v in sorted(loose):
        for c, x in domains[u].items():
            if c in domains[v]:
                add([-x, -domains[v][c]])

    return nvars, clauses, {"groups": [(g, list(d.items())) for g, d in zip(members, domains)]}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    selected = {lit for lit in model_lits if lit > 0}
    labeling = [0] * instance["n"]
    for vertices, domain in meta["groups"]:
        chosen = (c for c, x in domain if x in selected)
        for v in vertices:
            labeling[v] = next(chosen)
    return {"labeling": labeling}
