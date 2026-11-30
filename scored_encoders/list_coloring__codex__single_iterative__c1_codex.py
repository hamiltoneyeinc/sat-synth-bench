from __future__ import annotations

from math import isqrt


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = instance["n"]
    if n == 0:
        return 0, [], {"literals": [0]}

    rows = [dict.fromkeys(colors) for colors in instance["lists"]]
    sizes = [len(row) for row in rows]
    if instance["palette"] <= 0 or 0 in sizes:
        return 1, [[1], [-1]], {"literals": [0]}

    clauses = []
    add = clauses.append
    nvars = 0

    def at_most_one(xs: list[int]) -> None:
        nonlocal nvars
        size = len(xs)
        if size <= 6:
            for i, x in enumerate(xs):
                for y in xs[i + 1:]:
                    add([-x, -y])
        elif size <= 15:
            first = nvars + 1
            nvars += size - 1
            add([-xs[0], first])
            for i in range(1, size - 1):
                current = first + i
                previous = current - 1
                x = xs[i]
                add([-x, current])
                add([-previous, current])
                add([-x, -previous])
            add([-xs[-1], -nvars])
        else:
            width = isqrt(size - 1) + 1
            height = (size + width - 1) // width
            row_vars = list(range(nvars + 1, nvars + height + 1))
            nvars += height
            col_vars = list(range(nvars + 1, nvars + width + 1))
            nvars += width
            for i, x in enumerate(xs):
                r, c = divmod(i, width)
                add([-x, row_vars[r]])
                add([-x, col_vars[c]])
            at_most_one(row_vars)
            at_most_one(col_vars)

    # Choice IDs identify vertex-color pairs even when two choices share
    # one SAT variable with opposite polarities.
    literals = [0]
    owner = [-1]
    for v, row in enumerate(rows):
        size = sizes[v]
        for choice, color in enumerate(row, len(literals)):
            row[color] = choice
        owner.extend([v] * size)
        if size == 2:
            nvars += 1
            literals.extend((nvars, -nvars))
        else:
            xs = list(range(nvars + 1, nvars + size + 1))
            nvars += size
            literals.extend(xs)
            add(xs)
            at_most_one(xs)

    # Find the connected components of each color's conflict graph while
    # emitting the edge clauses. Roots store negative component sizes.
    parent = [-1] * len(literals)
    neighbor = [-1] * len(literals)
    impact = [0] * n

    def find(x: int) -> int:
        while parent[x] >= 0:
            p = parent[x]
            if parent[p] >= 0:
                parent[x] = parent[p]
            x = p
        return x

    for u, v in instance["edges"]:
        if sizes[u] > sizes[v]:
            u, v = v, u
        before = len(clauses)
        lookup = rows[v].get
        for color, x in rows[u].items():
            y = lookup(color)
            if y is None:
                continue
            add([-literals[x], -literals[y]])

            r, s = find(x), find(y)
            if r != s:
                if parent[r] > parent[s]:
                    r, s = s, r
                parent[r] += parent[s]
                parent[s] = r

            vx, vy = neighbor[x], neighbor[y]
            if vx < 0 or sizes[v] < sizes[vx]:
                neighbor[x] = v
            if vy < 0 or sizes[u] < sizes[vy]:
                neighbor[y] = u

        count = len(clauses) - before
        impact[u] += count
        impact[v] += count

    components = {}
    order = sorted(range(n), key=lambda v: (sizes[v], -impact[v], v))
    for v in order:
        fixed_free_color = sizes[v] == 1
        for x in rows[v].values():
            if parent[x] != -1:
                components.setdefault(find(x), []).append(x)
            elif not fixed_free_color:
                # This color can be assigned independently of every neighbor.
                add([literals[x]])
                fixed_free_color = True

    # Components with identical vertex support can exchange their choices.
    # Each spans the same induced edges and has no same-color conflict
    # outside its support. These permutations preserve every row constraint.
    groups = {}
    for column in components.values():
        support = tuple(owner[x] for x in column)
        groups.setdefault(support, []).append(column)

    for support, columns in groups.items():
        width = len(columns)
        if width < 2:
            continue

        # Use an adjacent pair first, then continue in vertex priority order.
        first_vertex = support[0]
        second_vertex = neighbor[columns[0][0]]
        second = support.index(second_vertex, 1)
        limit = min(len(support), max(16, 2 * width))
        positions = list(range(limit))
        if second < limit:
            positions.remove(second)
        else:
            positions.pop()
        positions.insert(1, second)

        # Ordering columns by first use fixes the first choice when the
        # vertex's entire domain lies in the group. An adjacent vertex with
        # the same domain then uses the second column.
        fixed = 0
        if sizes[first_vertex] == width:
            add([literals[columns[0][0]]])
            fixed = 1
            if sizes[second_vertex] == width:
                add([literals[columns[1][second]]])
                fixed = 2

        for rank, column in enumerate(columns):
            for pos in positions[fixed:rank]:
                add([-literals[column[pos]]])
            if rank <= fixed or rank >= limit:
                continue

            previous = columns[rank - 1]
            earlier = [literals[previous[positions[rank - 1]]]]
            for i in range(rank, limit):
                pos = positions[i]
                add([-literals[column[pos]], *earlier])
                if i + 1 == limit:
                    break
                earlier.append(literals[previous[pos]])
                if len(earlier) == 4:
                    # A true summary must have an earlier occurrence as a
                    # witness. This direction suffices for first-use ordering.
                    nvars += 1
                    add([-nvars, *earlier])
                    earlier = [nvars]

    return nvars, clauses, {"literals": literals}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    true_literals = set(model_lits)
    literals = meta["literals"]
    coloring = []
    offset = 1
    for allowed in instance["lists"]:
        colors = dict.fromkeys(allowed)
        coloring.append(next(
            color
            for choice, color in enumerate(colors, offset)
            if literals[choice] in true_literals
        ))
        offset += len(colors)
    return {"coloring": coloring}
