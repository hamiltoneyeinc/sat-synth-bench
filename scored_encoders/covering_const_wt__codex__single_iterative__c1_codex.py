from itertools import combinations
from math import comb, isqrt


class _CNF:
    def __init__(self, nvars):
        self.nvars = nvars
        self.clauses = []

    def fresh(self):
        self.nvars += 1
        return self.nvars

    def amo(self, xs):
        n = len(xs)
        if n <= 5:
            self.clauses.extend([-a, -b] for a, b in combinations(xs, 2))
        elif n < 24:
            previous = xs[0]
            for x in xs[1:-1]:
                y = self.fresh()
                self.clauses.extend(([-previous, -x], [-previous, y], [-x, y]))
                previous = y
            self.clauses.append([-previous, -xs[-1]])
        else:
            width = isqrt(n - 1) + 1
            rows = [self.fresh() for _ in range((n + width - 1) // width)]
            cols = [self.fresh() for _ in range(width)]
            for i, x in enumerate(xs):
                self.clauses.extend(([-x, rows[i // width]], [-x, cols[i % width]]))
            self.amo(rows)
            self.amo(cols)

    def top(self, xs, limit, reverse):
        clauses = self.clauses

        def compare(a, b, keep_low):
            high = self.fresh()
            clauses.extend(([-a, high], [-b, high]))
            if reverse:
                clauses.append([a, b, -high])
            if not keep_low:
                return [high]
            low = self.fresh()
            clauses.append([-a, -b, low])
            if reverse:
                clauses.extend(([a, -low], [b, -low]))
            return [high, low]

        def merge(a, b, k):
            if not a or not b:
                return (a or b)[:k]
            k = min(k, len(a) + len(b))
            if k == 1 or len(a) == len(b) == 1:
                return compare(a[0], b[0], k == 2)
            even = merge(a[::2], b[::2], k // 2 + 1)
            odd = merge(a[1::2], b[1::2], k // 2)
            out = [even[0]]
            for i in range(1, k, 2):
                j = i // 2
                if j == len(odd):
                    out.append(even[j + 1])
                elif j + 1 == len(even):
                    out.append(odd[j])
                else:
                    out.extend(compare(odd[j], even[j + 1], i + 1 < k))
            return out

        def sort(values):
            if len(values) < 2:
                return values
            mid = len(values) // 2
            return merge(sort(values[:mid]), sort(values[mid:]), limit)

        return sort(xs)

    def at_most(self, xs, k):
        if k == 0:
            self.clauses.extend([-x] for x in xs)
        elif k == 1:
            self.amo(xs)
        elif k < len(xs):
            if 2 * k > len(xs):
                out = self.top([-x for x in xs], len(xs) - k, True)
                self.clauses.append([out[-1]])
            else:
                self.clauses.append([-self.top(xs, k + 1, False)[-1]])

    def exactly(self, xs, k):
        if 2 * k > len(xs):
            xs, k = [-x for x in xs], len(xs) - k
        if k <= 1:
            self.at_most(xs, k)
            if k:
                self.clauses.append(list(xs))
        else:
            out = self.top(xs, k + 1, True)
            self.clauses.extend(([out[k - 1]], [-out[k]]))

    def lex(self, xs, ys, strict=False):
        prefix = []
        for a, b in zip(xs[:-1], ys[:-1]):
            q = self.fresh()
            self.clauses.extend((prefix + [a, -b], prefix + [a, q], prefix + [-b, q]))
            prefix = [-q]
        a, b = xs[-1], ys[-1]
        if strict:
            self.clauses.extend((prefix + [a], prefix + [-b]))
        else:
            self.clauses.append(prefix + [a, -b])

    def intersections(self, terms, k):
        # Each term contains the negations of the inputs to one AND.
        n = len(terms)
        if n <= k:
            return
        if k > 4:
            xs = []
            for term in terms:
                if len(term) == 1:
                    xs.append(-term[0])
                else:
                    x = self.fresh()
                    self.clauses.append(term + [x])
                    xs.append(x)
            self.at_most(xs, k)
            return
        previous = {}
        for i, term in enumerate(terms, 1):
            if k in previous:
                self.clauses.append(term + [-previous[k]])
            current = {}
            for j in range(max(1, k + 1 - n + i), min(i, k) + 1):
                v = current[j] = self.fresh()
                if j in previous:
                    self.clauses.append([-previous[j], v])
                if j == 1:
                    self.clauses.append(term + [v])
                elif j - 1 in previous:
                    self.clauses.append(term + [-previous[j - 1], v])
            previous = current


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    N, w, M, d = (instance[k] for k in ("N", "w", "M", "d_min"))
    if N < 0 or M < 0 or not 0 <= w <= N:
        return 1, [[1], [-1]], {}
    if M == 0:
        return 0, [], {"coords": [], "flip": False}

    pairs = instance.get("forbid_pairs", ())
    loops = {a for a, b in pairs if a == b}
    edges = sorted({(min(a, b), max(a, b)) for a, b in pairs if a != b})
    adj = [0] * N
    for a, b in edges:
        adj[a] |= 1 << b
        adj[b] |= 1 << a

    # A selected vertex needs at least w - 1 surviving nonneighbors.
    coords = [i for i in range(N) if i not in loops]
    live = sum(1 << i for i in coords)
    while len(coords) >= w:
        slack = len(coords) - w
        kept = [i for i in coords if (adj[i] & live).bit_count() <= slack]
        if len(kept) == len(coords):
            break
        coords = kept
        live = sum(1 << i for i in coords)
    n = len(coords)
    if n < w:
        f = _CNF(N)
        f.exactly(list(range(1, N + 1)), w)
        f.clauses.extend([-(i + 1)] for i in range(N) if not (live >> i) & 1)
        return f.nvars, f.clauses, {}

    flip = 2 * w > n
    t = n - w if flip else w
    b = t - max(1, (d + 1) // 2)
    if M > 1 and b < 0:
        return 1, [[1], [-1]], {}

    opened, closed = {}, {}
    for c in coords:
        nb = adj[c] & live
        opened.setdefault(nb, []).append(c)
        closed.setdefault(nb | (1 << c), []).append(c)
    groups = [g for g in closed.values() if len(g) > 1]
    used = {c for g in groups for c in g}
    groups.extend(g for g in opened.values() if g[0] not in used)
    groups.sort(key=lambda g: (-len(g), g[0]))
    coords = [c for g in groups for c in g]
    pos = {c: i for i, c in enumerate(coords)}
    edges = {tuple(sorted((pos[a], pos[c]))) for a, c in edges if a in pos and c in pos}
    ordered_edges = sorted(edges)

    f = _CNF(M * n)
    rows = [list(range(r * n + 1, (r + 1) * n + 1)) for r in range(M)]
    for row in rows:
        f.exactly(row, t)
        sign = 1 if flip else -1
        f.clauses.extend([sign * row[i], sign * row[j]] for i, j in ordered_edges)

    # A row-major lexicographic maximum satisfies both adjacency orders.
    for left, right in zip(rows, rows[1:]):
        f.lex(left[:-1], right[:-1], strict=True)
    fixed = {}
    for g in groups:
        size = len(g)
        lo, hi = max(0, t - n + size), min(t, size)
        if size > 1 and (adj[g[0]] >> g[1]) & 1:
            if flip:
                lo = max(lo, size - 1)
            else:
                hi = min(hi, 1)
        for j, c in enumerate(g):
            if j < lo or j >= hi:
                fixed[pos[c]] = int(j < lo)
        for a, c in zip(g, g[1:]):
            f.lex([row[pos[a]] for row in rows], [row[pos[c]] for row in rows])
    f.clauses.extend([rows[0][i] if bit else -rows[0][i]] for i, bit in fixed.items())

    meta = {"coords": coords, "flip": flip}
    if M == 1 or (b > 0 and b == t - 1):
        return f.nvars, f.clauses, meta

    # The rows through one coordinate form a smaller packing on its remaining support.
    caps = []
    for c in coords:
        available = n - 1 if flip else n - 1 - (adj[c] & live).bit_count()
        cap = 1
        for j in range(b, 0, -1):
            cap = cap * (available - j + 1) // (t - j)
        gap = (t - 1) ** 2 - available * (b - 1)
        if b and gap > 0:
            cap = min(cap, available * (t - b) // gap)
        caps.append(min(M, cap))
    tight_columns = sum(caps) == M * t
    for i, cap in enumerate(caps):
        if tight_columns or cap < M:
            column = [row[i] for row in rows]
            if tight_columns:
                f.exactly(column, cap)
            else:
                f.at_most(column, cap)
    if b == 0:
        return f.nvars, f.clauses, meta

    k = b + 1
    subsets = None
    if k <= 3:
        count = comb(n, k)
        if k == 2 and not flip:
            count -= len(edges)
        if M * count * (k + 4) <= comb(M, 2) * n * (2 * b + 1):
            subsets = [s for s in combinations(range(n), k)
                       if flip or all(p not in edges for p in combinations(s, 2))]
    if subsets is not None:
        tight = len(subsets) == M * comb(t, k)
        for subset in subsets:
            flags = []
            for row in rows:
                flag = f.fresh()
                flags.append(flag)
                f.clauses.append([-row[i] for i in subset] + [flag])
                if tight:
                    f.clauses.extend([-flag, row[i]] for i in subset)
            f.amo(flags)
            if tight:
                f.clauses.append(flags)
    else:
        for r, left in enumerate(rows[:-1]):
            shared = range(n) if r else [i for i in range(n) if fixed.get(i) != 0]
            for right in rows[r + 1:]:
                terms = [[-left[i], -right[i]] if r or i not in fixed else [-right[i]]
                         for i in shared]
                f.intersections(terms, b)
    return f.nvars, f.clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    coords, flip = meta["coords"], meta["flip"]
    positive = {x for x in model_lits if x > 0}
    words = []
    for r in range(instance["M"]):
        word = [0] * instance["N"]
        offset = r * len(coords)
        for j, c in enumerate(coords, 1):
            word[c] = int(((offset + j) in positive) != flip)
        words.append(word)
    return {"codewords": words}
