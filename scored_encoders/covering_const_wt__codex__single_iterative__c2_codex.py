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

    def top(self, xs, limit, direction):
        def compare(a, b, keep_low):
            high = self.fresh()
            if direction >= 0:
                self.clauses.extend(([-a, high], [-b, high]))
            if direction <= 0:
                self.clauses.append([a, b, -high])
            if not keep_low:
                return [high]
            low = self.fresh()
            if direction >= 0:
                self.clauses.append([-a, -b, low])
            if direction <= 0:
                self.clauses.extend(([a, -low], [b, -low]))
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
            if 2 * k < len(xs):
                self.clauses.append([-self.top(xs, k + 1, 1)[-1]])
            else:
                self.clauses.append([self.top([-x for x in xs], len(xs) - k, -1)[-1]])

    def exactly(self, xs, k):
        if 2 * k > len(xs):
            xs, k = [-x for x in xs], len(xs) - k
        if k <= 1:
            self.at_most(xs, k)
            if k:
                self.clauses.append(list(xs))
        else:
            out = self.top(xs, k + 1, 0)
            self.clauses.extend(([out[k - 1]], [-out[k]]))

    def lex(self, xs, ys, strict=False):
        prefix = []
        for a, b in zip(xs[:-1], ys[:-1]):
            q = self.fresh()
            self.clauses.extend((prefix + [a, -b], prefix + [a, q], prefix + [-b, q]))
            prefix = [-q]
        if strict:
            self.clauses.extend((prefix + [xs[-1]], prefix + [-ys[-1]]))
        else:
            self.clauses.append(prefix + [xs[-1], -ys[-1]])

    def intersections(self, terms, k):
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


def _cap(available, weight, overlap, rows):
    if overlap == 0:
        return 1
    gap = (weight - 1) ** 2 - available * (overlap - 1)
    limit = min(rows, available * (weight - overlap) // gap) if gap > 0 else rows
    bound = 1
    for j in range(overlap, 0, -1):
        bound = bound * (available - j + 1) // (weight - j)
        if bound >= limit:
            return limit
    return bound


def _columns(f, rows, t, b, degrees, flip):
    n, m = len(degrees), len(rows)
    total, budget = m * t, comb(m, 2) * b

    def cost(a):
        q, r = divmod(total - a, n - 1)
        return comb(a, 2) + (n - 1) * comb(q, 2) + r * q

    lo, hi = 0, m
    if cost(total // n) <= budget:
        lo = next(a for a in range(m + 1) if cost(a) <= budget)
        hi = next(a for a in range(m, -1, -1) if cost(a) <= budget)
    bounds = []
    for degree in degrees:
        available = n - 1 - degree
        upper = _cap(n - 1 if flip else available, t, b, m)
        zeros = _cap(available if flip else n - 1, n - t, n - 2 * t + b, m)
        bounds.append((max(lo, m - zeros), min(hi, upper)))
    lower_sum, upper_sum = map(sum, zip(*bounds))
    for col, (lower, upper) in zip(zip(*rows), bounds):
        if lower_sum <= total <= upper_sum:
            lower, upper = max(lower, total - upper_sum + upper), min(upper, total - lower_sum + lower)
        if lower == upper:
            f.exactly(col, lower)
        else:
            f.at_most(col, upper)
            f.at_most([-x for x in col], m - lower)


def _pack(f, rows, n, t, b, edges, flip):
    k, m = b + 1, len(rows)
    if k > 3:
        return False
    count = comb(n, k) - (len(edges) if k == 2 and not flip else 0)
    required = m * comb(t, k)
    factor = 2 if count <= 2 * required else 1
    if m * count * (k + 4) > factor * comb(m, 2) * n * (2 * b + 1):
        return False
    subsets = [s for s in combinations(range(n), k)
               if flip or all(p not in edges for p in combinations(s, 2))]
    tight = len(subsets) == required
    for subset in subsets:
        flags = [f.fresh() for _ in rows]
        for row, flag in zip(rows, flags):
            f.clauses.append([-row[i] for i in subset] + [flag])
            if tight:
                f.clauses.extend([-flag, row[i]] for i in subset)
        f.amo(flags)
        if tight:
            f.clauses.append(flags)
    return True


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    N, w, M, d = (instance[k] for k in ("N", "w", "M", "d_min"))
    if M < 0 or not 0 <= w <= N:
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
    coords = [i for i in range(N) if i not in loops]
    live = sum(1 << i for i in coords)
    while len(coords) >= w:
        kept = [c for c in coords if (adj[c] & live).bit_count() <= len(coords) - w]
        if len(kept) == len(coords):
            break
        coords, live = kept, sum(1 << c for c in kept)
    n = len(coords)
    if n < w:
        f = _CNF(N)
        f.exactly(list(range(1, N + 1)), w)
        f.clauses.extend([-(c + 1)] for c in range(N) if not (live >> c) & 1)
        return f.nvars, f.clauses, {}
    flip = 2 * w > n
    t = n - w if flip else w
    delta = max(1, (d + 1) // 2)
    b = t - delta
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
    sign = 1 if flip else -1
    for row in rows:
        f.exactly(row, t)
        f.clauses.extend([sign * row[i], sign * row[j]] for i, j in ordered_edges)
    prefix = n - 2 * delta + 1
    for left, right in zip(rows, rows[1:]):
        f.lex(left[:prefix], right[:prefix], strict=True)
    fixed = {}
    for g in groups:
        size = len(g)
        lo, hi = max(0, t - n + size), min(t, size)
        if size > 1 and (adj[g[0]] >> g[1]) & 1:
            lo, hi = (max(lo, size - 1), hi) if flip else (lo, min(hi, 1))
        fixed.update((pos[c], int(j < lo)) for j, c in enumerate(g) if j < lo or j >= hi)
        for a, c in zip(g, g[1:]):
            f.lex([row[pos[a]] for row in rows], [row[pos[c]] for row in rows])
    f.clauses.extend([rows[0][i] if bit else -rows[0][i]] for i, bit in fixed.items())
    if M > 1 and not edges:
        f.clauses.extend([-x] for x in rows[1][b:t])
        f.clauses.extend([x] for x in rows[1][t:t + delta])

    meta = {"coords": coords, "flip": flip}
    if M == 1:
        return f.nvars, f.clauses, meta
    _columns(f, rows, t, b, [(adj[c] & live).bit_count() for c in coords], flip)
    if b == 0 or b == t - 1 or _pack(f, rows, n, t, b, edges, flip):
        return f.nvars, f.clauses, meta
    for r, left in enumerate(rows[:-1]):
        indices = range(n) if r else [i for i in range(n) if fixed.get(i) != 0]
        for right in rows[r + 1:]:
            if 4 < b and delta <= min(b, len(indices)):
                differences = []
                for i in indices:
                    x = -right[i]
                    if r or i not in fixed:
                        flag = f.fresh()
                        f.clauses.extend(([-flag, left[i]], [-flag, x]))
                        x = flag
                    differences.append(x)
                f.clauses.append([f.top(differences, delta, -1)[-1]])
            else:
                terms = [[-left[i], -right[i]] if r or i not in fixed else [-right[i]] for i in indices]
                f.intersections(terms, b)
    return f.nvars, f.clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    coords, flip = meta["coords"], meta["flip"]
    positive = {x for x in model_lits if x > 0}
    words = [[0] * instance["N"] for _ in range(instance["M"])]
    for r, word in enumerate(words):
        for j, c in enumerate(coords, 1):
            word[c] = int(((r * len(coords) + j) in positive) != flip)
    return {"codewords": words}
