from itertools import combinations
from math import comb, isqrt

class _CNF:
    def __init__(self, nvars):
        self.nvars, self.clauses = nvars, []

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
                aux = self.fresh()
                self.clauses.extend(([-previous, -x], [-previous, aux], [-x, aux]))
                previous = aux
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
                if j == len(odd) or j + 1 == len(even):
                    out.append(even[j + 1] if j == len(odd) else odd[j])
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
        n = len(xs)
        if k == 0:
            self.clauses.extend([-x] for x in xs)
        elif k == 1:
            self.amo(xs)
        elif k == n - 1:
            self.clauses.append([-x for x in xs])
        elif 2 * k < n:
            self.clauses.append([-self.top(xs, k + 1, 1)[-1]])
        elif k < n:
            self.clauses.append([self.top([-x for x in xs], n - k, -1)[-1]])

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
        a, b = xs[-1], ys[-1]
        self.clauses.extend((prefix + [a], prefix + [-b]) if strict else (prefix + [a, -b],))

    def distance(self, terms, b, delta):
        if b > 4:
            difference = delta <= min(b, len(terms))
            flags = []
            for term in terms:
                x = -term[-1]
                if len(term) == 2:
                    x = self.fresh()
                    if difference:
                        self.clauses.extend(([-term[0], x], [term[1], x]))
                    else:
                        self.clauses.append(term + [x])
                flags.append(x)
            self.at_most(flags, len(flags) - delta if difference else b)
            return
        previous = {}
        for i, term in enumerate(terms, 1):
            if b in previous:
                self.clauses.append(term + [-previous[b]])
            current = {}
            for j in range(max(1, b + 1 - len(terms) + i), min(i, b) + 1):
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
    # Each step counts incidences with one more common coordinate removed.
    for j in range(overlap, 0, -1):
        bound = bound * (available - j + 1) // (weight - j)
        if bound >= limit:
            return limit
    return bound

def _columns(f, rows, t, b, degrees, flip):
    n, m = len(degrees), len(rows)
    pairs, total = comb(m, 2), m * t
    budget = pairs * b

    def cost(a):
        q, r = divmod(total - a, n - 1)
        return comb(a, 2) + (n - 1) * comb(q, 2) + r * q

    q, r = divmod(total, n)
    lo = next((a for a in range(q + 1) if cost(a) <= budget), q + 1)
    hi = next((a for a in range(m, q, -1) if cost(a) <= budget), q)
    bounds = []
    for degree in degrees:
        available = n - 1 - degree
        upper = _cap(n - 1 if flip else available, t, b, m)
        zeros = _cap(available if flip else n - 1, n - t, n - 2 * t + b, m)
        bounds.append((max(lo, m - zeros), min(hi, upper)))
    lower_sum, upper_sum = map(sum, zip(*bounds))
    for col, (lower, upper) in zip(zip(*rows), bounds):
        lower, upper = (
            max(lower, min(m, total - upper_sum + upper)),
            min(upper, max(0, total - lower_sum + lower)),
        )
        if lower == upper:
            f.exactly(col, lower)
        else:
            f.at_most(col, upper)
            f.at_most([-x for x in col], m - lower)
    return (n * comb(q, 2) + r * q + pairs - 1) // pairs

def _pack(f, rows, n, t, b, edges, flip):
    k, m = b + 1, len(rows)
    if k > 3:
        return False
    required = m * comb(t, k)
    limit = comb(m, 2) * n * (2 * b + 1) // (m * (k + 4))
    cutoff = max(limit, min(2 * required, 2 * limit))
    if (flip or not edges) and comb(n, k) > cutoff:
        return False
    subsets = []
    for subset in combinations(range(n), k):
        if not flip and any(pair in edges for pair in combinations(subset, 2)):
            continue
        subsets.append(subset)
        if len(subsets) > cutoff:
            return False
    slack = len(subsets) - required
    cover = 0 <= slack <= min(8, len(subsets) // 16)
    missing = []
    for subset in subsets:
        flags = [f.fresh() for _ in rows]
        for row, flag in zip(rows, flags):
            f.clauses.append([-row[i] for i in subset] + [flag])
            if cover:
                f.clauses.extend([-flag, row[i]] for i in subset)
        f.amo(flags)
        if cover:
            tail = [f.fresh()] if slack else []
            f.clauses.append(flags + tail)
            missing.extend(tail)
    if missing:
        f.at_most(missing, slack)
    return True

def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    N, w, M, d = (instance[k] for k in ("N", "w", "M", "d_min"))
    if M < 0 or not 0 <= w <= N:
        return 1, [[1], [-1]], {}
    if M == 0:
        return 0, [], {"coords": [], "flip": False}
    pairs = instance.get("forbid_pairs", ())
    loops = {a for a, b in pairs if a == b}
    edges = {(min(a, b), max(a, b)) for a, b in pairs if a != b}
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
    cliques = [g for g in closed.values() if len(g) > 1]
    used = {c for g in cliques for c in g}
    groups = cliques + [g for g in opened.values() if g[0] not in used]
    groups.sort(key=lambda g: (-len(g), g[0]))
    coords = [c for g in groups for c in g]
    pos = {c: i for i, c in enumerate(coords)}
    edges = {tuple(sorted((pos[a], pos[c]))) for a, c in edges if a in pos and c in pos}
    f = _CNF(M * n)
    rows = [list(range(r * n + 1, (r + 1) * n + 1)) for r in range(M)]
    blocks = {pos[c]: g[0] for g in groups for c in g}
    cross = sorted((a, c) for a, c in edges if blocks[a] != blocks[c])
    sign = -1 if flip else 1
    for row in rows:
        f.exactly(row, t)
        f.clauses.extend([-sign * row[i], -sign * row[j]] for i, j in cross)
        for g in cliques:
            f.amo([sign * row[pos[c]] for c in g])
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
    meta = {"coords": coords, "flip": flip}
    if M == 1:
        return f.nvars, f.clauses, meta
    lower = _columns(f, rows, t, b, [(adj[c] & live).bit_count() for c in coords], flip)
    if not edges:
        f.clauses.extend([x] for x in rows[1][:min(b, lower)] + rows[1][t:t + delta])
        f.clauses.extend([-x] for x in rows[1][b:t])
    if b == 0 or b == t - 1 or _pack(f, rows, n, t, b, edges, flip):
        return f.nvars, f.clauses, meta
    for right in (() if edges else rows[2:]):
        f.at_most(right[:t], b)
    for r in range(0 if edges else 1, M - 1):
        left = rows[r]
        indices = range(n) if r else [i for i in range(n) if fixed.get(i) != 0]
        for right in rows[r + 1:]:
            terms = [[-left[i], -right[i]] if r or i not in fixed else [-right[i]] for i in indices]
            f.distance(terms, b, delta)
    return f.nvars, f.clauses, meta

def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positions = {c: j for j, c in enumerate(meta["coords"], 1)}
    n, flip = len(positions), meta["flip"]
    positive = {x for x in model_lits if x > 0}
    return {"codewords": [[int(((r * n + positions[c]) in positive) != flip) if c in positions else 0
                           for c in range(instance["N"])] for r in range(instance["M"])]}
