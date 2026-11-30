"""SAT encoder for covering_const_wt (graph-constrained constant-weight codes).

Variables: x[c][i] = bit i of codeword c (variable 2 + c*N + i; variable 1 is TRUE).
Constraints:
  * exactly w ones per codeword (bidirectional sequential counter),
  * forbidden coordinate pairs (binary clauses; a pair [i, i] forces bit i to 0),
  * distance: for constant weight w, dist >= d_min  <=>  overlap <= t = w - ceil(d_min/2).
    Encoded either as "every allowed (t+1)-subset of coordinates lies in at most one
    codeword" or as a per-codeword-pair overlap counter, whichever is smaller.
Sound symmetry breaking (lexicographically maximal matrix in the symmetry orbit):
  * codewords are interchangeable -> rows lexicographically decreasing (strict when
    d_min >= 1, because codewords are then pairwise distinct),
  * coordinates i, j whose transposition is an automorphism of the forbid graph (twins)
    are interchangeable -> columns inside a twin class lexicographically non-increasing.
Implied constraints (true in every solution): Johnson-style counting bounds on the
number of codewords through each coordinate (upper, and lower via total weight M*w).
"""
from itertools import combinations
from math import comb


class _Cnf:
    def __init__(self):
        self.nv = 1            # variable 1 is the constant TRUE
        self.cl = [[1]]

    def new(self):
        self.nv += 1
        return self.nv

    def add(self, *lits):
        out = []
        for l in lits:
            if l == 1:         # clause satisfied by the constant
                return
            if l != -1:        # drop the false constant
                out.append(l)
        self.cl.append(out or [-1])

    def card(self, lits, lo, hi):
        """lo <= sum(lits) <= hi; s[i][j] <=> at least j of the first i literals."""
        n = len(lits)
        if lo <= 0 and hi >= n:
            return
        m = min(n, max(lo, hi + 1))

        def g(dd, j):
            return 1 if j <= 0 else dd.get(j, -1)

        prev = {}
        for i, x in enumerate(lits, 1):
            cur = {}
            for j in range(1, min(i, m) + 1):
                cur[j] = self.new()
            for j, s in cur.items():
                a, b = g(prev, j), g(prev, j - 1)
                self.add(-a, s)
                self.add(-x, -b, s)
                self.add(-s, a, x)
                self.add(-s, b)
            prev = cur
        if lo > 0:
            self.add(g(prev, lo))
        if hi < n:
            self.add(-g(prev, hi + 1))

    def lex_ge(self, A, B, strict):
        """A >=lex B (index 0 most significant); e <=> prefixes equal so far."""
        e, n = 1, len(A)
        for k in range(n):
            a, b = A[k], B[k]
            self.add(-e, a, -b)
            if k == n - 1:
                if strict:
                    self.add(-e, a)
                    self.add(-e, -b)
                break
            f = self.new()
            self.add(-e, a, f)       # equal prefix and a == 0 (so b == 0) -> still equal
            self.add(-e, -b, f)      # equal prefix and b == 1 (so a == 1) -> still equal
            self.add(-f, e)
            self.add(-f, -a, b)
            e = f


def encode(instance):
    N = max(0, int(instance.get("N", 0)))
    w = int(instance.get("w", 0))
    d = int(instance.get("d_min", 0))
    M = int(instance.get("M", 0))
    meta = {"N": N, "M": max(M, 0), "base": 2}
    if M < 0:
        return 1, [[1], [-1]], meta
    if M == 0:
        return 1, [[1]], meta
    dist = d >= 1 and M >= 2          # a distance constraint actually exists
    t = w - (d + 1) // 2              # maximum allowed overlap of two codewords
    if w < 0 or w > N or (dist and t < 0):
        return 1, [[1], [-1]], meta

    adj = [set() for _ in range(N)]
    for p in instance.get("forbid_pairs") or []:
        i, j = int(p[0]), int(p[1])
        if 0 <= i < N and 0 <= j < N:
            adj[i].add(j)
            adj[j].add(i)

    S = _Cnf()
    x = [[S.new() for _ in range(N)] for _ in range(M)]
    cols = [[row[i] for row in x] for i in range(N)]

    # --- weight and forbidden pairs -------------------------------------------------
    for row in x:
        for i in range(N):
            for j in sorted(adj[i]):
                if j == i:
                    S.add(-row[i])
                elif i < j:
                    S.add(-row[i], -row[j])
        S.card(row, w, w)

    # --- symmetry breaking ----------------------------------------------------------
    for a in range(M - 1):
        S.lex_ge(x[a], x[a + 1], dist)
    classes = []                      # twin classes of the forbid graph
    for i in range(N):
        for cl in classes:
            r = cl[0]
            if (r in adj[r]) == (i in adj[i]) and adj[r] - {r, i} == adj[i] - {r, i}:
                cl.append(i)
                break
        else:
            classes.append([i])
    for cl in classes:
        for j, k in zip(cl, cl[1:]):
            S.lex_ge(cols[j], cols[k], False)

    # --- minimum distance (t == w-1 is plain distinctness = strict row order) --------
    if dist and t < w - 1:
        pairs = M * (M - 1) // 2
        subs = None
        if comb(N, t + 1) <= 300000:
            subs = [s for s in combinations(range(N), t + 1)
                    if all(v not in adj[u] for u in s for v in s)]
            lim = 2 * pairs * N * (2 if t <= 1 else 1)
            if t > 0 and len(subs) * M > lim:
                subs = None
        if subs is not None:
            # every allowed (t+1)-subset is contained in at most one codeword
            pairwise = len(subs) * pairs <= 300000
            for s in subs:
                qs = []
                for row in x:
                    if t == 0:
                        qs.append(row[s[0]])
                        continue
                    q = S.new()
                    qs.append(q)
                    S.add(q, *[-row[i] for i in s])
                    for i in s:
                        S.add(-q, row[i])
                if pairwise:
                    for u, v in combinations(qs, 2):
                        S.add(-u, -v)
                else:
                    S.card(qs, 0, 1)
        else:
            # per pair of codewords: at most t common ones
            for a in range(M):
                for b in range(a + 1, M):
                    ys = []
                    for i in range(N):
                        if i in adj[i]:
                            continue
                        y = S.new()
                        ys.append(y)
                        S.add(y, -x[a][i], -x[b][i])
                        S.add(-y, x[a][i])
                        S.add(-y, x[b][i])
                    S.card(ys, 0, t)

    # --- implied Johnson-style column bounds ----------------------------------------
    if dist:
        # U = max number of codewords through any fixed 2 coordinates (when t >= 1):
        # U(t+1) = 1 and U(s) = floor((N-s) * U(s+1) / (w-s)).
        U = 1
        for s in range(t, 1, -1):
            U = (N - s) * U // (w - s)
        free = [j for j in range(N) if j not in adj[j]]
        ub = []
        for i in range(N):
            if i in adj[i]:
                ub.append(0)
            elif t == 0:
                ub.append(1)
            else:
                avail = sum(1 for j in free if j != i and j not in adj[i])
                ub.append(min(M, avail * U // (w - 1)))
        tot = sum(ub)
        for i in range(N):
            # total number of ones is exactly M*w, so column i needs the remainder
            S.card(cols[i], max(0, M * w - (tot - ub[i])), ub[i])

    return S.nv, S.cl, meta


def decode(model_lits, instance, meta):
    N = int(meta.get("N", instance.get("N", 0)))
    M = int(meta.get("M", instance.get("M", 0)))
    base = int(meta.get("base", 2))
    pos = set(l for l in model_lits if l > 0)
    words = [[1 if base + c * N + i in pos else 0 for i in range(N)]
             for c in range(max(M, 0))]
    return {"codewords": words}
