"""SAT encoder for graph-constrained constant-weight binary codes (covering_const_wt).

Variables: var 1 is a constant TRUE; x(r, i) = 2 + r*N + i  (codeword r, coordinate i).
Constraints:
  * exact weight w per codeword (two-sided sequential counter),
  * forbidden coordinate pairs (binary clauses),
  * pairwise overlap <= t = w - ceil(d_min/2)   (equal weights: dist = 2*(w - overlap)),
  * sound symmetry breaking: lex-min matrix under row permutations and swaps of
    twin coordinates (coordinates whose transposition is a graph automorphism),
  * implied Johnson-type column caps (redundant, never remove solutions).
"""
from itertools import combinations
from math import comb

INF = 10 ** 9


def _johnson(n, w, t):
    """Upper bound on the number of weight-w words of length n, pairwise overlap <= t."""
    if w < 0 or w > n:
        return 0
    if t < 0:
        return 1
    if w == 0:
        return INF
    return min(INF, n * _johnson(n - 1, w - 1, t - 1) // w)


def encode(instance):
    N = int(instance.get("N", 0))
    w = int(instance.get("w", 0))
    d = int(instance.get("d_min", 0))
    M = int(instance.get("M", 0))
    meta = {"N": max(N, 0), "M": max(M, 0)}
    if M <= 0:
        return 1, [[1]], meta
    if N < 0 or w < 0 or w > N:
        return 1, [[1], [-1]], meta
    # max allowed common ones between two codewords (no constraint if d <= 0)
    t = w - (d + 1) // 2 if d > 0 else w
    if M >= 2 and (t < 0 or t < 2 * w - N):  # d_min > 2*min(w, N-w): impossible
        return 1, [[1], [-1]], meta

    clauses = [[1]]
    nv = [1 + M * N]

    def new():
        nv[0] += 1
        return nv[0]

    def add(c):
        """Add a clause, simplifying the constants 1 (TRUE) and -1 (FALSE)."""
        out = []
        for l in c:
            if l == 1:
                return
            if l != -1:
                out.append(l)
        clauses.append(out or [-1])

    def counter(lits, k, exact):
        """Sequential counter: sum(lits) <= k, or == k when exact (needs k <= len)."""
        n = len(lits)
        prev = [1] + [-1] * k  # prev[j]: at least j true among the processed prefix
        for i in range(1, n + 1):
            x = lits[i - 1]
            add([-x, -prev[k]])
            if i == n and not exact:
                break
            cur = [1]
            for j in range(1, k + 1):
                if j > i:
                    v = -1
                elif exact and j <= k - (n - i):
                    v = 1
                else:
                    v = new()
                cur.append(v)
                add([-prev[j], v])
                add([-x, -prev[j - 1], v])
                if exact:
                    add([-v, prev[j], x])
                    add([-v, prev[j - 1]])
            prev = cur

    def lex(A, B, strict):
        """A <=lex B (A <lex B if strict); index 0 is most significant."""
        last = len(A) - 1
        if last < 0:
            if strict:
                add([])
            return
        e = 1
        for k in range(last + 1):
            a, b = A[k], B[k]
            if k == last:
                if strict:
                    add([-e, -a])
                    add([-e, b])
                else:
                    add([-e, -a, b])
                return
            add([-e, -a, b])
            e2 = new()
            add([-e, -a, e2])
            add([-e, b, e2])
            e = e2

    # ---- forbidden-pair graph, dead coordinates, Johnson column caps ----
    adj = [set() for _ in range(N)]
    dead = set()
    for p in instance.get("forbid_pairs") or []:
        i, j = int(p[0]), int(p[1])
        if 0 <= i < N and 0 <= j < N:
            if i == j:
                dead.add(i)
            else:
                adj[i].add(j)
                adj[j].add(i)
    while True:
        free = [i for i in range(N) if i not in dead]
        cap = {}
        for i in free:
            ni = sum(1 for j in free if j != i and j not in adj[i])
            cap[i] = _johnson(ni, w - 1, t - 1)
        gone = [i for i in free if cap[i] == 0]  # coordinate can never be 1
        if not gone:
            break
        dead.update(gone)
    n = len(free)
    for r in range(M):
        for i in sorted(dead):
            clauses.append([-(2 + r * N + i)])
    if w > n:
        clauses.append([-1])
        return nv[0], clauses, meta
    X = [[2 + r * N + i for i in free] for r in range(M)]

    # ---- per-codeword constraints ----
    edges = [(a, b) for a in range(n) for b in range(a + 1, n) if free[b] in adj[free[a]]]
    for row in X:
        for a, b in edges:
            clauses.append([-row[a], -row[b]])
        counter(row, w, True)

    # ---- pairwise distance: overlap <= t ----
    if M >= 2 and t < w:
        direct = t == 0 or comb(n, t + 1) <= 4 * n * (t + 1)
        combos = []
        if direct:
            bad = set(edges)
            combos = [S for S in combinations(range(n), t + 1)
                      if not any(e in bad for e in combinations(S, 2))]
        for a in range(M):
            A = X[a]
            for b in range(a + 1, M):
                B = X[b]
                if direct:
                    for S in combos:
                        clauses.append([-A[i] for i in S] + [-B[i] for i in S])
                else:
                    ys = []
                    for i in range(n):
                        y = new()
                        clauses.append([-A[i], -B[i], y])
                        ys.append(y)
                    counter(ys, t, False)

    # ---- symmetry breaking: rows ascending (strict when rows must differ) ----
    for r in range(M - 1):
        lex(X[r], X[r + 1], d > 0)

    # ---- symmetry breaking: twin coordinates (transposition = automorphism) ----
    pos = {c: a for a, c in enumerate(free)}
    groups = {}
    for i in free:
        groups.setdefault(frozenset(adj[i] - dead), []).append(i)
    classes = [g for g in groups.values() if len(g) > 1]
    used = set(i for g in classes for i in g)
    groups = {}
    for i in free:
        if i not in used:
            groups.setdefault(frozenset((adj[i] - dead) | {i}), []).append(i)
    classes += [g for g in groups.values() if len(g) > 1]
    for g in classes:
        for j, k in zip(g, g[1:]):
            pj, pk = pos[j], pos[k]
            lex([X[r][pj] for r in range(M)], [X[r][pk] for r in range(M)], False)

    # ---- implied column caps (Johnson bound on codewords through a coordinate) ----
    if 0 < t < w:
        for a, i in enumerate(free):
            if cap[i] < M:
                counter([X[r][a] for r in range(M)], cap[i], False)

    return nv[0], clauses, meta


def decode(model_lits, instance, meta):
    N = int(meta["N"])
    M = int(meta["M"])
    pos = set(l for l in model_lits if l > 0)
    return {"codewords": [[1 if (2 + r * N + i) in pos else 0 for i in range(N)]
                          for r in range(M)]}
