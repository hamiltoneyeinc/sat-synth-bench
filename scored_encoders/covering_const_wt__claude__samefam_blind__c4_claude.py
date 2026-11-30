"""SAT encoder for graph-constrained constant-weight binary codes (covering_const_wt).

Variables: 1 is a constant TRUE; x(r, i) = 2 + r*N + i (codeword r, coordinate i).
Constraints:
  * exact weight w per codeword (bidirectional sequential counter, constants pruned),
  * forbidden coordinate pairs (binary clauses); coordinates that can never be 1 are fixed,
  * pairwise overlap <= t = w - ceil(d_min/2) (equal weights: dist = 2*(w - overlap));
    when t = w-1 this is just distinctness, which the strict row order already enforces.
Implied constraints (hold in every solution): Johnson-type cap U_i on the number of
codewords through coordinate i, and by double counting (column sums add up to M*w) at
least M*w - sum_{j != i} U_j codewords through i.
Symmetry breaking: every clause group is a (possibly truncated) lex-leader constraint
V <= g(V) on the row-major matrix V, for g a codeword swap, a twin-coordinate swap, or an
explicitly verified automorphism of the forbid graph; the row-major lex-minimal solution
of each orbit satisfies all of them simultaneously.
"""
from itertools import combinations
from math import comb


def _johnson(n, w, t):
    """Max number of distinct w-subsets of an n-set pairwise meeting in <= t (needs t < w)."""
    if w < 0 or w > n:
        return 0
    r = 1
    for j in range(t, -1, -1):
        r = (n - j) * r // (w - j)
    return r


def _colors(nb):
    """Automorphism-invariant vertex colouring (1-WL colour refinement)."""
    n = len(nb)
    col = [len(s) for s in nb]
    while True:
        sig = [(col[a], tuple(sorted(col[b] for b in nb[a]))) for a in range(n)]
        ids = {s: k for k, s in enumerate(sorted(set(sig)))}
        new = [ids[s] for s in sig]
        if len(set(new)) == len(set(col)):
            return new
        col = new


def _is_auto(nb, p):
    n = len(nb)
    return sorted(p) == list(range(n)) and all(
        p[b] in nb[p[a]] for a in range(n) for b in nb[a])


def _auto(nb, col, i, j, budget):
    """Bounded search for an automorphism fixing 0..i-1 pointwise and mapping i -> j."""
    n = len(nb)
    if any((k in nb[i]) != (k in nb[j]) for k in range(i)):
        return None
    p = list(range(i)) + [j]
    used = set(p)
    left = [min(budget[0], 2000)]

    def rec(v):
        if v == n:
            return True
        for u in [v] + [u for u in range(i, n) if u != v]:
            if u in used or col[u] != col[v]:
                continue
            left[0] -= 1
            budget[0] -= 1
            if left[0] < 0:
                return False
            if all((k in nb[v]) == (p[k] in nb[u]) for k in range(v)):
                p.append(u)
                used.add(u)
                if rec(v + 1):
                    return True
                p.pop()
                used.discard(u)
        return False

    return p if rec(i + 1) else None


def encode(instance):
    N = int(instance.get("N", 0))
    w = int(instance.get("w", 0))
    d = int(instance.get("d_min", 0))
    M = int(instance.get("M", 0))
    meta = {"N": max(N, 0), "M": max(M, 0)}
    if M == 0:
        return 1, [[1]], meta
    t = min(w, w - (d + 1) // 2)      # max common ones of two codewords (t == w: no limit)
    if M < 0 or N < 0 or w < 0 or w > N or (M >= 2 and t < 0):
        return 1, [[1], [-1]], meta
    distinct = t < w                  # d_min >= 1: codewords must differ pairwise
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

    def card(lits, lo, hi):
        """lo <= sum(lits) <= hi: sequential counter with constant registers pruned."""
        n = len(lits)
        lo, hi = max(lo, 0), min(hi, n)
        if lo > hi:
            add([])
            return
        up = hi < n
        if not up and lo <= 1:
            if lo == 1:
                add(lits)
            return
        K = hi if up else lo
        if ((n - lo) if lo else (n - hi)) < K:      # counting the zeros is smaller
            card([-x for x in lits], n - hi, n - lo)
            return
        prev = [1] + [-1] * K         # prev[j]: at least j true in the processed prefix
        for i, x in enumerate(lits):
            rest = n - 1 - i
            if up:
                add([-x, -prev[K]])
            cur = [1]
            for j in range(1, K + 1):
                if j > i + 1 or (rest == 0 and j > lo):
                    cur.append(-1)
                    continue
                s = 1 if j <= lo - rest else new()
                cur.append(s)
                if up:                # prefix count >= j  ->  s
                    add([-prev[j], s])
                    add([-x, -prev[j - 1], s])
                if j <= lo:           # s  ->  prefix count >= j
                    add([-s, prev[j], x])
                    add([-s, prev[j - 1]])
            prev = cur

    def lex(A, B, strict):
        """A <=lex B (A <lex B if strict); index 0 is most significant, 0 < 1."""
        e, last = 1, len(A) - 1
        if last < 0 and strict:
            add([])
        for k in range(last + 1):
            a, b = A[k], B[k]
            if k == last and strict:
                add([-e, -a])
                add([-e, b])
                break
            add([-e, -a, b])
            if k < last:
                f = new()
                add([-e, -a, f])
                add([-e, b, f])
                e = f

    # ---- forbid graph; coordinates that can never be 1 ----
    adj = [set() for _ in range(N)]
    dead = set()
    for pr in instance.get("forbid_pairs") or []:
        i, j = int(pr[0]), int(pr[1])
        if 0 <= i < N and 0 <= j < N:
            if i == j:
                dead.add(i)
            else:
                adj[i].add(j)
                adj[j].add(i)
    while True:                       # fewer than w-1 compatible partners => never 1
        free = [i for i in range(N) if i not in dead]
        gone = [i for i in free if len(free) - 1 - len(adj[i] - dead) < w - 1]
        if not gone:
            break
        dead.update(gone)
    n = len(free)
    for r in range(M):
        for i in sorted(dead):
            clauses.append([-(2 + r * N + i)])
    if w > n or (M >= 2 and t < 2 * w - n):   # two weight-w words share >= 2w-n ones
        clauses.append([-1])
        return nv[0], clauses, meta
    pos = {c: a for a, c in enumerate(free)}
    nb = [set(pos[j] for j in adj[c] if j in pos) for c in free]
    X = [[2 + r * N + c for c in free] for r in range(M)]
    col = [[X[r][a] for r in range(M)] for a in range(n)]
    edges = [(a, b) for a in range(n) for b in sorted(nb[a]) if b > a]

    # ---- per-codeword constraints ----
    for row in X:
        for a, b in edges:
            clauses.append([-row[a], -row[b]])
        card(row, w, w)

    if M >= 2 and distinct:
        # ---- implied column-sum bounds (Johnson bound + double counting) ----
        U = [min(M, _johnson(n - 1 - len(nb[a]), w - 1, t - 1)) for a in range(n)]
        S = sum(U)
        if S < M * w:                 # not enough room for M*w ones
            clauses.append([-1])
            return nv[0], clauses, meta
        for a in range(n):            # t == 0: the cap of 1 is given by binary clauses
            card(col[a], M * w - (S - U[a]), U[a] if t else M)
        # ---- pairwise overlap <= t (t == w-1 >= 1: implied by the strict row order) ----
        k = t + 1
        if t == 0 or (t < w - 1 and comb(n, k) <= 4 * n * k):
            bad = set(edges)
            combos = [s for s in combinations(range(n), k)
                      if not any(e in bad for e in combinations(s, 2))]
            for a in range(M):
                A = X[a]
                for b in range(a + 1, M):
                    B = X[b]
                    for s in combos:
                        clauses.append([-A[i] for i in s] + [-B[i] for i in s])
        elif t < w - 1:
            for a in range(M):
                for b in range(a + 1, M):
                    ys = []
                    for i in range(n):
                        y = new()
                        clauses.append([-X[a][i], -X[b][i], y])
                        ys.append(y)
                    card(ys, 0, t)

    # ---- symmetry breaking: codewords in increasing lexicographic order ----
    for r in range(M - 1):
        lex(X[r], X[r + 1], distinct)

    # ---- symmetry breaking: twin coordinates (their transposition is an automorphism) ----
    groups = {}
    for a in range(n):
        groups.setdefault((0, frozenset(nb[a])), []).append(a)
        groups.setdefault((1, frozenset(nb[a] | {a})), []).append(a)
    for g in groups.values():
        for j, k in zip(g, g[1:]):
            lex(col[j], col[k], False)

    # ---- symmetry breaking: other verified automorphisms of the forbid graph ----
    if 2 <= n <= 200:
        colr = _colors(nb)
        budget = [60000]
        room = 20000
        for i in range(n):
            for j in range(i + 1, n):
                if room <= 0 or budget[0] <= 0:
                    break
                if colr[i] != colr[j] or nb[i] - {j} == nb[j] - {i}:
                    continue          # different orbits, or twins (handled above)
                p = _auto(nb, colr, i, j, budget)
                if p is None or not _is_auto(nb, p):
                    continue
                A, B = [], []
                for r in range(M):
                    if len(A) >= 4 * n:
                        break
                    for c in range(n):
                        q = p[c]
                        if q != c and not (p[q] == c and q < c):
                            A.append(X[r][c])
                            B.append(X[r][q])
                lex(A, B, False)
                room -= len(A)

    return nv[0], clauses, meta


def decode(model_lits, instance, meta):
    N = int(meta["N"])
    M = int(meta["M"])
    pos = set(l for l in model_lits if l > 0)
    return {"codewords": [[1 if (2 + r * N + i) in pos else 0 for i in range(N)]
                          for r in range(M)]}
