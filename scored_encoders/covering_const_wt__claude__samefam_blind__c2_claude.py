"""SAT encoder for covering_const_wt (graph-constrained constant-weight codes).

Variables: T=1 (constant true), x[c][i] = 2 + c*N + i (bit i of codeword c).
Constraints:
  * each codeword has exactly w ones (sequential counter, both directions);
  * forbidden coordinate pairs -> binary clauses (self pair -> bit forced 0);
  * equal weights => dist = 2*(w - overlap), so dist >= d_min  <=>
    overlap <= t = floor((2w - d_min)/2): per-pair counter over AND-terms.
Sound redundant constraints:
  * rows sorted lexicographically (codewords are interchangeable), strict
    when codewords must differ;
  * columns of "twin" coordinates (swapping them is an automorphism of the
    forbid graph) sorted lexicographically.  The row-major lex-min matrix of
    a solution orbit satisfies both orderings at once;
  * column sums: at most U_i codewords use coordinate i (Johnson bound on the
    punctured code restricted to non-neighbours of i), and by double counting
    (sum of column sums = M*w) at least M*w - sum_{j != i} U_j.
"""


def _jb(n, w, t):
    """Johnson bound: max #words of weight w, length n, pairwise overlap <= t.
    Requires t < w (t may be -1, giving at most one word)."""
    if w < 0 or w > n:
        return 0
    r = 1
    for j in range(t, -1, -1):
        r = (n - j) * r // (w - j)
    return r


def encode(instance):
    N = int(instance.get("N", 0))
    w = int(instance.get("w", 0))
    d = int(instance.get("d_min", 0))
    M = int(instance.get("M", 0))
    meta = {"N": N, "M": M, "base": 2}
    unsat = (1, [[1], [-1]], meta)
    if M == 0:
        return 1, [[1]], meta
    if M < 0 or N < 0 or w < 0 or w > N:
        return unsat
    t = (2 * w - d) // 2          # max allowed overlap between two codewords
    if M >= 2 and t < 0:
        return unsat              # d_min > 2w: no two weight-w words that far

    cl = [[1]]                    # variable 1 is the constant TRUE
    nv = [1 + M * N]

    def new():
        nv[0] += 1
        return nv[0]

    def add(*c):
        out = []
        for l in c:
            if l == 1:
                return
            if l != -1:
                out.append(l)
        cl.append(out or [-1])    # empty clause -> contradiction with [1]

    def card(lits, lo, hi, other=None):
        """lo <= #true items <= hi.  Item i is lits[i], or the conjunction
        lits[i] & other[i] when `other` is given (then lo must be 0)."""
        n = len(lits)
        hi = min(hi, n)
        lo = max(lo, 0)
        if lo > hi:
            add()
            return
        if lo == 0 and hi == n:
            return
        up, dn = hi < n, lo > 0
        K = hi if up else lo
        if other is None and ((n - lo) if dn else (n - hi)) < K:
            card([-x for x in lits], n - hi, n - lo)
            return
        prev = [1] + [-1] * K     # prev[j]: prefix count >= j
        for i, x in enumerate(lits):
            nx = (-x,) if other is None else (-x, -other[i])
            if up:
                add(-prev[K], *nx)
            if i == n - 1:
                if dn:
                    add(prev[lo], x)
                    add(prev[lo], prev[lo - 1])
                break
            cur = [1]
            for j in range(1, K + 1):
                if j > i + 1:
                    cur.append(-1)
                    continue
                v = new()
                if up:            # count >= j  ->  v
                    add(-prev[j], v)
                    add(-prev[j - 1], v, *nx)
                if dn and j <= lo:  # v  ->  count >= j
                    add(-v, prev[j], x)
                    add(-v, prev[j], prev[j - 1])
                cur.append(v)
            prev = cur

    def lex(A, B, strict):
        """A <=lex B (or <lex), index 0 most significant, 0 < 1."""
        e = 1
        n = len(A)
        for i in range(n):
            a, b = A[i], B[i]
            if i == n - 1:
                if strict:
                    add(-e, -a)
                    add(-e, b)
                else:
                    add(-e, -a, b)
                break
            add(-e, -a, b)
            f = new()
            add(-e, -a, f)
            add(-e, b, f)
            e = f

    X = [[2 + c * N + i for i in range(N)] for c in range(M)]
    col = [[X[c][i] for c in range(M)] for i in range(N)]

    # forbid graph
    adj = [set() for _ in range(N)]
    loop = set()
    for p in instance.get("forbid_pairs") or []:
        i, j = int(p[0]), int(p[1])
        if not (0 <= i < N and 0 <= j < N):
            continue
        if i == j:
            loop.add(i)
        else:
            adj[i].add(j)
            adj[j].add(i)
    edges = [(i, j) for i in range(N) for j in sorted(adj[i]) if j > i]
    loops = sorted(loop)

    for c in range(M):
        row = X[c]
        for i in loops:
            add(-row[i])
        for i, j in edges:
            add(-row[i], -row[j])
        card(row, w, w)

    distinct = t < w              # d_min >= 1: codewords pairwise constrained
    if M >= 2 and distinct:
        # column-sum bounds (implied by Johnson bound + double counting)
        U = [0 if i in loop else min(M, _jb(N - 1 - len(adj[i]), w - 1, t - 1))
             for i in range(N)]
        S = sum(U)
        for i in range(N):
            card(col[i], M * w - (S - U[i]), U[i])
        # pairwise overlap <= t (t == 0 is fully covered by the column AMOs)
        if t >= 1:
            for a in range(M):
                for b in range(a + 1, M):
                    card(X[a], 0, t, X[b])

    # row symmetry breaking
    for c in range(M - 1):
        lex(X[c], X[c + 1], distinct)

    # column symmetry breaking among twin coordinates
    groups = {}
    for i in range(N):
        lp = i in loop
        groups.setdefault((0, lp, frozenset(adj[i])), []).append(i)
        groups.setdefault((1, lp, frozenset(adj[i] | {i})), []).append(i)
    for g in groups.values():
        for j, k in zip(g, g[1:]):
            lex(col[j], col[k], False)

    return nv[0], cl, meta


def decode(model_lits, instance, meta):
    N = int(meta["N"])
    M = int(meta["M"])
    base = int(meta.get("base", 2))
    pos = set(l for l in model_lits if l > 0)
    return {"codewords": [[1 if base + c * N + i in pos else 0
                           for i in range(N)] for c in range(max(M, 0))]}
