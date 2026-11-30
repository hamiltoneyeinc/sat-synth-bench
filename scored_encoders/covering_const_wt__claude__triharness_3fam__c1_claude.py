"""SAT encoder for graph-constrained constant-weight binary codes (covering_const_wt).

Variables x[r][c]: codeword r has a 1 at (live) coordinate c.  Variable 1 is the constant TRUE.
Constraints: exact weight w (staircase counter), forbidden pairs (binary clauses), pairwise
overlap <= t = floor((2w - d_min) / 2) (sequential counters over AND premises).
Symmetry breaking (all implied by "the matrix is the row-major lex-min of its orbit"):
strictly lex-ordered rows plus lex-leader clauses for verified automorphisms of the forbid graph
(twin coordinates give plain column-lex).  Implied constraint: graph-aware Johnson column bounds.
"""


def _johnson(n, w, t):
    """Upper bound on #distinct weight-w words of length n with pairwise overlap <= t (t < w)."""
    if n < w:
        return 0
    if t < 0:
        return 1
    if t == 0:
        return n // w
    return n * _johnson(n - 1, w - 1, t - 1) // w


def encode(instance):
    N = max(int(instance.get("N", 0)), 0)
    w = int(instance.get("w", 0))
    d = int(instance.get("d_min", 0))
    M = int(instance.get("M", 0))
    meta = {"N": N, "M": M, "x": []}
    if M <= 0:
        return (1, [[1]], meta) if M == 0 else (1, [[1], [-1]], meta)
    clauses = [[1]]
    nv = [1]

    def new():
        nv[0] += 1
        return nv[0]

    def add(*lits):
        # Simplifies constants (1 = TRUE, -1 = FALSE), duplicates and tautologies.
        out = []
        for l in lits:
            if l == 1 or -l in out:
                return
            if l != -1 and l not in out:
                out.append(l)
        clauses.append(out if out else [-1])

    def atmost(prem, k):
        # prem[i] is a tuple of literals whose joint falsity means "item i is true".
        m = len(prem)
        if k >= m:
            return
        if k < 0:
            add()
            return
        prev = {}
        for idx, p in enumerate(prem):
            if k == 0:
                add(*p)
                continue
            if k in prev:
                add(*p, -prev[k])
            rem = m - idx - 1
            cur = {}
            for j in range(max(1, k + 1 - rem), min(idx + 1, k) + 1):
                v = cur[j] = new()
                if j in prev:
                    add(-prev[j], v)
                if j == 1:
                    add(*p, v)
                else:
                    add(*p, -prev[j - 1], v)
            prev = cur

    def lex(A, B, strict):
        # A <=lex B (A[0] most significant, 0 < 1); strict forbids equality.
        if not A:
            if strict:
                add()
            return
        e, last = 1, len(A) - 1
        for k, (a, b) in enumerate(zip(A, B)):
            if k == last:
                if strict:
                    add(-e, -a)
                    add(-e, b)
                else:
                    add(-e, -a, b)
            else:
                ne = new()
                add(-e, -a, b)
                add(-e, -a, ne)
                add(-e, b, ne)
                e = ne

    # ---- forbid graph: self-pairs kill a coordinate, the rest is a loopless graph on live ones
    dead, edges = set(), set()
    for p in instance.get("forbid_pairs") or []:
        i, j = int(p[0]), int(p[1])
        if 0 <= i < N and 0 <= j < N:
            if i == j:
                dead.add(i)
            else:
                edges.add((min(i, j), max(i, j)))
    live = [c for c in range(N) if c not in dead]
    n = len(live)
    pos = {c: k for k, c in enumerate(live)}
    adj = [set() for _ in range(n)]
    for i, j in sorted(edges):
        if i in pos and j in pos:
            adj[pos[i]].add(pos[j])
            adj[pos[j]].add(pos[i])

    X = [[new() for _ in range(n)] for _ in range(M)]
    meta["x"] = [[X[r][pos[c]] if c in pos else 0 for c in range(N)] for r in range(M)]

    for r in range(M):
        for i in range(n):
            for j in sorted(adj[i]):
                if i < j:
                    add(-X[r][i], -X[r][j])

    # ---- exact weight w per codeword (staircase counter with full equivalences)
    if w < 0 or w > n:
        add()
    else:
        for r in range(M):
            sv = {}

            def S(i, j):
                if j <= 0 or j <= w - (n - i):
                    return 1
                if j > i or j > w:
                    return -1
                if (i, j) not in sv:
                    sv[(i, j)] = new()
                return sv[(i, j)]

            for i in range(1, n + 1):
                x = X[r][i - 1]
                for j in range(1, min(i, w + 1) + 1):
                    s, a, b = S(i, j), S(i - 1, j), S(i - 1, j - 1)
                    add(-a, s)
                    add(-x, -b, s)
                    add(-s, a, x)
                    add(-s, b)

    # ---- pairwise distance: overlap <= t (t >= w-1 is covered by strict row ordering)
    t = (2 * w - d) // 2
    strict = t < w
    if t < 0:
        if M >= 2:
            add()
    elif t < w - 1:
        for a in range(M):
            for b in range(a + 1, M):
                atmost([(-X[a][i], -X[b][i]) for i in range(n)], t)

    # ---- row symmetry: rows (strictly) increasing in lex order
    for r in range(M - 1):
        lex(X[r], X[r + 1], strict)

    # ---- implied Johnson bound on the number of codewords using a coordinate
    if 0 <= t < w <= n:
        for i in range(n):
            r_i = _johnson(n - 1 - len(adj[i]), w - 1, t - 1)
            if r_i >= M or r_i * (M - r_i) > 64 * M:
                continue
            if t == 0 and t < w - 1 and r_i > 0:
                continue  # already given by the pairwise binary clauses
            atmost([(-X[r][i],) for r in range(M)], r_i)

    # ---- column symmetry: lex-leader clauses for automorphisms of the forbid graph
    budget = [300000]

    def search(i, j):
        # Automorphism fixing 0..i-1 pointwise and mapping i -> j (bounded backtracking).
        perm, used, local = list(range(i)), set(range(i)), [2000]

        def ext(v):
            if v == n:
                return True
            if v == i:
                cands = [j]
            else:
                first = perm.index(v) if v in used else v
                cands = [first] + [c for c in range(i, n) if c != first]
            for c in cands:
                if c in used or len(adj[c]) != len(adj[v]):
                    continue
                budget[0] -= 1
                local[0] -= 1
                if budget[0] < 0 or local[0] < 0:
                    return False
                if all((u in adj[v]) == (perm[u] in adj[c]) for u in range(v)):
                    perm.append(c)
                    used.add(c)
                    if ext(v + 1):
                        return True
                    perm.pop()
                    used.discard(c)
            return False

        return list(perm) if ext(i) else None

    reach = [set() for _ in range(n)]
    gens = 0
    levels = range(n - 2, -1, -1) if n <= 200 else ()
    for i in levels:
        for j in range(i + 1, n):
            if j in reach[i] or len(adj[i]) != len(adj[j]):
                continue
            p = search(i, j)
            if p is None or sorted(p) != list(range(n)):
                continue
            if any((p[v] in adj[p[u]]) != (v in adj[u]) for u in range(n) for v in range(u)):
                continue
            keep = []  # moved points, minus the largest point of each cycle (redundant)
            for c in range(n):
                k, top = p[c], c
                while k != c:
                    top, k = max(top, k), p[k]
                if c != top:
                    keep.append(c)
            if keep == [i]:  # transposition (i j): column i <=lex column j
                reach[i] |= {j} | reach[j]
            elif gens >= n:
                continue
            else:
                gens += 1
            lex([X[r][c] for r in range(M) for c in keep],
                [X[r][p[c]] for r in range(M) for c in keep], False)

    return nv[0], clauses, meta


def decode(model_lits, instance, meta):
    true = set(l for l in model_lits if l > 0)
    rows = meta.get("x") or []
    return {"codewords": [[1 if v > 0 and v in true else 0 for v in row] for row in rows]}
