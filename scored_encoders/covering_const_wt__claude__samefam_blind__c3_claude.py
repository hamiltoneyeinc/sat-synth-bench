"""SAT encoder for graph-constrained constant-weight binary codes (covering_const_wt).

Variables: x[c][i] = c*N + i + 1 (codeword c, coordinate i).
Constraints:
  * exactly w ones per codeword (pruned bidirectional sequential counter),
  * forbidden coordinate pairs (binary clauses),
  * pairwise overlap <= t = floor((2w - d_min)/2)  (dist = 2w - 2*overlap),
  * implied Johnson-type bound on the number of codewords using a coordinate,
  * symmetry breaking: every clause set is a (possibly truncated) lex-leader
    constraint V <= g(V) on the row-major matrix V, for g a codeword swap or an
    explicitly verified automorphism of the forbid graph; the row-major
    lex-minimal solution of each orbit satisfies all of them simultaneously.
"""

T = float("inf")  # constant TRUE pseudo-literal; -T is constant FALSE
F = -T


class _Cnf:
    def __init__(self):
        self.nv = 0
        self.cls = []
        self.unsat = False

    def new(self):
        self.nv += 1
        return self.nv

    def add(self, *lits):
        out = []
        for l in lits:
            if l == T or -l in out:
                return
            if l != F and l not in out:
                out.append(l)
        if out:
            self.cls.append(out)
        else:
            self.unsat = True

    def card(self, xs, lo, hi):
        """Enforce lo <= sum(xs) <= hi (sequential counter, constants pruned)."""
        n = len(xs)
        lo, hi = max(lo, 0), min(hi, n)
        if lo > hi:
            self.unsat = True
            return
        up = hi < n
        K = hi if up else lo
        prev = [T] + [F] * K          # prev[j]: at least j true in the prefix
        for i, x in enumerate(xs):
            rest = n - i - 1
            cur = [T]
            for j in range(1, K + 1):
                if j > i + 1:
                    s = F
                elif j <= lo - rest:
                    s = T
                else:
                    s = self.new()
                cur.append(s)
                if up:                 # prefix count >= j  ->  s
                    self.add(-prev[j], s)
                    self.add(-x, -prev[j - 1], s)
                if j <= lo:            # s  ->  prefix count >= j
                    self.add(-s, prev[j], x)
                    self.add(-s, prev[j], prev[j - 1])
            if up:
                self.add(-x, -prev[K])
            prev = cur

    def lex(self, a, b):
        """Enforce a <=lex b (position 0 most significant)."""
        e = T
        n = len(a)
        for k in range(n):
            self.add(-e, -a[k], b[k])
            if k + 1 < n:
                ne = self.new()
                self.add(-e, -a[k], ne)
                self.add(-e, b[k], ne)
                e = ne


def _jb(n, w, t):
    """Johnson bound: max # of w-subsets of an n-set, pairwise meeting in <= t (t < w)."""
    if w > n:
        return 0
    if t < 0:
        return 1
    return n * _jb(n - 1, w - 1, t - 1) // w


def _colors(adj, N):
    """Automorphism-invariant vertex colouring (1-WL colour refinement)."""
    col = [(i in adj[i], len(adj[i])) for i in range(N)]
    for _ in range(N):
        sig = [(col[i], tuple(sorted(col[j] for j in adj[i]))) for i in range(N)]
        ids = {s: k for k, s in enumerate(sorted(set(sig)))}
        new = [ids[s] for s in sig]
        if len(set(new)) == len(set(col)):
            return new
        col = new
    return col


def _is_auto(adj, p):
    N = len(adj)
    return sorted(p) == list(range(N)) and all(
        p[b] in adj[p[a]] for a in range(N) for b in adj[a])


def _auto(adj, col, N, i, j, budget):
    """Bounded search for an automorphism fixing 0..i-1 and mapping i -> j."""
    if any((k in adj[i]) != (k in adj[j]) for k in range(i)):
        return None
    p = list(range(i)) + [j]
    used = set(p)
    limit = [min(budget[0], 3000)]

    def rec(v):
        if v == N:
            return True
        for u in [v] + [u for u in range(i, N) if u != v]:
            if u in used or col[u] != col[v]:
                continue
            limit[0] -= 1
            budget[0] -= 1
            if limit[0] < 0:
                return False
            if all((k in adj[v]) == (p[k] in adj[u]) for k in range(v)):
                p.append(u)
                used.add(u)
                if rec(v + 1):
                    return True
                p.pop()
                used.discard(u)
        return False

    return p if rec(i + 1) else None


def encode(instance):
    N = max(int(instance.get("N", 0)), 0)
    w = int(instance.get("w", 0))
    d = int(instance.get("d_min", 0))
    M = int(instance.get("M", 0))
    meta = {"N": N, "M": M}
    if M <= 0:                         # empty code: trivially satisfiable
        return 1, [[1]], meta
    cnf = _Cnf()
    X = [[cnf.new() for _ in range(N)] for _ in range(M)]
    adj = [set() for _ in range(N)]
    for pr in instance.get("forbid_pairs") or []:
        i, j = int(pr[0]), int(pr[1])
        if 0 <= i < N and 0 <= j < N:
            adj[i].add(j)
            adj[j].add(i)
    edges = sorted((i, j) for i in range(N) for j in adj[i] if i <= j)
    live = [i for i in range(N) if i not in adj[i]]

    # --- per-codeword constraints: forbidden pairs, exact weight
    for row in X:
        for i, j in edges:
            cnf.add(-row[i], -row[j])
        cnf.card([row[i] for i in live], w, w)

    # --- pairwise distance: overlap <= t
    t = (2 * w - d) // 2
    if t < 0 and M > 1:
        cnf.unsat = True               # d_min > 2w: no two codewords can coexist
    elif t < w:
        for a in range(M):
            for b in range(a + 1, M):
                if t == 0:
                    for i in live:
                        cnf.add(-X[a][i], -X[b][i])
                else:
                    ys = []
                    for i in live:
                        y = cnf.new()
                        cnf.add(-X[a][i], -X[b][i], y)
                        ys.append(y)
                    cnf.card(ys, 0, t)
        # implied bound: codewords through coordinate i form, after deleting i,
        # a weight-(w-1) code with overlaps <= t-1 on the non-neighbours of i
        if t >= 0 and M > 1:
            for i in live:
                n_i = sum(1 for j in live if j != i and j not in adj[i])
                r = _jb(n_i, w - 1, t - 1)
                if r < M and (t > 0 or r == 0):
                    cnf.card([X[c][i] for c in range(M)], 0, r)

    # --- symmetry breaking: codeword order (rows non-decreasing lexicographically)
    for a in range(M - 1):
        cnf.lex([X[a][i] for i in live], [X[a + 1][i] for i in live])

    # --- symmetry breaking: verified automorphisms of the forbid graph
    col = _colors(adj, N)
    budget = [200000]
    room = 40000
    cap = max(M, 4 * N)
    for i in range(N):
        if i in adj[i]:
            continue
        twin = False
        for j in range(i + 1, N):
            if col[i] != col[j] or room <= 0:
                continue
            if adj[i] - {i, j} == adj[j] - {i, j}:
                if twin:
                    continue           # implied by transitivity via earlier twin
                twin = True
                p = list(range(N))
                p[i], p[j] = j, i
            elif N <= 300:
                p = _auto(adj, col, N, i, j, budget)
            else:
                p = None
            if p is None or not _is_auto(adj, p):
                continue
            a, b = [], []
            for r in range(M):
                if len(a) >= cap:
                    break
                for c in range(N):
                    pc = p[c]
                    if pc == c or c in adj[c] or (p[pc] == c and pc < c):
                        continue
                    a.append(X[r][c])
                    b.append(X[r][pc])
            a, b = a[:cap], b[:cap]
            if a:
                cnf.lex(a, b)
                room -= len(a)

    cls = cnf.cls
    nv = max(cnf.nv, 1)
    if cnf.unsat:
        cls.append([1])
        cls.append([-1])
    elif not cls:
        cls.append([1])
    return nv, cls, meta


def decode(model_lits, instance, meta):
    N = int(meta["N"])
    M = int(meta["M"])
    pos = set(l for l in model_lits if l > 0)
    return {"codewords": [[1 if c * N + i + 1 in pos else 0 for i in range(N)]
                          for c in range(max(M, 0))]}
