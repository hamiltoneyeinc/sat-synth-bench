"""SAT encoder for covering_const_wt (graph-constrained constant-weight codes).

Variables x[c][i] (codeword c, coordinate i).  Constraints:
  * exact weight w per codeword: fully-defined unary counters (arc consistent);
  * forbidden coordinate pairs: binary clauses ([i,i] forces coordinate i to 0);
  * distance: two weight-w words have distance 2*(w-overlap), so
    overlap <= w - ceil(d_min/2); encoded per pair with AND gates and a
    sequential counter (on zeros instead of ones when w > N/2).
Sound symmetry breaking: the row-major lex-max matrix of every solution orbit
satisfies g(X) <= X for each generator g, hence (a) codewords are
lexicographically decreasing and (b) for twin coordinates j < j' (transposition
is an automorphism of the forbid graph) column j >=lex column j'.
Implied constraints (true in every solution): Johnson-bound caps on column
sums (graph aware), a lower bound, and total column deficit == sum caps - M*w.
"""


def encode(instance):
    N = max(int(instance.get("N", 0)), 0)
    w = int(instance.get("w", 0))
    d = int(instance.get("d_min", 0))
    M = max(int(instance.get("M", 0)), 0)
    meta = {"N": N, "M": M, "top": M * N + 1}
    if M == 0:
        return 1, [[1]], meta
    if w < 0 or w > N or (M >= 2 and d > 2 * min(w, N - w)):
        return 1, [[1], [-1]], meta
    T = 1  # constant TRUE (unit clause below); -T is FALSE
    clauses = [[T]]
    nv = [1 + M * N]
    X = [[2 + c * N + i for i in range(N)] for c in range(M)]

    def new():
        nv[0] += 1
        return nv[0]

    def add(*lits):  # clause with constant simplification; empty -> [-T]
        c = []
        for l in lits:
            if l == T:
                return
            if l != -T:
                c.append(l)
        clauses.append(c or [-T])

    def counter(xs, cap, lo):
        """lo <= sum(xs) <= cap; returns o with o[k] <=> sum >= k (k=0..cap+1)."""
        n = len(xs)
        if lo > min(n, cap):
            add()
        prev = [T] + [-T] * (cap + 1)
        for i, v in enumerate(xs):
            cur = [T]
            for k in range(1, cap + 1):
                if k > i + 1:
                    cur.append(-T)
                elif k <= lo - (n - i - 1):
                    cur.append(T)
                else:
                    cur.append(new())
            cur.append(-T)
            for k in range(1, cap + 2):  # cur[k] <=> prev[k] | (prev[k-1] & v)
                p, q, c = prev[k], prev[k - 1], cur[k]
                add(-p, c)
                add(-q, -v, c)
                add(-c, p, v)
                add(-c, q)
            prev = cur
        return prev

    def atmost(xs, k):  # sequential counter, sum(xs) <= k (no constants in xs)
        n = len(xs)
        if k < 0:
            add()
            return
        if n <= k:
            return
        if k == 0:
            for v in xs:
                clauses.append([-v])
            return
        prev = []
        for i, v in enumerate(xs):
            if len(prev) == k:
                clauses.append([-v, -prev[k - 1]])
            if i == n - 1:
                break
            cur = [new() for _ in range(min(k, i + 1))]
            clauses.append([-v, cur[0]])
            for m, p in enumerate(prev):
                clauses.append([-p, cur[m]])
                if m + 1 < len(cur):
                    clauses.append([-v, -p, cur[m + 1]])
            prev = cur

    def lex_ge(a, b, strict):  # a >=lex b (index 0 most significant)
        n = len(a)
        if strict and n == 0:
            add()
        e = T  # e <=> prefixes equal
        for k in range(n):
            add(-e, a[k], -b[k])
            last = k == n - 1
            if last and not strict:
                break
            ne = -T if last else new()
            add(-e, a[k], ne)
            add(-e, -b[k], ne)
            add(-ne, e)
            add(-ne, -a[k], b[k])
            e = ne

    # ---- forbid graph ----
    adj = [set() for _ in range(N)]
    dead = [False] * N
    for p in instance.get("forbid_pairs") or []:
        i, j = int(p[0]), int(p[1])
        if 0 <= i < N and 0 <= j < N:
            if i == j:
                dead[i] = True
            else:
                adj[i].add(j)
                adj[j].add(i)
    live = [i for i in range(N) if not dead[i]]
    ladj = [set(j for j in adj[i] if not dead[j]) for i in range(N)]
    edges = [(i, j) for i in live for j in sorted(ladj[i]) if i < j]
    nl = len(live)

    # ---- per-codeword constraints ----
    for row in X:
        for i in range(N):
            if dead[i]:
                clauses.append([-row[i]])
        for i, j in edges:
            clauses.append([-row[i], -row[j]])
        counter([row[i] for i in live], w, w)

    # ---- symmetry breaking: rows decreasing, twin columns decreasing ----
    strict = d >= 1
    for r in range(M - 1):
        lex_ge([X[r][i] for i in live], [X[r + 1][i] for i in live], strict)
    classes = []
    for i in live:
        for cl in classes:
            r = cl[0]
            if ladj[r] - {i} == ladj[i] - {r}:
                cl.append(i)
                break
        else:
            classes.append([i])
    for cl in classes:
        for a, b in zip(cl, cl[1:]):
            lex_ge([X[r][a] for r in range(M)], [X[r][b] for r in range(M)], False)

    if d >= 1 and M >= 2:
        delta = (d + 1) // 2
        # ---- pairwise distance: overlap (of ones or of zeros) <= t ----
        sg = 1 if 2 * w <= nl else -1
        t = min(w, nl - w) - delta
        if t < 0:
            add()
        else:
            for a in range(M):
                ra = X[a]
                for b in range(a + 1, M):
                    rb = X[b]
                    if t == 0:
                        for i in live:
                            clauses.append([-sg * ra[i], -sg * rb[i]])
                        continue
                    ys = []
                    for i in live:
                        p, q, y = sg * ra[i], sg * rb[i], new()
                        clauses.append([-p, -q, y])
                        clauses.append([-y, p])
                        clauses.append([-y, q])
                        ys.append(y)
                    atmost(ys, t)
        # ---- Johnson-bound implied column constraints ----
        tab = []
        for n in range(nl):
            tab.append([0 if k > n else 1 if min(k, n - k) < delta else
                        min(n * tab[n - 1][k - 1] // k, n * tab[n - 1][k] // (n - k))
                        for k in range(w + 1)])

        def J(n, k):  # upper bound on code size: length n, weight k
            return tab[n][k] if 0 <= k <= n else 0

        B = [min(M, J(nl - 1 - len(ladj[j]), w - 1)) for j in live]
        L = max(0, M - J(nl - 1, w))
        tot = sum(B)
        S = tot - M * w  # total slack of column caps
        if S < 0:
            add()
        elif M * tot <= 300000:
            use_s = 3 * S <= tot and S * tot <= 30000
            defs = []
            for j, b in zip(live, B):
                if use_s or b < M or L > 0:
                    o = counter([X[r][j] for r in range(M)], b, L)
                    defs += [-v for v in o[1:b + 1] if v != T]
            if use_s:
                atmost(defs, S)

    # ---- renumber: x variables get the highest indices (x[0][0] = top) ----
    top = nv[0]
    mn = M * N
    mp = [0] * (2 * top + 1)
    for v in range(1, top + 1):
        u = v if v == 1 else (top + 2 - v if v <= mn + 1 else v - mn)
        mp[v] = u
        mp[-v] = -u
    meta["top"] = top
    return top, [[mp[l] for l in c] for c in clauses], meta


def decode(model_lits, instance, meta):
    N, M, top = int(meta["N"]), int(meta["M"]), int(meta["top"])
    pos = set(l for l in model_lits if l > 0)
    return {"codewords": [[1 if (top - c * N - i) in pos else 0 for i in range(N)]
                          for c in range(M)]}
