"""SAT encoder for Non-Triangular Graph L(2,1)-Labeling (l21_labeling).

Base encoding (complete on its own):
  x[v][c] <=> f(v) = c, exactly-one per vertex,
  dist 1 pairs: forbid (c,c), (c,c+1), (c+1,c);  dist 2 pairs: forbid (c,c).

Redundant strengthening (true for every valid labeling under canonical aux values):
  For a vertex v of degree d, its neighbours are pairwise at distance <= 2, so they
  use exactly d distinct labels.  u[v][c] -> "some neighbour of v has label c";
  at most (L - d) of the u[v][.] may be false (Sinz sequential counter).
  f(v)=c implies u[v][c-1], u[v][c], u[v][c+1] are false.  This turns the local
  pigeonhole arguments into unit propagation.

Symmetry breaking (sound, see argument):
  * Label reversal f -> span - f is a symmetry of every connected component
    independently, so one root vertex per component is restricted to f <= span//2.
  * Vertices with identical (non-empty) open neighbourhoods are interchangeable by a
    graph automorphism and need distinct labels (distance 2), so each such twin class
    is sorted strictly increasing.  The component root, if in a class, is placed
    first: sorting gives it the class minimum, which keeps f(root) <= span//2.
"""


def encode(instance):
    n = int(instance.get("n", 0) or 0)
    span = int(instance.get("span", -1))
    edges = instance.get("edges", []) or []
    if n <= 0:
        return 1, [[1]], {"n": 0, "L": 0}
    L = span + 1
    meta = {"n": n, "L": max(L, 0)}
    if span < 0:
        return 1, [[1], [-1]], meta

    adj = [set() for _ in range(n)]
    for e in edges:
        u, v = int(e[0]), int(e[1])
        if u != v and 0 <= u < n and 0 <= v < n:
            adj[u].add(v)
            adj[v].add(u)
    nbrs = [sorted(a) for a in adj]

    clauses = []
    add = clauses.append
    nv = [n * L]

    def X(v, c):
        return v * L + c + 1

    def new():
        nv[0] += 1
        return nv[0]

    def at_most(lits, m):
        """Sinz sequential counter: at most m of lits are true."""
        k = len(lits)
        if m >= k:
            return
        if m < 0:
            z = new()
            add([z])
            add([-z])
            return
        if m == 0:
            for l in lits:
                add([-l])
            return
        prev = []
        for i in range(k - 1):
            a = lits[i]
            cur = [new() for _ in range(min(i + 1, m))]
            add([-a, cur[0]])
            for j in range(len(prev)):
                add([-prev[j], cur[j]])
            for j in range(1, len(cur)):
                add([-a, -prev[j - 1], cur[j]])
            if len(prev) == m:
                add([-a, -prev[m - 1]])
            prev = cur
        add([-lits[k - 1], -prev[m - 1]])

    # ---- exactly one label per vertex ----
    for v in range(n):
        if not adj[v]:
            add([X(v, 0)])  # isolated vertex: unconstrained, fix label 0
            continue
        xs = [X(v, c) for c in range(L)]
        add(list(xs))
        if L <= 30:
            for i in range(L):
                for j in range(i + 1, L):
                    add([-xs[i], -xs[j]])
        else:
            at_most(xs, 1)

    # ---- distance-1 constraints ----
    for u in range(n):
        for v in nbrs[u]:
            if v <= u:
                continue
            for c in range(L):
                add([-X(u, c), -X(v, c)])
                if c + 1 < L:
                    add([-X(u, c), -X(v, c + 1)])
                    add([-X(u, c + 1), -X(v, c)])

    # ---- distance-2 constraints ----
    d2 = set()
    for v in range(n):
        nb = nbrs[v]
        for i in range(len(nb)):
            a = nb[i]
            aa = adj[a]
            for j in range(i + 1, len(nb)):
                b = nb[j]
                if b not in aa:
                    d2.add(a * n + b)
    for key in sorted(d2):
        a, b = divmod(key, n)
        for c in range(L):
            add([-X(a, c), -X(b, c)])

    # ---- redundant neighbourhood label-counting constraints ----
    mcap = min(8, max(4, L // 2))
    for v in range(n):
        nb = nbrs[v]
        d = len(nb)
        if d < 2:
            continue
        m = L - d
        if m > mcap:
            continue
        if m < 0:  # more pairwise-distinct neighbours than labels
            z = new()
            add([z])
            add([-z])
            continue
        us = [new() for _ in range(L)]
        for c in range(L):
            add([-us[c]] + [X(w, c) for w in nb])
            for c2 in (c - 1, c, c + 1):
                if 0 <= c2 < L:
                    add([-X(v, c), -us[c2]])
        at_most([-u for u in us], m)

    # ---- symmetry breaking: label reversal, one root per component ----
    seen = [False] * n
    roots = []
    for s in range(n):
        if seen[s] or not adj[s]:
            continue
        seen[s] = True
        stack = [s]
        best = s
        while stack:
            v = stack.pop()
            dv, db = len(adj[v]), len(adj[best])
            if dv > db or (dv == db and v < best):
                best = v
            for w in nbrs[v]:
                if not seen[w]:
                    seen[w] = True
                    stack.append(w)
        roots.append(best)
    for r in roots:
        for c in range(span // 2 + 1, L):
            add([-X(r, c)])
    rootset = set(roots)

    # ---- symmetry breaking: twin classes sorted strictly increasing ----
    groups = {}
    for v in range(n):
        if adj[v]:
            groups.setdefault(tuple(nbrs[v]), []).append(v)
    budget = 400000
    for key in sorted(groups):
        cls = groups[key]
        k = len(cls)
        if k < 2:
            continue
        cls.sort(key=lambda v: (v not in rootset, v))
        for i, a in enumerate(cls):
            lo, hi = i, span - (k - 1 - i)
            for c in range(L):
                if c < lo or c > hi:
                    add([-X(a, c)])
        for i in range(k - 1):
            cost = L * (L - 1) // 2
            if budget < cost:
                break
            budget -= cost
            a, b = cls[i], cls[i + 1]
            hi_a = span - (k - 1 - i)
            for c1 in range(i + 2, hi_a + 1):
                for c2 in range(i + 1, c1):
                    add([-X(a, c1), -X(b, c2)])

    return nv[0], clauses, meta


def decode(model_lits, instance, meta):
    n = int(meta.get("n", 0))
    L = int(meta.get("L", 0))
    pos = set(l for l in model_lits if l > 0)
    labeling = []
    for v in range(n):
        f = 0
        base = v * L + 1
        for c in range(L):
            if base + c in pos:
                f = c
                break
        labeling.append(f)
    return {"labeling": labeling}
