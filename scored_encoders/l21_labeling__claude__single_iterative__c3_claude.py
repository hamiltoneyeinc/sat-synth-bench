"""SAT encoder for Non-Triangular Graph L(2,1)-Labeling (l21_labeling).

Base encoding (complete on its own):
  x[v][c] <=> f(v) = c, exactly-one per vertex,
  dist 1 pairs: forbid (c,c), (c,c+1), (c+1,c);  dist 2 pairs: forbid (c,c).
  Labels are capped at min(span, 2(n-1), D^2+2D) (D = max degree): a greedy labeling
  always fits in that range, so the cap preserves satisfiability.

Redundant strengthening (true for every valid labeling under canonical aux values):
  Vertices pairwise at distance <= 2 carry pairwise distinct labels, so a set S of
  such vertices uses exactly |S| labels.  us[c] -> "some vertex of S has label c",
  and at most L-|S| of the us may be false (Sinz sequential counter).
  * S = N(v) (shared by all vertices with that neighbourhood): f(v)=c makes
    us[c-1], us[c], us[c+1] false; labels c that knock out more than L-deg(v)
    labels are excluded by unit clauses.
  * S = closed neighbourhood greedily extended (polynomial, one pass) to a larger
    set of vertices pairwise within distance 2.  If |S| >= L, any L of them use
    every label, which is stated directly as clauses without aux variables.

Symmetry breaking (sound):
  * Label reversal f -> span - f is a symmetry of each connected component
    independently, so one root vertex per component is restricted to f <= span//2.
  * Vertices with identical non-empty open neighbourhoods are interchangeable by a
    graph automorphism and need distinct labels (distance 2), so each such twin
    class is sorted strictly increasing.  The component root, if in a class, is
    placed first: after reversing if needed the class minimum is <= span//2, and
    sorting hands that minimum to the root.
  * Even span, tie-break: if f(root) = span/2 and a neighbour r2 of the root that
    belongs to no twin class has f(r2) > span/2, reverse the component and re-sort
    the classes: r2 drops below span/2 while the root stays <= span/2 (its class
    still contains the label span/2).  So "f(root)=span/2 -> f(r2) < span/2".
"""


def encode(instance):
    n = int(instance.get("n", 0) or 0)
    sp = instance.get("span", -1)
    span = -1 if sp is None else int(sp)
    edges = instance.get("edges", []) or []
    if n <= 0:
        return 1, [[1]], {"n": 0, "L": 0}
    if span < 0:
        return 1, [[1], [-1]], {"n": n, "L": 0}

    adj = [set() for _ in range(n)]
    for e in edges:
        u, v = int(e[0]), int(e[1])
        if u != v and 0 <= u < n and 0 <= v < n:
            adj[u].add(v)
            adj[v].add(u)
    nbrs = [sorted(a) for a in adj]
    maxdeg = max(len(a) for a in adj)
    span = min(span, 2 * (n - 1), maxdeg * (maxdeg + 2))
    L = span + 1
    meta = {"n": n, "L": L}

    adj2 = []  # vertices at distance 1 or 2
    for v in range(n):
        s = set(adj[v])
        for w in nbrs[v]:
            s |= adj[w]
        s.discard(v)
        adj2.append(s)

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
        if m <= 0:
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

    def cover(S, m):
        """us[c] -> some vertex of S has label c; at most m of the us are false."""
        us = [new() for _ in range(L)]
        for c in range(L):
            add([-us[c]] + [X(w, c) for w in S])
        at_most([-u for u in us], m)
        return us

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

    # ---- distance-1 and distance-2 constraints ----
    for v in range(n):
        for u in sorted(adj2[v]):
            if u < v:
                continue
            near = u in adj[v]
            for c in range(L):
                add([-X(v, c), -X(u, c)])
                if near and c + 1 < L:
                    add([-X(v, c), -X(u, c + 1)])
                    add([-X(v, c + 1), -X(u, c)])

    # ---- redundant: open-neighbourhood label counting (shared by twins) ----
    groups = {}
    for v in range(n):
        if adj[v]:
            groups.setdefault(tuple(nbrs[v]), []).append(v)
    mcap = min(8, max(4, L // 2))
    for nb in sorted(groups):
        d = len(nb)
        m = L - d
        us = cover(nb, m) if d >= 2 and 2 <= m <= mcap else None
        for v in groups[nb]:
            for c in range(L):
                lo, hi = max(c - 1, 0), min(c + 1, span)
                if hi - lo + 1 > m:  # neighbours cannot fit beside label c
                    add([-X(v, c)])
                elif us:
                    for c2 in range(lo, hi + 1):
                        add([-X(v, c), -us[c2]])

    # ---- redundant: label counting on extended closed neighbourhoods ----
    order = sorted(range(n), key=lambda v: (-len(adj2[v]), v))
    done = set(frozenset(adj[v] | {v}) for v in range(n))
    for v in range(n):
        if not adj[v]:
            continue
        K = adj[v] | {v}
        cand = set(adj2[v])
        for w in nbrs[v]:
            cand &= adj2[w]
        for x in order:
            if not cand:
                break
            if x in cand:
                K.add(x)
                cand &= adj2[x]
        fk = frozenset(K)
        if fk in done:
            continue
        done.add(fk)
        S = sorted(K)
        if len(S) >= L:  # L pairwise-distinct labels: every label is used
            for c in range(L):
                add([X(w, c) for w in S[:L]])
        elif L - len(S) <= mcap:
            cover(S, L - len(S))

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
    h = span // 2
    for r in roots:
        for c in range(h + 1, L):
            add([-X(r, c)])
        if span % 2 == 0:  # tie-break when the root sits on the fixed point span/2
            free = [w for w in nbrs[r] if len(groups[tuple(nbrs[w])]) == 1]
            if free:
                r2 = max(free, key=lambda w: (len(adj[w]), -w))
                for c in range(h + 1, L):
                    add([-X(r, h), -X(r2, c)])
    rootset = set(roots)

    # ---- symmetry breaking: twin classes sorted strictly increasing ----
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
