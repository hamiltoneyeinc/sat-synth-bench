"""SAT encoder for L(2,1)-labeling (labels 0..span).

Direct encoding x[v][c] with exactly-one per vertex, binary conflict clauses for
distance-1 (gap >= 2) and distance-2 (distinct) pairs, plus
  * implied degree units (the neighbours of v need deg(v) distinct labels outside
    {f(v)-1, f(v), f(v)+1}),
  * implied Hall/counting clauses on cliques of the square graph (all labels in such
    a clique are pairwise distinct, so a clique of size k uses >= k labels),
  * sound symmetry breaking: twin vertices are ordered, and label reversal
    f -> span - f is broken once per connected component.
"""


def _graph(instance):
    n = int(instance.get("n", 0))
    adj = [set() for _ in range(n)]
    for e in instance.get("edges", []) or []:
        u, v = int(e[0]), int(e[1])
        if u != v and 0 <= u < n and 0 <= v < n:
            adj[u].add(v)
            adj[v].add(u)
    return n, adj


def encode(instance):
    n, adj = _graph(instance)
    span = int(instance.get("span", -1))
    m = span + 1
    meta = {"n": n, "m": m}
    if n == 0:
        return 1, [[1]], meta
    if span < 0:
        return 1, [[1], [-1]], meta

    nv = [n * m]
    clauses = []
    add = clauses.append

    def X(v, c):
        return v * m + c + 1

    def new():
        nv[0] += 1
        return nv[0]

    def amo(lits):
        # at-most-one: pairwise for short lists, cut encoding otherwise
        lits = list(lits)
        while len(lits) > 8:
            t = new()
            head = lits[:3] + [t]
            for i in range(4):
                for j in range(i + 1, 4):
                    add([-head[i], -head[j]])
            lits = [-t] + lits[3:]
        for i in range(len(lits)):
            for j in range(i + 1, len(lits)):
                add([-lits[i], -lits[j]])

    def at_most(lits, s):
        # Sinz sequential counter: at most s of lits are true (s >= 1)
        L = len(lits)
        if L <= s:
            return
        prev = None
        for i in range(L):
            a = lits[i]
            if prev is not None:
                add([-a, -prev[s - 1]])
            if i == L - 1:
                break
            cur = [new() for _ in range(s)]
            add([-a, cur[0]])
            if prev is not None:
                for j in range(s):
                    add([-prev[j], cur[j]])
                for j in range(1, s):
                    add([-a, -prev[j - 1], cur[j]])
            prev = cur

    def less(a, b):
        # f(a) < f(b)
        for c in range(m):
            add([-X(a, c)] + [X(b, e) for e in range(c + 1, m)])
            add([-X(b, c)] + [X(a, e) for e in range(c)])

    # ---- distance-2 sets and square-graph neighbourhoods
    d2 = []
    for v in range(n):
        s = set()
        for w in adj[v]:
            s |= adj[w]
        s -= adj[v]
        s.discard(v)
        d2.append(s)
    sq = [adj[v] | d2[v] for v in range(n)]

    # ---- exactly one label per vertex
    for v in range(n):
        row = [X(v, c) for c in range(m)]
        add(row)
        amo(row)

    # ---- core constraints
    for u in range(n):
        for v in sorted(adj[u]):
            if u < v:
                for c in range(m):
                    add([-X(u, c), -X(v, c)])
                    if c + 1 < m:
                        add([-X(u, c), -X(v, c + 1)])
                        add([-X(u, c + 1), -X(v, c)])
        for v in sorted(d2[u]):
            if u < v:
                for c in range(m):
                    add([-X(u, c), -X(v, c)])

    # ---- implied degree units
    for v in range(n):
        d = len(adj[v])
        if d == 0:
            continue
        for c in range(m):
            blocked = 1 + (1 if c > 0 else 0) + (1 if c + 1 < m else 0)
            if d > m - blocked:
                add([-X(v, c)])

    # ---- implied counting clauses on cliques of the square graph
    cliques = set()
    for v in range(n):
        base = adj[v] | {v}
        cliques.add(frozenset(base))
        cand = set(sq[v])
        for w in adj[v]:
            cand &= sq[w]
        K = set(base)
        while cand:
            z = min(cand)
            K.add(z)
            cand &= sq[z]
        cliques.add(frozenset(K))
    S = max(2, m // 4)
    seen = set()
    for K in sorted((sorted(K) for K in cliques), key=lambda t: (-len(t), t)):
        k = len(K)
        if k < 2:
            continue
        if k >= m:
            # m pairwise-distinct labels out of m: every label is used
            K = tuple(K[:m])
            if K in seen:
                continue
            seen.add(K)
            for c in range(m):
                add([X(v, c) for v in K])
        elif m - k <= S:
            # at most m-k labels are unused by the clique
            unused = []
            for c in range(m):
                u = new()
                unused.append(-u)
                add([-u] + [X(v, c) for v in K])
            at_most(unused, m - k)

    # ---- symmetry breaking: twins (same open or same closed neighbourhood)
    groups = {}
    for v in range(n):
        if adj[v]:
            groups.setdefault((0, tuple(sorted(adj[v]))), []).append(v)
            groups.setdefault((1, tuple(sorted(adj[v] | {v}))), []).append(v)
    first = {}
    for key in sorted(groups):
        cls = groups[key]
        if len(cls) < 2:
            continue
        for a, b in zip(cls, cls[1:]):
            less(a, b)
        for w in cls:
            first[w] = cls[0]

    # ---- symmetry breaking: label reversal, once per connected component
    comp = [-1] * n
    for r in range(n):
        if comp[r] < 0:
            comp[r] = r
            stack = [r]
            while stack:
                a = stack.pop()
                for b in adj[a]:
                    if comp[b] < 0:
                        comp[b] = r
                        stack.append(b)
    best = {}
    for v in range(n):
        key = (len(sq[v]), len(adj[v]), -v)
        r = comp[v]
        if r not in best or key > best[r][0]:
            best[r] = (key, v)
    for r in sorted(best):
        v0 = best[r][1]
        v0 = first.get(v0, v0)  # smallest-labelled member of its twin class
        for c in range(span // 2 + 1, m):
            add([-X(v0, c)])

    return nv[0], clauses, meta


def decode(model_lits, instance, meta):
    n = int(meta.get("n", instance.get("n", 0)))
    m = int(meta.get("m", int(instance.get("span", -1)) + 1))
    pos = set(l for l in model_lits if l > 0)
    labeling = []
    for v in range(n):
        f = 0
        for c in range(m):
            if v * m + c + 1 in pos:
                f = c
                break
        labeling.append(f)
    return {"labeling": labeling}
