"""SAT encoder for L(2,1)-labeling (family `l21_labeling`), stdlib only.

Variables
  x[v][c] (c in 0..span) : f(v) == c   (direct),   id = v*K + c + 1, K = span + 1
  o[v][c] (c in 1..span) : f(v) >= c   (order),    id = n*K + v*span + c
  plus auxiliary counter variables.
Core constraints (sufficient for soundness of decode)
  * ladder channelling x <-> o (exactly one label) + explicit at-least-one
  * edge (u,v): binary clauses forbidding |f(u)-f(v)| <= 1
  * all neighbours of a vertex get pairwise distinct labels (covers distance 2)
Implied strengthening (true in every valid labeling)
  * edge arc-consistency via order literals: x[v][c] -> f(u) <= c-2 or f(u) >= c+2
  * star rule: the d neighbours of v use d distinct labels outside [f(v)-1, f(v)+1]
    (unit pruning; if exactly d such labels exist each one is used by a neighbour)
  * Hall-style counting: a set S of pairwise-distinct vertices (a neighbourhood or
    a clique of the square graph) leaves at most K-|S| labels unused
Symmetry breaking (solution preserving, see comments)
  * false twins (equal non-empty open neighbourhoods): increasing labels by index
  * label reversal f -> span-f, once per connected component, on the
    smallest-label twin representative `a` of maximum degree, with a tie-break
    on a neighbouring representative when f(a) == span/2.
"""

_T = object()  # constant true
_F = object()  # constant false
PAIRWISE_MAX_DEG = 16   # pairwise neighbourhood all-different up to this degree
STAR_SLACK = 5          # counting on N(v) when 2 <= K - deg(v) <= this
CLIQUE_SLACK = 3        # counting on square-graph cliques when K - |C| <= this
MAX_CLIQUE_SEEDS = 2000


def _graph(instance):
    n = max(int(instance.get("n", 0) or 0), 0)
    span = instance.get("span", -1)
    span = -1 if span is None else int(span)
    adj = [set() for _ in range(n)]
    for e in instance.get("edges") or []:
        u, v = int(e[0]), int(e[1])
        if u != v and 0 <= u < n and 0 <= v < n:
            adj[u].add(v)
            adj[v].add(u)
    return n, span, adj


def encode(instance):
    n, span, adj = _graph(instance)
    K = span + 1
    meta = {"n": n, "K": K}
    if n == 0:
        return 1, [[1]], meta
    if span < 0:
        return 1, [[1], [-1]], meta
    nbs = [sorted(s) for s in adj]
    deg = [len(s) for s in nbs]
    obase = n * K
    nv = [obase + n * span]
    clauses = []
    app = clauses.append

    def new():
        nv[0] += 1
        return nv[0]

    def GE(v, c):
        """Literal (or constant) for f(v) >= c."""
        if c <= 0:
            return _T
        if c > span:
            return _F
        return obase + v * span + c

    def neg(l):
        if l is _T:
            return _F
        if l is _F:
            return _T
        return -l

    def add(*lits):
        out = []
        for l in lits:
            if l is _T:
                return
            if l is not _F:
                out.append(l)
        if out:
            app(out)
        else:  # implied empty clause (never expected): instance infeasible
            app([1])
            app([-1])

    def atmost(lits, k):
        # Sinz sequential counter: at most k (k >= 1) of lits are true
        prev = []
        last = len(lits) - 1
        for i, z in enumerate(lits):
            if len(prev) == k:
                app([-z, -prev[k - 1]])
            if i == last:
                break
            cur = [new() for _ in range(min(i + 1, k))]
            for j in range(len(cur)):
                if j < len(prev):
                    app([-prev[j], cur[j]])
                if j == 0:
                    app([-z, cur[0]])
                else:
                    app([-z, -prev[j - 1], cur[j]])
            prev = cur

    done = set()

    def alldiff(S, lim):
        # S: vertices with pairwise distinct labels -> at most K-|S| labels unused
        s = K - len(S)
        key = tuple(S)
        if s < 0 or s > lim or key in done:
            return
        done.add(key)
        zs = []
        for c in range(K):
            lits = [u * K + 1 + c for u in S]
            if s == 0:
                app(lits)
            else:
                t = new()  # t -> label c is used inside S
                app([-t] + lits)
                zs.append(-t)
        if s:
            atmost(zs, s)

    # ---- domain: ladder channelling + at-least-one ----------------------
    for v in range(n):
        b = v * K + 1
        o = obase + v * span
        app(list(range(b, b + K)))
        for c in range(1, span):
            app([-(o + c + 1), o + c])
        for c in range(K):
            lo, hi = GE(v, c), GE(v, c + 1)
            add(-(b + c), lo)
            add(-(b + c), neg(hi))
            add(neg(lo), hi, b + c)

    # ---- distance-1 constraints -----------------------------------------
    for u in range(n):
        bu = u * K + 1
        for v in nbs[u]:
            if v < u:
                continue
            bv = v * K + 1
            for c in range(K):
                app([-(bu + c), -(bv + c)])
                if c < span:
                    app([-(bu + c), -(bv + c + 1)])
                    app([-(bu + c + 1), -(bv + c)])
                add(-(bv + c), neg(GE(u, c - 1)), GE(u, c + 2))
                add(-(bu + c), neg(GE(v, c - 1)), GE(v, c + 2))

    # ---- neighbours of a vertex all differ (distance-2 constraints) -----
    sq = [set(s) for s in adj]  # (sub)graph of the square graph
    for v in range(n):
        nb = nbs[v]
        d = deg[v]
        if d < 2:
            continue
        if d <= PAIRWISE_MAX_DEG:
            for i in range(d):
                p = nb[i]
                sp = sq[p]
                bp = p * K + 1
                for j in range(i + 1, d):
                    w = nb[j]
                    if w in sp:  # adjacent (edge clauses) or already emitted
                        continue
                    sp.add(w)
                    sq[w].add(p)
                    bw = w * K + 1
                    for c in range(K):
                        app([-(bp + c), -(bw + c)])
        else:
            for c in range(K):  # sequential at-most-one per label over N(v)
                prev = 0
                for i in range(d - 1):
                    s = new()
                    app([-(nb[i] * K + 1 + c), s])
                    app([-(nb[i + 1] * K + 1 + c), -s])
                    if prev:
                        app([-prev, s])
                    prev = s

    # ---- implied star rule and neighbourhood counting -------------------
    for v in range(n):
        nb = nbs[v]
        d = deg[v]
        if not d:
            continue
        bv = v * K + 1
        for c in range(K):
            free = K - (min(span, c + 1) - max(0, c - 1) + 1)
            if free < d:
                app([-(bv + c)])
            elif free == d:
                for l in range(K):
                    if abs(l - c) >= 2:
                        app([-(bv + c)] + [u * K + 1 + l for u in nb])
        if d >= 2 and K - d >= 2:
            alldiff(nb, STAR_SLACK)

    # ---- implied counting on square-graph cliques extending N[v] --------
    order = sorted(range(n), key=lambda v: (-len(sq[v]), v))
    for v in order[:MAX_CLIQUE_SEEDS]:
        if len(sq[v]) + 1 < K - CLIQUE_SLACK:
            break
        cand = set(sq[v])
        for w in nbs[v]:
            cand &= sq[w]
        if not cand:
            continue  # nothing beyond the closed neighbourhood (star rule)
        C = set(nbs[v])
        C.add(v)
        for w in sorted(cand, key=lambda w: (-len(sq[w]), w)):
            if w in cand:
                C.add(w)
                cand &= sq[w]
        alldiff(sorted(C)[:K], CLIQUE_SLACK)

    # ---- symmetry breaking: false twins ---------------------------------
    # Twins are pairwise at distance exactly 2 and have identical distances
    # to all other vertices, so their (distinct) labels may be sorted.
    rep = list(range(n))
    if span >= 1:
        groups = {}
        for v in range(n):
            if deg[v]:
                groups.setdefault(tuple(nbs[v]), []).append(v)
        for cls in groups.values():
            for i in range(1, len(cls)):
                u, w = cls[i - 1], cls[i]
                rep[w] = cls[0]
                for c in range(K):  # f(u) >= c -> f(w) >= c + 1
                    add(neg(GE(u, c)), GE(w, c + 1))

    # ---- symmetry breaking: label reversal per connected component ------
    # `a` carries the minimum label of its twin class; either the labeling or
    # its reversal (restricted to the component) has that minimum <= span//2.
    # If it equals span/2 then |class| == 1 can be assumed, f(a) is fixed by
    # reversal, and one of the two orientations puts min(class of b) <= span/2.
    comp = [-1] * n
    m = span // 2
    for r in range(n):
        if comp[r] >= 0:
            continue
        comp[r] = r
        stack = [r]
        members = [r]
        while stack:
            p = stack.pop()
            for q in nbs[p]:
                if comp[q] < 0:
                    comp[q] = r
                    stack.append(q)
                    members.append(q)
        a = min((v for v in members if rep[v] == v), key=lambda v: (-deg[v], v))
        add(neg(GE(a, m + 1)))
        if span % 2 == 0 and deg[a]:
            b = min((rep[u] for u in nbs[a]), key=lambda v: (-deg[v], v))
            add(-(a * K + 1 + m), neg(GE(b, m + 1)))

    return nv[0], clauses, meta


def decode(model_lits, instance, meta):
    meta = meta or {}
    n = int(meta.get("n", instance.get("n", 0)) or 0)
    if n <= 0:
        return {"labeling": []}
    if "K" in meta:
        K = int(meta["K"])
    else:
        K = int(instance.get("span", -1)) + 1
    pos = set(l for l in model_lits if l > 0)
    labeling = []
    for v in range(n):
        b = v * K + 1
        f = 0
        for c in range(K):
            if b + c in pos:
                f = c
                break
        labeling.append(f)
    return {"labeling": labeling}
