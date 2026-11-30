"""SAT encoder for L(2,1)-labeling (family `l21_labeling`).

Variables
  x[v][c] (c in 0..span)  : f(v) == c          (direct encoding)
  o[v][c] (c in 1..span)  : f(v) >= c          (order / ladder encoding)
  plus auxiliary sequential-counter variables for large neighbourhoods.

Constraints
  * ladder channelling x <-> o (gives exactly-one) + explicit at-least-one
  * edge (u,v): forbid |f(u)-f(v)| <= 1 (binary clauses on x) plus implied
    arc-consistency clauses  x[v][c] -> (f(u) <= c-2  or  f(u) >= c+2)
  * distance-2 pairs: f(u) != f(w) (pairwise, or a sequential AMO per label
    over N(v) when the neighbourhood is large)
  * implied star clauses: the d neighbours of v take d distinct labels outside
    [f(v)-1, f(v)+1]; if fewer than d such labels exist the label of v is
    impossible, if exactly d exist every one of them is used by a neighbour.
  * sound symmetry breaking:
      - false twins (identical non-empty open neighbourhoods) are
        interchangeable -> strictly increasing labels by vertex index
      - label reversal f -> span - f: a max-degree class representative `a`
        gets f(a) <= span//2, and if f(a) == span/2 a neighbouring class
        representative `b` gets f(b) <= span/2.
"""

_T = object()  # constant true
_F = object()  # constant false
_PAIRWISE_MAX_DEG = 12


def _graph(instance):
    n = int(instance.get("n", 0) or 0)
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
    meta = {"n": n, "span": span}
    if n == 0:
        return 0, [], meta
    if span < 0:
        return 1, [[1], [-1]], meta

    K = span + 1
    obase = n * K
    clauses = []
    app = clauses.append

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
        else:  # an implied empty clause: instance is infeasible
            app([1])
            app([-1])

    # ---- domain: ladder channelling + at-least-one -------------------
    for v in range(n):
        b = v * K + 1
        o = obase + v * span
        app(list(range(b, b + K)))
        for c in range(1, span):
            app([-(o + c + 1), o + c])
        for c in range(K):
            x = b + c
            lo, hi = GE(v, c), GE(v, c + 1)
            add(-x, lo)
            add(-x, neg(hi))
            add(neg(lo), hi, x)

    # ---- distance-1 constraints ---------------------------------------
    for u in range(n):
        bu = u * K + 1
        for v in sorted(adj[u]):
            if v < u:
                continue
            bv = v * K + 1
            for c in range(K):
                app([-(bu + c), -(bv + c)])
                if c < span:
                    app([-(bu + c), -(bv + c + 1)])
                    app([-(bu + c + 1), -(bv + c)])
                # implied, arc-consistent via order literals
                add(-(bv + c), neg(GE(u, c - 1)), GE(u, c + 2))
                add(-(bu + c), neg(GE(v, c - 1)), GE(v, c + 2))

    # ---- distance-2 constraints (neighbours of a vertex all differ) ---
    nv = obase + n * span
    seen = set()
    nbs = [sorted(s) for s in adj]
    for v in range(n):
        nb = nbs[v]
        d = len(nb)
        if d < 2:
            continue
        if d <= _PAIRWISE_MAX_DEG:
            for i in range(d):
                p = nb[i]
                ap = adj[p]
                bp = p * K + 1
                for j in range(i + 1, d):
                    w = nb[j]
                    if w in ap or (p, w) in seen:
                        continue
                    seen.add((p, w))
                    bw = w * K + 1
                    for c in range(K):
                        app([-(bp + c), -(bw + c)])
        else:
            for c in range(K):
                lits = [u * K + 1 + c for u in nb]
                for i in range(d - 1):
                    s = nv + i + 1
                    app([-lits[i], s])
                    app([-lits[i + 1], -s])
                    if i:
                        app([-(s - 1), s])
                nv += d - 1

    # ---- implied star (pigeonhole) clauses ----------------------------
    for v in range(n):
        nb = nbs[v]
        d = len(nb)
        if not d:
            continue
        bv = v * K + 1
        for c in range(K):
            blocked = min(span, c + 1) - max(0, c - 1) + 1
            free = K - blocked
            if free < d:
                app([-(bv + c)])
            elif free == d:
                for l in range(K):
                    if abs(l - c) >= 2:
                        app([-(bv + c)] + [u * K + 1 + l for u in nb])

    # ---- symmetry breaking: false twins --------------------------------
    groups = {}
    for v in range(n):
        if adj[v]:
            groups.setdefault(frozenset(adj[v]), []).append(v)
    rep = list(range(n))
    for cls in groups.values():
        for i in range(1, len(cls)):
            u, w = cls[i - 1], cls[i]
            rep[w] = cls[0]
            for c in range(K):  # f(u) >= c  ->  f(w) >= c + 1
                add(neg(GE(u, c)), GE(w, c + 1))

    # ---- symmetry breaking: label reversal -----------------------------
    deg = [len(s) for s in adj]
    a = min((v for v in range(n) if rep[v] == v), key=lambda v: (-deg[v], v))
    m = span // 2
    add(neg(GE(a, m + 1)))
    if span % 2 == 0 and adj[a]:
        b = min((rep[u] for u in adj[a]), key=lambda v: (-deg[v], v))
        add(-(a * K + 1 + m), neg(GE(b, m + 1)))

    return nv, clauses, meta


def decode(model_lits, instance, meta):
    n = int(meta.get("n", 0))
    span = int(meta.get("span", -1))
    if n == 0:
        return {"labeling": []}
    if span < 0:
        return {"labeling": [0] * n}
    K = span + 1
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
