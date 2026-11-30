"""Sound SAT encoder for list coloring (direct encoding + color-class symmetry breaking).

Variables: x[v][c] for every vertex v and every color c kept in its list.
Clauses:
  * ALO  : every vertex takes at least one of its colors,
  * AMO  : at most one color per vertex (pairwise, commander split for long lists),
  * EDGE : (-x[u][c] v -x[v][c]) for every edge and every shared color,
  * SYM  : value-precedence symmetry breaking between interchangeable colors.

Symmetry breaking (provably sound): inside one connected component, two colors
are interchangeable iff exactly the same vertices of the component allow them.
Permuting the colors of such a class on that component maps solutions to
solutions, and classes act on disjoint color sets, so every solvable instance
has a solution in which, for every class {c_0 < c_1 < ...} and a fixed vertex
order of the class (greedy clique first, then max-cardinality order), the first
occurrence of c_j precedes the first occurrence of c_{j+1}.  Consequences:
  * the i-th vertex of the order never uses c_j with j > i (lists are shrunk),
  * x[v_i][c_{j+1}] -> OR_{i' < i} x[v_i'][c_j]   (chained with auxiliaries).
decode() only relies on ALO + EDGE clauses, so every model yields a valid witness.
"""
import heapq


def _pairwise(lits, clauses):
    for i in range(len(lits)):
        for j in range(i + 1, len(lits)):
            clauses.append([-lits[i], -lits[j]])


def _amo(lits, clauses, nv):
    """At-most-one over lits; returns the updated variable counter."""
    lits = list(lits)
    while len(lits) > 6:
        nv += 1  # commander y: AMO(l1,l2,l3,y) and AMO(-y, rest)
        _pairwise(lits[:3] + [nv], clauses)
        lits = [-nv] + lits[3:]
    _pairwise(lits, clauses)
    return nv


def _order(S, adj, limit):
    """First `limit` vertices of: greedy clique of G[S], then max-cardinality order."""
    deg = {v: len(adj[v] & S) for v in S}
    starts = sorted(S, key=lambda v: (-deg[v], v))[:10]
    best = []
    for s in starts:
        cl, cand = [s], adj[s] & S
        while cand:
            if len(cand) <= 120:
                v = min(cand, key=lambda w: (-len(adj[w] & cand), -deg[w], w))
            else:
                v = min(cand, key=lambda w: (-deg[w], w))
            cl.append(v)
            cand = cand & adj[v]
        if len(cl) > len(best):
            best = cl
    cnt = dict.fromkeys(S, 0)
    placed, order = set(), []
    heap = [(0, -deg[v], v) for v in S]
    heapq.heapify(heap)

    def place(v):
        placed.add(v)
        order.append(v)
        for w in adj[v]:
            if w in cnt and w not in placed:
                cnt[w] += 1
                heapq.heappush(heap, (-cnt[w], -deg[w], w))

    for v in best[:limit]:
        place(v)
    while heap and len(order) < limit:
        c, _, v = heapq.heappop(heap)
        if v not in placed and -c == cnt[v]:
            place(v)
    return order


def encode(instance: dict) -> tuple:
    n = int(instance.get("n", 0) or 0)
    if n <= 0:
        return 1, [[1]], {"vars": [], "cols": []}
    raw = instance.get("lists") or []
    L = [sorted(set(raw[v] or [])) if v < len(raw) else [] for v in range(n)]
    bad = any(not l for l in L)  # a vertex without any allowed color
    edges = set()
    for e in instance.get("edges") or []:
        u, v = int(e[0]), int(e[1])
        if u == v:
            bad = True  # self-loop can never be properly colored
            continue
        if u > v:
            u, v = v, u
        if u < 0 or v >= n:
            continue
        edges.add((u, v))
    if bad:
        return 1, [[1], [-1]], {"vars": [], "cols": [], "unsat": True}
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)

    # ---- interchangeable color classes per connected component ----
    ban = [set() for _ in range(n)]
    chains = []
    seen = [False] * n
    for s in range(n):
        if seen[s]:
            continue
        seen[s] = True
        comp, stack = [s], [s]
        while stack:
            u = stack.pop()
            for w in adj[u]:
                if not seen[w]:
                    seen[w] = True
                    comp.append(w)
                    stack.append(w)
        comp.sort()
        occ = {}
        for v in comp:
            for c in L[v]:
                occ.setdefault(c, []).append(v)
        groups = {}
        for c in sorted(occ):
            groups.setdefault(tuple(occ[c]), []).append(c)
        for vs, cs in groups.items():
            m = len(cs)
            if m < 2:
                continue
            order = _order(set(vs), adj, min(len(vs), 10 * m + 100))
            for i, v in enumerate(order[:m - 1]):
                ban[v].update(cs[i + 1:])  # i-th vertex uses only cs[0..i]
            chains.append((order, cs))

    # ---- variables ----
    nv = 0
    X, cols, vars = [], [], []
    for v in range(n):
        cs = [c for c in L[v] if c not in ban[v]]
        ids = list(range(nv + 1, nv + len(cs) + 1))
        nv += len(cs)
        cols.append(cs)
        vars.append(ids)
        X.append(dict(zip(cs, ids)))

    clauses = []
    # ---- at least one / at most one color per vertex ----
    for v in range(n):
        clauses.append(list(vars[v]))
    for v in range(n):
        nv = _amo(vars[v], clauses, nv)

    # ---- edge conflicts ----
    for u, v in sorted(edges):
        a, b = X[u], X[v]
        if len(a) > len(b):
            a, b = b, a
        for c, x in a.items():
            y = b.get(c)
            if y:
                clauses.append([-x, -y])

    # ---- value precedence inside each interchangeable class ----
    for order, cs in chains:
        last = len(order) - 1
        for j in range(len(cs) - 1):
            prev = 0  # literal: "cs[j] is used by an earlier vertex of the order"
            for i, v in enumerate(order):
                a = X[v].get(cs[j])
                b = X[v].get(cs[j + 1])
                if b is not None:
                    clauses.append([-b, prev] if prev else [-b])
                if a is not None and i < last:
                    if not prev:
                        prev = a
                    else:
                        nv += 1  # nv -> prev v a   (one-sided prefix-OR)
                        clauses.append([-nv, prev, a])
                        prev = nv

    return nv, clauses, {"vars": vars, "cols": cols}


def decode(model_lits: list, instance: dict, meta: dict) -> dict:
    pos = set(l for l in model_lits if l > 0)
    coloring = []
    for ids, cs in zip(meta.get("vars", []), meta.get("cols", [])):
        col = None
        for x, c in zip(ids, cs):
            if x in pos:
                col = c
                break
        if col is None:
            col = cs[0] if cs else 0
        coloring.append(col)
    return {"coloring": coloring}
