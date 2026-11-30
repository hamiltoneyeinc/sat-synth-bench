"""SAT encoder for list_coloring (pure stdlib, deterministic).

Encoding (direct / one-hot):
  * x[v][c] for every kernel vertex v and every colour c still allowed for v
  * ALO + AMO per vertex, binary conflict clause per edge and shared colour

Sound polynomial-time reductions (no search):
  1. Kernelisation: a vertex v is peeled when it can always be coloured after
     the rest: either fewer remaining neighbours share a colour with v than
     |L(v)|, or some colour of L(v) is in no remaining neighbour's list.
     decode() re-inserts peeled vertices greedily in reverse order.
  2. Colour symmetry: two colours occurring in exactly the same kernel lists
     are interchangeable, so any solution may be relabelled inside such a class
     by order of first appearance along a fixed vertex sequence v_1, v_2, ...
     Hence (a) v_i may only use the first i colours of the class (list
     pruning) and (b) colour c_{j+1} at v_i requires c_j at some earlier v_t
     (value precedence, chained auxiliary variables).  Classes are disjoint,
     so the per-class relabellings are independent.
"""


def _amo(lits, clauses, nv):
    """At-most-one: pairwise for small sets, Heule splitting otherwise."""
    while len(lits) > 6:
        nv += 1
        head = lits[:3] + [nv]
        for i in range(4):
            for j in range(i + 1, 4):
                clauses.append([-head[i], -head[j]])
        lits = [-nv] + lits[3:]
    for i in range(len(lits)):
        for j in range(i + 1, len(lits)):
            clauses.append([-lits[i], -lits[j]])
    return nv


def _order(S, adj, deg, limit):
    """Vertex sequence in G[S]: greedy clique, then max-adjacency fill."""
    sset = set(S)
    best = []
    for s in sorted(S, key=lambda v: (-deg[v], v))[:24]:
        clq = [s]
        cand = adj[s] & sset
        while cand:
            if len(cand) <= 48:
                u = max(cand, key=lambda w: (len(adj[w] & cand), deg[w], -w))
            else:
                u = max(cand, key=lambda w: (deg[w], -w))
            clq.append(u)
            cand = cand & adj[u]
        if len(clq) > len(best):
            best = clq
    order = best[:limit]
    inord = set(order)
    score = {}
    for v in S:
        if v not in inord:
            score[v] = 0
    for u in order:
        for w in adj[u]:
            if w in score:
                score[w] += 1
    while len(order) < limit and score:
        u = max(score, key=lambda w: (score[w], deg[w], -w))
        del score[u]
        order.append(u)
        for w in adj[u]:
            if w in score:
                score[w] += 1
    return order


def encode(instance):
    n = int(instance.get("n", 0) or 0)
    if n <= 0:
        return 1, [[1]], {"kern": [], "peel": []}
    raw = instance.get("lists") or []
    L = [sorted(set(int(c) for c in raw[v])) if v < len(raw) else []
         for v in range(n)]
    adj = [set() for _ in range(n)]
    loop = False
    for e in instance.get("edges") or []:
        u, w = int(e[0]), int(e[1])
        if u == w:
            loop = True
        else:
            adj[u].add(w)
            adj[w].add(u)
    if loop or any(not l for l in L):
        # degenerate: a vertex without any allowed colour (or a self-loop)
        return 1, [[1], [-1]], {"kern": [], "peel": []}

    # ---- 1. kernelisation (peel vertices that are always colourable) ----
    Ls = [set(l) for l in L]
    nb = [0] * n
    cnt = [dict.fromkeys(l, 0) for l in L]
    for v in range(n):
        cv = cnt[v]
        for w in adj[v]:
            com = Ls[v] & Ls[w]
            if com:
                nb[v] += 1
                for c in com:
                    cv[c] += 1

    def free(v):
        return nb[v] < len(L[v]) or 0 in cnt[v].values()

    alive = [True] * n
    peel = []
    stack = [v for v in range(n) if free(v)]
    while stack:
        v = stack.pop()
        if not alive[v]:
            continue
        alive[v] = False
        peel.append(v)
        for w in sorted(adj[v]):
            if alive[w]:
                com = Ls[v] & Ls[w]
                if com:
                    nb[w] -= 1
                    cw = cnt[w]
                    for c in com:
                        cw[c] -= 1
                    if free(w):
                        stack.append(w)
    if len(peel) == n:
        # everything peels: keep a genuine CNF of the full instance instead
        peel, alive = [], [True] * n

    K = [v for v in range(n) if alive[v]]
    kset = set(K)
    kadj = [adj[v] & kset if alive[v] else set() for v in range(n)]
    deg = [len(s) for s in kadj]

    # ---- 2. interchangeable colour classes and symmetry breaking ----
    occ = {}
    for v in K:
        for c in L[v]:
            occ.setdefault(c, []).append(v)
    groups = {}
    for c in sorted(occ):
        groups.setdefault(tuple(occ[c]), []).append(c)
    ban = [set() for _ in range(n)]
    sym = []
    for S, cols in groups.items():
        m = len(cols)
        if m < 2:
            continue
        order = _order(list(S), kadj, deg, min(len(S), 3 * m + 8))
        for i in range(min(len(order), m - 1)):
            ban[order[i]].update(cols[i + 1:])
        sym.append((cols, order))

    # ---- 3. variables (high-degree vertices get the highest indices) ----
    nv = 0
    var = {}
    kern = []
    for v in sorted(K, key=lambda t: (deg[t], t)):
        cols = [c for c in L[v] if c not in ban[v]]
        var[v] = {c: nv + 1 + i for i, c in enumerate(cols)}
        kern.append([v, nv + 1, cols])
        nv += len(cols)

    # ---- 4. clauses ----
    clauses = []
    for v, base, cols in kern:
        lits = list(range(base, base + len(cols)))
        clauses.append(lits)
        nv = _amo(lits, clauses, nv)
    for u in K:
        vu = var[u]
        for w in sorted(kadj[u]):
            if u < w:
                vw = var[w]
                for c in vu:
                    if c in vw:
                        clauses.append([-vu[c], -vw[c]])
    # value precedence inside each interchangeable class
    for cols, order in sym:
        T = len(order)
        for j in range(min(len(cols) - 1, T - 1)):
            prev = var[order[j]][cols[j]]  # "cols[j] used at positions <= i"
            for i in range(j + 1, T):
                xu = var[order[i]]
                clauses.append([-xu[cols[j + 1]], prev])
                if i < T - 1:
                    nv += 1
                    clauses.append([-nv, prev, xu[cols[j]]])
                    prev = nv
    return nv, clauses, {"kern": kern, "peel": peel}


def decode(model_lits, instance, meta):
    n = int(instance.get("n", 0) or 0)
    if n <= 0:
        return {"coloring": []}
    pos = set(l for l in model_lits if l > 0)
    raw = instance.get("lists") or []
    col = [None] * n
    for v, base, cols in meta.get("kern", []):
        for i, c in enumerate(cols):
            if base + i in pos:
                col[v] = int(c)
                break
    adj = [[] for _ in range(n)]
    for e in instance.get("edges") or []:
        u, w = int(e[0]), int(e[1])
        if u != w:
            adj[u].append(w)
            adj[w].append(u)
    # re-insert peeled vertices in reverse removal order (always possible)
    for v in reversed(meta.get("peel", [])):
        used = set(col[w] for w in adj[v] if col[w] is not None)
        for c in raw[v]:
            if int(c) not in used:
                col[v] = int(c)
                break
    for v in range(n):
        if col[v] is None:
            col[v] = int(raw[v][0]) if v < len(raw) and raw[v] else 0
    return {"coloring": col}
