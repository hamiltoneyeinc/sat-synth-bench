"""SAT encoder for list_coloring: direct encoding on a peeled kernel with sound symmetry breaking.

Pipeline (all polynomial-time, no search):
  1. Drop edges whose endpoint lists are disjoint (they can never conflict).
  2. Peel vertices that can always be coloured last: fewer live neighbours than
     list colours, or a list colour no live neighbour can use. decode() colours
     them greedily in reverse removal order. The kernel is an induced
     sub-instance, so kernel SAT <=> instance SAT.
  3. Symmetry breaking: colours contained in exactly the same kernel lists are
     interchangeable. For such a class c_1 < ... < c_m and any vertex sequence
     q_1, q_2, ..., relabelling the class by order of first use lets us forbid
     c_j for q_i whenever j > i. Classes are permuted independently, so the
     restrictions combine soundly. Sequences start with a greedy clique.
  4. Direct encoding: ALO + AMO per vertex, one binary clause per edge and
     shared colour.
"""


def _prep(instance):
    n = int(instance.get("n", 0) or 0)
    raw = instance.get("lists") or []
    lists = []
    for v in range(n):
        src = raw[v] if v < len(raw) else []
        lists.append(sorted(set(int(c) for c in src)))
    lsets = [set(l) for l in lists]
    adj = [set() for _ in range(n)]
    bad = False
    for e in instance.get("edges") or []:
        u, v = int(e[0]), int(e[1])
        if u == v:
            bad = True  # a self-loop can never be properly coloured
        elif not lsets[u].isdisjoint(lsets[v]):
            adj[u].add(v)
            adj[v].add(u)
    return n, lists, adj, bad


def _peel(n, lists, adj):
    """Iteratively remove vertices that are always colourable after the rest."""
    adjl = [sorted(a) for a in adj]
    cnt = []
    for v in range(n):
        cv = dict.fromkeys(lists[v], 0)
        for u in adjl[v]:
            for c in lists[u]:
                if c in cv:
                    cv[c] += 1
        cnt.append(cv)
    deg = [len(a) for a in adjl]
    alive = [True] * n
    queued = [False] * n
    stack = []
    for v in range(n):
        if deg[v] < len(lists[v]) or 0 in cnt[v].values():
            queued[v] = True
            stack.append(v)
    order = []
    while stack:
        v = stack.pop()
        alive[v] = False
        order.append(v)
        lv = lists[v]
        for u in adjl[v]:
            if alive[u]:
                deg[u] -= 1
                cu = cnt[u]
                hit = deg[u] < len(lists[u])
                for c in lv:
                    if c in cu:
                        cu[c] -= 1
                        if cu[c] == 0:
                            hit = True
                if hit and not queued[u]:
                    queued[u] = True
                    stack.append(u)
    return alive, order


def _symmetry(n, lists, kadj, alive):
    """Return per-vertex sets of colours that may be forbidden w.l.o.g."""
    occ = {}
    for v in range(n):
        if alive[v]:
            for c in lists[v]:
                occ.setdefault(c, []).append(v)
    groups = {}
    for c in sorted(occ):
        groups.setdefault(tuple(occ[c]), []).append(c)
    forbid = [set() for _ in range(n)]
    for sig, cls in groups.items():
        m = len(cls)
        if m < 2:
            continue
        members = set(sig)
        rank = sorted(sig, key=lambda x: (-len(kadj[x]), x))
        best = []
        for s in rank[:8]:
            cl = [s]
            cand = kadj[s] & members
            while cand:
                w = max(cand, key=lambda x: (len(kadj[x]), -x))
                cl.append(w)
                cand &= kadj[w]
            if len(cl) > len(best):
                best = cl
        inb = set(best)
        seq = (best + [x for x in rank if x not in inb])[:m - 1]
        for i, v in enumerate(seq):
            forbid[v].update(cls[i + 1:])
    return forbid


def _amo(xs, clauses, nv):
    """At-most-one: pairwise for <= 6 literals, else Heule split with aux vars."""
    xs = list(xs)
    while len(xs) > 6:
        nv += 1
        head = xs[:3] + [nv]
        for i in range(4):
            for j in range(i + 1, 4):
                clauses.append([-head[i], -head[j]])
        xs = [-nv] + xs[3:]
    k = len(xs)
    for i in range(k):
        for j in range(i + 1, k):
            clauses.append([-xs[i], -xs[j]])
    return nv


def encode(instance):
    n, lists, adj, bad = _prep(instance)
    if n == 0:
        return 1, [[1]], {"order": [], "base": [], "cols": []}
    if bad or any(not l for l in lists):
        # Degenerate: a vertex with an empty list (or a self-loop) => UNSAT.
        meta = {"order": [], "base": [0] * n, "cols": [[] for _ in range(n)]}
        return 1, [[1], [-1]], meta

    alive, order = _peel(n, lists, adj)
    if not any(alive):
        # Never short-circuit to a trivial CNF: encode the full instance.
        alive, order = [True] * n, []
    kadj = [set() for _ in range(n)]
    for v in range(n):
        if alive[v]:
            kadj[v] = set(u for u in adj[v] if alive[u])

    forbid = _symmetry(n, lists, kadj, alive)

    # Low-degree vertices first so the dense core gets the highest indices.
    kern = sorted((v for v in range(n) if alive[v]),
                  key=lambda x: (len(kadj[x]), x))
    base = [0] * n
    cols = [[] for _ in range(n)]
    var = [None] * n
    clauses = []
    nv = 0
    for v in kern:
        fb = forbid[v]
        cl = [c for c in lists[v] if c not in fb]
        cols[v] = cl
        base[v] = nv + 1
        xs = [nv + 1 + i for i in range(len(cl))]
        var[v] = dict(zip(cl, xs))
        nv += len(cl)
        clauses.append(xs)              # at least one colour
        nv = _amo(xs, clauses, nv)      # at most one colour

    for v in kern:
        dv = var[v]
        for u in sorted(kadj[v]):
            if u > v:
                du = var[u]
                for c, x in dv.items():
                    y = du.get(c)
                    if y:
                        clauses.append([-x, -y])

    meta = {"order": order, "base": base, "cols": cols}
    return nv, clauses, meta


def decode(model_lits, instance, meta):
    n = int(instance.get("n", 0) or 0)
    if n == 0:
        return {"coloring": []}
    raw = instance.get("lists") or []
    lists = []
    for v in range(n):
        src = raw[v] if v < len(raw) else []
        lists.append(sorted(set(int(c) for c in src)))
    adj = [[] for _ in range(n)]
    for e in instance.get("edges") or []:
        u, v = int(e[0]), int(e[1])
        if u != v:
            adj[u].append(v)
            adj[v].append(u)

    pos = set(l for l in model_lits if l > 0)
    base, cols, order = meta["base"], meta["cols"], meta["order"]
    col = [None] * n
    for v in range(n):
        cl = cols[v]
        if cl:
            b = base[v]
            for i, c in enumerate(cl):
                if b + i in pos:
                    col[v] = int(c)
                    break
    # Peeled vertices: reverse removal order guarantees a free colour.
    for v in reversed(order):
        used = set(col[u] for u in adj[v] if col[u] is not None)
        for c in lists[v]:
            if c not in used:
                col[v] = c
                break
    for v in range(n):
        if col[v] is None:
            col[v] = lists[v][0] if lists[v] else 0
    return {"coloring": col}
