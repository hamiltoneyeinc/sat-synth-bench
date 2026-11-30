"""SAT encoder for list_coloring (pure stdlib, deterministic, polynomial-time, no search).

Pipeline
  1. Kernelisation: singleton lists are propagated (forced colours) and a vertex is peeled
     when its remaining neighbours can never exhaust its list (fewer colour-sharing
     neighbours than colours, or a colour no remaining neighbour owns).  decode()
     re-inserts peeled vertices greedily in reverse order.  If propagation hits a conflict
     or the kernel is empty, the full unreduced instance is encoded instead, so CaDiCaL
     always performs the search and produces the proof.
  2. Direct encoding: x[v][c] for each kept colour; ALO + AMO per vertex; one binary
     clause per (effective edge, shared colour).
  3. Symmetry breaking: inside a connected component of the effective graph (edges whose
     endpoints share a colour), colours owned by exactly the same vertex set are
     interchangeable; permuting them on that component maps solutions to solutions, and
     classes use disjoint colour sets (or disjoint vertex sets), so the relabellings are
     independent.  Along a fixed vertex sequence (greedy clique, then max-adjacency) each
     class {c_0 < c_1 < ...} is relabelled by order of first appearance, hence
       * the i-th vertex of the sequence never uses c_j with j > i (lists are shrunk),
       * x[v_i][c_{j+1}] -> OR_{t < i} x[v_t][c_j]   (one-sided prefix-OR auxiliaries).
decode() relies only on ALO + edge clauses, so every model yields a valid witness.
"""


def _amo(lits, clauses, nv):
    """At-most-one: pairwise for short lists, commander split with aux vars otherwise."""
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


def _reduce(n, adj, lists):
    """Singleton propagation + safe peeling.  Returns None on a propagation conflict."""
    L = [set(l) for l in lists]
    alive = [True] * n
    queued = [True] * n
    fixed, peel = [], []
    stack = list(range(n - 1, -1, -1))
    while stack:
        v = stack.pop()
        queued[v] = False
        if not alive[v]:
            continue
        Lv = L[v]
        nb = [u for u in adj[v] if alive[u]]
        if len(Lv) == 1:
            c = next(iter(Lv))
            alive[v] = False
            fixed.append([v, c])
            for u in nb:
                if c in L[u]:
                    L[u].discard(c)
                    if not L[u]:
                        return None
                    if not queued[u]:
                        queued[u] = True
                        stack.append(u)
            continue
        cnt = 0
        free = set(Lv)
        for u in nb:
            Lu = L[u]
            if not Lv.isdisjoint(Lu):
                cnt += 1
                free -= Lu
        # remaining neighbours can block at most cnt colours and none of `free`
        if cnt < len(Lv) or free:
            alive[v] = False
            peel.append(v)
            for u in nb:
                if not queued[u] and not Lv.isdisjoint(L[u]):
                    queued[u] = True
                    stack.append(u)
    return alive, L, fixed, peel


def _order(S, adj, limit):
    """First `limit` vertices of: greedy clique of G[S], then max-adjacency order."""
    deg = {v: len(adj[v] & S) for v in S}
    heavy = sum(deg.values()) > 200000
    best = []
    for s in sorted(S, key=lambda v: (-deg[v], v))[:(3 if heavy else 16)]:
        cl = [s]
        cand = adj[s] & S
        while cand:
            if heavy or len(cand) > 150:
                w = max(cand, key=lambda x: (deg[x], -x))
            else:
                w = max(cand, key=lambda x: (len(adj[x] & cand), deg[x], -x))
            cl.append(w)
            cand = cand & adj[w]
        if len(cl) > len(best):
            best = cl
    order = best[:limit]
    inq = set(order)
    wt = {}
    for v in order:
        for u in adj[v]:
            if u in S and u not in inq:
                wt[u] = wt.get(u, 0) + 1
    while len(order) < limit:
        if wt:
            v = max(wt, key=lambda x: (wt[x], deg[x], -x))
            del wt[v]
        else:
            v = max(S - inq, key=lambda x: (deg[x], -x))
        order.append(v)
        inq.add(v)
        for u in adj[v]:
            if u in S and u not in inq:
                wt[u] = wt.get(u, 0) + 1
    return order


def encode(instance):
    n = int(instance.get("n", 0) or 0)
    meta = {"kern": [], "fixed": [], "peel": []}
    if n <= 0:
        return 1, [[1]], meta
    raw = instance.get("lists") or []
    lists = [sorted(set(int(c) for c in (raw[v] or []))) if v < len(raw) else []
             for v in range(n)]
    bad = any(not l for l in lists)  # a vertex without any allowed colour
    adj = [set() for _ in range(n)]
    for e in instance.get("edges") or []:
        u, w = int(e[0]), int(e[1])
        if not (0 <= u < n and 0 <= w < n):
            continue
        if u == w:
            bad = True  # a self-loop can never be properly coloured
        else:
            adj[u].add(w)
            adj[w].add(u)
    if bad:
        return 1, [[1], [-1]], meta
    adjl = [sorted(s) for s in adj]

    # ---- 1. kernelisation ----
    red = _reduce(n, adjl, lists)
    if red is None or not any(red[0]):
        # conflict or empty kernel: encode the full instance so the solver does the work
        red = ([True] * n, [set(l) for l in lists], [], [])
    alive, L, fixed, peel = red
    verts = [v for v in range(n) if alive[v]]
    kadj = {}
    for v in verts:
        Lv = L[v]
        kadj[v] = set(u for u in adjl[v] if alive[u] and not Lv.isdisjoint(L[u]))

    # ---- 2. interchangeable colour classes per effective component ----
    comp = {}
    for s in verts:
        if s in comp:
            continue
        comp[s] = s
        st = [s]
        while st:
            x = st.pop()
            for y in kadj[x]:
                if y not in comp:
                    comp[y] = s
                    st.append(y)
    occ = {}
    for v in verts:
        k = comp[v]
        for c in L[v]:
            occ.setdefault((k, c), []).append(v)
    groups = {}  # owner tuple (lies inside one component) -> sorted colours
    for key in sorted(occ):
        groups.setdefault(tuple(occ[key]), []).append(key[1])
    items = [(vs, cs) for vs, cs in groups.items() if len(cs) > 1]
    items.sort(key=lambda t: (-len(t[1]), -len(t[0]), t[0][0], t[1][0]))
    ban = {v: set() for v in verts}
    chains = []
    work = 0
    for vs, cs in items:
        work += len(vs) + sum(len(kadj[v]) for v in vs)
        if work > 3000000:
            break  # breaking only a subset of the classes is still sound
        m = len(cs)
        order = _order(set(vs), kadj, min(len(vs), 6 * m + 30))
        for i, v in enumerate(order[:m - 1]):
            ban[v].update(cs[i + 1:])  # i-th vertex uses only cs[0..i]
        chains.append((order, cs))

    # ---- 3. variables (high-degree vertices get the highest indices) ----
    nv = 0
    var = {}
    kern = []
    for v in sorted(verts, key=lambda t: (len(kadj[t]), t)):
        cols = [c for c in sorted(L[v]) if c not in ban[v]]
        var[v] = dict(zip(cols, range(nv + 1, nv + 1 + len(cols))))
        kern.append([v, nv + 1, cols])
        nv += len(cols)

    # ---- 4. clauses ----
    clauses = []
    for v, base, cols in kern:
        lits = list(range(base, base + len(cols)))
        clauses.append(lits)
        nv = _amo(lits, clauses, nv)
    for u in verts:
        xu = var[u]
        for w in sorted(kadj[u]):
            if u < w:
                xw = var[w]
                for c, a in xu.items():
                    b = xw.get(c)
                    if b:
                        clauses.append([-a, -b])
    # value precedence inside each interchangeable class
    for order, cs in chains:
        last = len(order) - 1
        for j in range(len(cs) - 1):
            prev = 0  # literal: "cs[j] is used by an earlier vertex of the order"
            for i, v in enumerate(order):
                xv = var[v]
                a = xv.get(cs[j])
                b = xv.get(cs[j + 1])
                if b is not None:
                    clauses.append([-b, prev] if prev else [-b])
                if a is not None and i < last:
                    if not prev:
                        prev = a
                    else:
                        nv += 1  # nv -> prev v a   (one-sided prefix-OR)
                        clauses.append([-nv, prev, a])
                        prev = nv
    return nv, clauses, {"kern": kern, "fixed": fixed, "peel": peel}


def decode(model_lits, instance, meta):
    n = int(instance.get("n", 0) or 0)
    if n <= 0:
        return {"coloring": []}
    raw = instance.get("lists") or []
    pos = set(l for l in model_lits if l > 0)
    col = [None] * n
    for v, c in meta.get("fixed", []):
        col[v] = c
    for v, base, cols in meta.get("kern", []):
        col[v] = cols[0]
        for i, c in enumerate(cols):
            if base + i in pos:
                col[v] = c
                break
    peel = meta.get("peel", [])
    if peel:
        nbr = {v: [] for v in peel}
        for e in instance.get("edges") or []:
            u, w = int(e[0]), int(e[1])
            if 0 <= u < n and 0 <= w < n and u != w:
                if u in nbr:
                    nbr[u].append(w)
                if w in nbr:
                    nbr[w].append(u)
        # re-insert peeled vertices in reverse removal order (a free colour always exists)
        for v in reversed(peel):
            used = set(col[u] for u in nbr[v] if col[u] is not None)
            for c in raw[v]:
                if int(c) not in used:
                    col[v] = int(c)
                    break
    for v in range(n):
        if col[v] is None:
            col[v] = int(raw[v][0]) if v < len(raw) and raw[v] else 0
    return {"coloring": [int(c) for c in col]}
