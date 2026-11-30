"""Sound SAT encoder for list coloring (direct encoding + kernelization + symmetry breaking).

Pipeline (all polynomial-time, no search):
  1. Kernelization: singleton lists are propagated (forced colors), and a vertex whose list
     can never be exhausted by its remaining neighbours is peeled; decode re-inserts peeled
     vertices greedily in reverse order.  If the kernel becomes empty or propagation hits a
     conflict, the full unreduced instance is encoded instead, so CaDiCaL always does the
     search and produces the proof.
  2. Direct encoding: x[v][c] for c in list(v); ALO + AMO per vertex; binary conflict
     clauses per edge and shared colour.
  3. Symmetry breaking: colours available to exactly the same vertex set inside a connected
     component are interchangeable.  For each such class we impose value precedence along a
     vertex order (greedy clique first, then max-adjacency): colour C[j+1] may be used at
     position i only if C[j] is used at an earlier position.  Any solution can be relabelled
     within each class to satisfy this, so satisfiability is preserved.
"""
from collections import defaultdict


def _amo(lits, clauses, nv):
    """At-most-one: pairwise for short lists, recursive split with aux vars otherwise."""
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
    """Unit-list propagation and safe peeling. Returns None if propagation finds a conflict."""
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
        used = set()
        for u in nb:
            inter = Lv & L[u]
            if inter:
                cnt += 1
                used |= inter
        # at most min(cnt, |used|) colours of Lv can ever be blocked by remaining neighbours
        if cnt < len(Lv) or len(used) < len(Lv):
            alive[v] = False
            peel.append(v)
            for u in nb:
                if not queued[u]:
                    queued[u] = True
                    stack.append(u)
    return alive, L, fixed, peel


def _order(S, kadj, limit):
    """Vertex order inside S: greedy clique first, then maximum-adjacency extension."""
    deg = {v: len(kadj[v] & S) for v in S}
    heavy = sum(deg.values()) > 60000
    best = []
    for s in sorted(S, key=lambda v: (-deg[v], v))[:(2 if heavy else 10)]:
        cl = [s]
        cand = kadj[s] & S
        while cand:
            if heavy:
                w = max(cand, key=lambda x: (deg[x], -x))
            else:
                w = max(cand, key=lambda x: (len(kadj[x] & cand), deg[x], -x))
            cl.append(w)
            cand = cand & kadj[w]
        if len(cl) > len(best):
            best = cl
    order = best[:limit]
    if len(order) < limit:
        inq = set(order)
        wt = defaultdict(int)
        for v in order:
            for u in kadj[v]:
                if u in S and u not in inq:
                    wt[u] += 1
        while len(order) < limit:
            if wt:
                v = max(wt, key=lambda x: (wt[x], deg[x], -x))
            else:
                v = min(S - inq, key=lambda x: (-deg[x], x))
            order.append(v)
            inq.add(v)
            wt.pop(v, None)
            for u in kadj[v]:
                if u in S and u not in inq:
                    wt[u] += 1
    return order


def _symmetry(verts, L, kadj, var, clauses, nv):
    """Value-precedence symmetry breaking for interchangeable colour classes."""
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
    sig = defaultdict(list)
    for v in verts:
        k = comp[v]
        for c in L[v]:
            sig[(k, c)].append(v)
    classes = defaultdict(list)
    for (k, c), vs in sig.items():
        classes[(k, tuple(vs))].append(c)
    items = [(k, vs, sorted(cs)) for (k, vs), cs in classes.items() if len(cs) > 1]
    items.sort(key=lambda t: (-len(t[2]), -len(t[1]), t[0], t[2][0]))
    work = 0
    for k, vs, cs in items:
        work += sum(len(kadj[v]) for v in vs) + len(vs)
        if work > 3000000:
            break
        q = len(cs)
        order = _order(set(vs), kadj, min(len(vs), 4 * q))
        prev = {}  # prev[j]: "colour cs[j] is used by an earlier vertex of the order"
        last = len(order) - 1
        for i, v in enumerate(order):
            xv = var[v]
            for j in range(i + 1, q):
                clauses.append([-xv[cs[j]]])
            for j in range(1, min(i, q - 1) + 1):
                clauses.append([-xv[cs[j]], prev[j - 1]])
            if i == last:
                break
            cur = {}
            for j in range(min(i, q - 2) + 1):
                nv += 1
                cur[j] = nv
                cl = [-nv, xv[cs[j]]]
                if j in prev:
                    cl.append(prev[j])
                clauses.append(cl)
            prev = cur
    return nv


def encode(instance):
    n = int(instance.get("n", 0))
    raw = instance.get("lists", [])
    lists = [sorted(set(int(c) for c in raw[v])) if v < len(raw) else [] for v in range(n)]
    meta = {"base": [], "fixed": [], "peel": []}
    if n <= 0:
        return 1, [[1]], meta
    if any(not l for l in lists):
        return 1, [[1], [-1]], meta
    adj = [set() for _ in range(n)]
    for e in instance.get("edges", []):
        u, v = int(e[0]), int(e[1])
        if u == v:
            return 1, [[1], [-1]], meta
        adj[u].add(v)
        adj[v].add(u)

    red = _reduce(n, adj, lists)
    if red is not None and any(red[0]):
        alive, Ls, fixed, peel = red
        L = [sorted(s) for s in Ls]
    else:  # empty kernel or propagation conflict: encode the full instance plainly
        alive, L, fixed, peel = [True] * n, lists, [], []
    verts = [v for v in range(n) if alive[v]]

    nv = 0
    var = {}
    clauses = []
    base = []
    for v in verts:
        var[v] = {c: nv + i + 1 for i, c in enumerate(L[v])}
        base.append([v, list(L[v]), nv + 1])
        nv += len(L[v])
    for v in verts:
        clauses.append([var[v][c] for c in L[v]])

    kadj = {v: set() for v in verts}
    for v in verts:
        xv = var[v]
        for u in sorted(adj[v]):
            if u > v and alive[u]:
                xu = var[u]
                hit = False
                for c in L[v]:
                    if c in xu:
                        clauses.append([-xv[c], -xu[c]])
                        hit = True
                if hit:
                    kadj[v].add(u)
                    kadj[u].add(v)

    nv = _symmetry(verts, L, kadj, var, clauses, nv)

    for v in verts:
        nv = _amo([var[v][c] for c in L[v]], clauses, nv)

    meta = {"base": base, "fixed": fixed, "peel": peel}
    return nv, clauses, meta


def decode(model_lits, instance, meta):
    n = int(instance.get("n", 0))
    lists = instance.get("lists", [])
    pos = set(l for l in model_lits if l > 0)
    col = [None] * n
    for v, c in meta.get("fixed", []):
        col[v] = c
    for v, cols, b in meta.get("base", []):
        col[v] = cols[0]
        for i, c in enumerate(cols):
            if b + i in pos:
                col[v] = c
                break
    peel = meta.get("peel", [])
    if peel:
        ps = set(peel)
        adj = {v: [] for v in peel}
        for e in instance.get("edges", []):
            u, v = int(e[0]), int(e[1])
            if u in ps:
                adj[u].append(v)
            if v in ps:
                adj[v].append(u)
        for v in reversed(peel):
            used = set(col[u] for u in adj[v] if col[u] is not None)
            pick = None
            for c in lists[v]:
                if c not in used:
                    pick = c
                    break
            col[v] = pick if pick is not None else lists[v][0]
    for v in range(n):
        if col[v] is None:
            col[v] = lists[v][0] if v < len(lists) and lists[v] else 0
    return {"coloring": [int(c) for c in col]}
