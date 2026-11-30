"""Sound SAT encoder for list coloring (stdlib only, deterministic).

Pipeline (all polynomial-time, all satisfiability-preserving):
  1. Edges whose endpoint lists are disjoint are dropped (never violated).
  2. Peeling: a vertex v is removed while it has a list colour that no
     remaining neighbour owns, or while |L(v)| > remaining degree.  Such a
     vertex can always be coloured after the rest, so the remaining "core"
     is colourable iff the instance is.  decode() re-inserts peeled vertices
     in reverse order.  If everything peels, the full graph is encoded
     instead, so the CNF is always a genuine encoding.
  3. Symmetry breaking: colours contained in exactly the same core lists
     are interchangeable.  For each such class C = c_1 < ... < c_m and a
     clique w_1, w_2, ... among the vertices owning C, w_j may only use
     c_1..c_j out of C.  Clique vertices using C take distinct colours, so
     a permutation of C maps any solution onto one obeying this rule;
     classes are permuted independently.
  4. Direct encoding: x[v][c], at-least-one, at-most-one (pairwise for
     short lists, split with auxiliary variables for long ones) and one
     binary conflict clause per edge and common colour.
"""
import heapq


def _prep(instance):
    n = int(instance.get("n", 0) or 0)
    raw = instance.get("lists") or []
    L = [sorted(set(raw[v])) if v < len(raw) else [] for v in range(n)]
    S = [set(l) for l in L]
    adj = [set() for _ in range(n)]
    bad = False
    for e in instance.get("edges") or []:
        u, v = int(e[0]), int(e[1])
        if u == v:
            bad = True
            continue
        if not S[u].isdisjoint(S[v]):
            adj[u].add(v)
            adj[v].add(u)
    return n, L, S, adj, bad


def _peel(n, L, S, adj):
    alive = [True] * n
    deg = [len(a) for a in adj]
    cnt = [dict.fromkeys(l, 0) for l in L]
    for v in range(n):
        cv = cnt[v]
        sv = S[v]
        for u in adj[v]:
            for c in sv & S[u]:
                cv[c] += 1
    stack = [v for v in range(n)
             if deg[v] < len(L[v]) or 0 in cnt[v].values()]
    order = []
    while stack:
        v = stack.pop()
        if not alive[v]:
            continue
        alive[v] = False
        order.append(v)
        sv = S[v]
        for u in adj[v]:
            if alive[u]:
                deg[u] -= 1
                cu = cnt[u]
                hit = deg[u] < len(L[u])
                for c in sv & S[u]:
                    cu[c] -= 1
                    if cu[c] == 0:
                        hit = True
                if hit:
                    stack.append(u)
    return order


def _clique(members, cap, adj, cdeg):
    mset = set(members)
    best = []
    for s in heapq.nlargest(8, members, key=lambda v: (cdeg[v], -v)):
        cl = [s]
        if cap > 1:
            cand = sorted((u for u in adj[s] if u in mset),
                          key=lambda u: (-cdeg[u], u))
            for u in cand:
                au = adj[u]
                if all(w in au for w in cl):
                    cl.append(u)
                    if len(cl) >= cap:
                        break
        if len(cl) > len(best):
            best = cl
        if len(best) >= cap:
            break
    return best


def _pairs(lits, clauses):
    for i in range(len(lits)):
        a = -lits[i]
        for j in range(i + 1, len(lits)):
            clauses.append([a, -lits[j]])


def _amo(lits, clauses, nv):
    lits = list(lits)
    while len(lits) > 6:
        nv += 1
        _pairs(lits[:3] + [nv], clauses)
        lits = [-nv] + lits[3:]
    _pairs(lits, clauses)
    return nv


def encode(instance):
    n, L, S, adj, bad = _prep(instance)
    if n == 0:
        return 1, [[1]], {"mode": "empty"}
    if bad or any(not l for l in L):
        return 1, [[1], [-1]], {"mode": "unsat"}

    order = _peel(n, L, S, adj)
    if len(order) == n:
        order = []
    dead = set(order)
    core = [v for v in range(n) if v not in dead]
    cadj = {}
    cdeg = [0] * n
    for v in core:
        nb = sorted(u for u in adj[v] if u not in dead)
        cadj[v] = nb
        cdeg[v] = len(nb)

    # Interchangeable colour classes on the core and their restrictions.
    occ = {}
    for v in core:
        for c in L[v]:
            occ.setdefault(c, []).append(v)
    groups = {}
    for c in sorted(occ):
        groups.setdefault(tuple(occ[c]), []).append(c)
    drop = {}
    for members, cs in groups.items():
        if len(cs) < 2:
            continue
        cl = _clique(members, len(cs) - 1, adj, cdeg)
        for j, w in enumerate(cl, 1):
            rest = cs[j:]
            if rest:
                drop.setdefault(w, set()).update(rest)

    var = {}
    meta_core = []
    nv = 0
    for v in core:
        d = drop.get(v)
        rl = [c for c in L[v] if c not in d] if d else list(L[v])
        var[v] = {c: nv + i + 1 for i, c in enumerate(rl)}
        meta_core.append([v, nv + 1, rl])
        nv += len(rl)

    clauses = []
    for v, base, rl in meta_core:
        lits = list(range(base, base + len(rl)))
        clauses.append(lits)
        nv = _amo(lits, clauses, nv)

    for v in core:
        xv = var[v]
        for u in cadj[v]:
            if u > v:
                xu = var[u]
                if len(xu) < len(xv):
                    for c, b in xu.items():
                        a = xv.get(c)
                        if a:
                            clauses.append([-a, -b])
                else:
                    for c, a in xv.items():
                        b = xu.get(c)
                        if b:
                            clauses.append([-a, -b])

    meta = {"mode": "ok", "core": meta_core, "order": order}
    return nv, clauses, meta


def decode(model_lits, instance, meta):
    n, L, S, adj, _ = _prep(instance)
    if meta.get("mode") != "ok":
        return {"coloring": [l[0] if l else 0 for l in L]}
    pos = set(l for l in model_lits if l > 0)
    col = [None] * n
    for v, base, rl in meta["core"]:
        pick = rl[0]
        for i, c in enumerate(rl):
            if base + i in pos:
                pick = c
                break
        col[v] = pick
    for v in reversed(meta["order"]):
        used = {col[u] for u in adj[v] if col[u] is not None}
        col[v] = next((c for c in L[v] if c not in used), L[v][0])
    for v in range(n):
        if col[v] is None:
            col[v] = L[v][0] if L[v] else 0
    return {"coloring": col}
