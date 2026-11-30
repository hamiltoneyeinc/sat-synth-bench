"""Sound CNF encoder for L(2,1)-labeling (family: l21_labeling).  Stdlib only.

Variables: x(v,c) = v*m + c + 1  ("vertex v has label c"), m = span + 1.
Base constraints (define the problem exactly):
  * every vertex has at least one / at most one label,
  * dist 1  -> labels differ by >= 2   (binary conflicts c/c, c/c+1, c+1/c),
  * dist 2  -> labels differ           (binary conflicts c/c).
Redundant (implied) constraints, all true in EVERY valid labeling:
  * degree pruning: the d neighbours of v need d distinct labels outside
    {c-1,c,c+1}; if there is no room, x(v,c) is impossible,
  * hole counting: a set Q of vertices pairwise within distance 2 uses |Q|
    distinct labels; with h_l -> OR_{u in Q} x(u,l), at most m-|Q| of the h_l
    are false (Sinz sequential counter).  If w is adjacent to all other
    members of Q then h_l -> not x(w,l-1), not x(w,l+1).
Symmetry breaking: f -> span - f maps valid labelings to valid labelings and
can be applied to each connected component independently, so in every
component one vertex v0 gets f(v0) <= span//2 (and if span is even and
f(v0) == span/2, a second vertex gets f(w) <= span/2).
"""

KCAP = 5                 # max slack for which hole-counting constraints are emitted
PAIR_BUDGET = 400000     # max number of pairwise per-vertex AMO clauses
CLIQUE_BUDGET = 2000000  # literal budget for hole-counting constraints


def _read(instance):
    n = int(instance.get("n", 0) or 0)
    if n < 0:
        n = 0
    span = instance.get("span", -1)
    s = int(span) if span is not None else -1
    adj = [set() for _ in range(n)]
    for e in instance.get("edges", None) or []:
        u, v = int(e[0]), int(e[1])
        if u != v and 0 <= u < n and 0 <= v < n:
            adj[u].add(v)
            adj[v].add(u)
    return n, s, adj


def encode(instance):
    n, s, adj = _read(instance)
    m = s + 1
    meta = {"n": n, "m": max(m, 0)}
    if n == 0:                      # empty graph: trivially satisfiable
        return 1, [[1]], meta
    if m <= 0:                      # no labels available: trivially unsatisfiable
        return 1, [[1], [-1]], meta

    clauses = []
    add = clauses.append
    counter = [n * m]

    def new():
        counter[0] += 1
        return counter[0]

    def amo(lits, lim):
        # at-most-one; pairwise up to `lim` literals, otherwise split with aux vars
        lits = list(lits)
        while len(lits) > lim:
            a = new()
            head = lits[:3] + [a]
            for i in range(4):
                for j in range(i + 1, 4):
                    add([-head[i], -head[j]])
            lits = [-a] + lits[3:]
        for i in range(len(lits)):
            li = lits[i]
            for j in range(i + 1, len(lits)):
                add([-li, -lits[j]])

    def at_most(lits, k):
        # Sinz sequential counter: at most k of lits are true
        nl = len(lits)
        if k >= nl:
            return
        if k < 0:                   # infeasible bound
            a = lits[0] if lits else new()
            add([a])
            add([-a])
            return
        if k == 0:
            for x in lits:
                add([-x])
            return
        prev = None
        for i in range(nl):
            x = lits[i]
            if prev is not None:
                add([-x, -prev[k - 1]])
            if i == nl - 1:
                break
            cur = [new() for _ in range(k)]
            add([-x, cur[0]])
            if prev is not None:
                for j in range(k):
                    add([-prev[j], cur[j]])
                for j in range(1, k):
                    add([-x, -prev[j - 1], cur[j]])
            prev = cur

    deg = [len(a) for a in adj]

    # sq[v] = vertices at distance 1 or 2 from v
    sq = [set(a) for a in adj]
    for v in range(n):
        nb = adj[v]
        if len(nb) > 1:
            for u in nb:
                sq[u] |= nb
    for v in range(n):
        sq[v].discard(v)

    # ---- per-vertex: exactly one label, plus degree-based pruning ----
    lim = m if n * m * (m - 1) // 2 <= PAIR_BUDGET else 4
    for v in range(n):
        base = v * m + 1
        lits = list(range(base, base + m))
        add(lits)
        amo(lits, max(lim, 4))
        d = deg[v]
        if d:
            for c in range(m):
                blocked = 1 + (1 if c > 0 else 0) + (1 if c < s else 0)
                if d > m - blocked:
                    add([-(base + c)])

    # ---- conflicts: distance 1 (gap >= 2) and distance 2 (distinct) ----
    for u in range(n):
        bu = u * m + 1
        au = adj[u]
        for v in sorted(sq[u]):
            if v <= u:
                continue
            bv = v * m + 1
            for c in range(m):
                add([-(bu + c), -(bv + c)])
            if v in au:
                for c in range(s):
                    add([-(bu + c), -(bv + c + 1)])
                    add([-(bu + c + 1), -(bv + c)])

    # ---- symmetry breaking: label reversal, independently per component ----
    h = s // 2
    seen = [False] * n
    for r in range(n):
        if seen[r]:
            continue
        seen[r] = True
        comp, stack = [], [r]
        while stack:
            v = stack.pop()
            comp.append(v)
            for u in adj[v]:
                if not seen[u]:
                    seen[u] = True
                    stack.append(u)
        comp.sort(key=lambda v: (-deg[v], v))
        b0 = comp[0] * m + 1
        for c in range(h + 1, m):
            add([-(b0 + c)])
        if s % 2 == 0 and len(comp) > 1:
            b1 = comp[1] * m + 1
            for c in range(h + 1, m):
                add([-(b0 + h), -(b1 + c)])

    # ---- sets of pairwise-distinctly-labelled vertices (cliques of G^2) ----
    order = sorted(range(n), key=lambda w: (-len(sq[w]), w))
    rank = [0] * n
    for i, w in enumerate(order):
        rank[w] = i
    cliques = {}
    for v in range(n):
        if deg[v] == 0:
            continue
        q = set(adj[v])
        q.add(v)                                  # closed neighbourhood
        cliques.setdefault(tuple(sorted(q)), None)
        cand = sq[v] - q
        for u in adj[v]:
            if not cand:
                break
            cand &= sq[u]
        if cand:                                  # greedy maximal extension
            for w in sorted(cand, key=rank.__getitem__):
                if w in cand:
                    q.add(w)
                    cand &= sq[w]
            cliques.setdefault(tuple(sorted(q)), None)

    # ---- hole-counting constraints on the tightest sets ----
    budget = CLIQUE_BUDGET
    for q in sorted(cliques, key=lambda t: (-len(t), t)):
        k = m - len(q)
        if k > KCAP or len(q) < 3 or budget <= 0:
            break
        budget -= m * (len(q) + 2 * k + 4)
        if k == 0:                                # every label is used inside q
            for l in range(m):
                add([u * m + l + 1 for u in q])
            continue
        hs = [new() for _ in range(m)]
        for l in range(m):
            cl = [-hs[l]]
            cl.extend(u * m + l + 1 for u in q)
            add(cl)
        if k > 0:
            need = len(q) - 1
            for w in q:
                aw = adj[w]
                if deg[w] >= need and all(u == w or u in aw for u in q):
                    bw = w * m + 1
                    for l in range(m):
                        if l > 0:
                            add([-hs[l], -(bw + l - 1)])
                        if l < s:
                            add([-hs[l], -(bw + l + 1)])
        at_most([-x for x in hs], k)              # at least |q| labels are used
        if k < 0:
            break

    return counter[0], clauses, meta


def decode(model_lits, instance, meta):
    n = int(meta.get("n", instance.get("n", 0)) or 0)
    m = int(meta.get("m", int(instance.get("span", -1)) + 1) or 0)
    if n <= 0 or m <= 0:
        return {"labeling": []}
    lab = [-1] * n
    top = n * m
    for lit in model_lits:
        if 0 < lit <= top:
            v, c = divmod(lit - 1, m)
            if lab[v] < 0 or c < lab[v]:
                lab[v] = c
    return {"labeling": [x if x >= 0 else 0 for x in lab]}
