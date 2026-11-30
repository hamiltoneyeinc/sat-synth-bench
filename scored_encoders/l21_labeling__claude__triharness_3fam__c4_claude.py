"""Sound CNF encoder for L(2,1)-labeling (family: l21_labeling).  Stdlib only.

Variables x(v,c) = v*m + c + 1 ("vertex v has label c"), m = span + 1.  The span
is first capped by the greedy upper bounds 2(n-1) and D^2+2D (a labeling within
those bounds always exists, so the answer is unchanged).
Base constraints: exactly one label per vertex, |f(u)-f(v)| >= 2 on edges,
f(u) != f(v) at distance 2.
Implied constraints (true in EVERY valid labeling):
  * degree pruning: the d neighbours of v need d distinct labels outside
    {c-1,c,c+1}; without room x(v,c) is impossible,
  * hole counting: a set Q of vertices pairwise within distance 2 uses |Q|
    distinct labels.  If |Q| >= m, any m of them use every label.  Otherwise
    h_l -> OR_{u in Q} x(u,l) and at most m-|Q| of the h_l are false; if w is
    adjacent to all other members of Q then h_l -> not x(w,l-1), not x(w,l+1).
Symmetry breaking per connected component (valid labelings are closed under
translation, reflection c -> M-c with M the largest used label, and graph
automorphisms; twins = equal open / equal closed neighbourhoods):
  * some vertex has label 0 (translate), isolated vertices get label 0,
  * every twin class is sorted increasingly along a fixed chain,
  * pivot p in a twin class: p is the chain head and f(p) <= (span-1)//2
    (min and reflected max of the class sum to less than M),
  * otherwise f(p) <= span//2, and if f(p) == span/2 a fixed neighbour q
    (chain head of its class, if any) has f(q) <= span/2 - 2.
"""

KCAP = 4                 # max slack for which hole-counting constraints are emitted
PAIR_BUDGET = 400000     # max number of pairwise per-vertex AMO clauses
CONF_BUDGET = 1000000    # above this many distance-2 clauses use compact AMOs
CLIQUE_BUDGET = 2000000  # literal budget for hole-counting constraints
NB_AMO = 8               # neighbourhood size from which compact AMOs are used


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
    if n == 0:                      # empty graph: trivially satisfiable
        return 1, [[1]], {"n": 0, "m": 0}
    if s < 0:                       # no labels available: trivially unsatisfiable
        return 1, [[1], [-1]], {"n": n, "m": 0}
    nbr = [sorted(a) for a in adj]
    deg = [len(a) for a in nbr]
    dmax = max(deg)
    s = min(s, 2 * (n - 1), dmax * dmax + 2 * dmax)
    m = s + 1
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
            for j in range(i + 1, len(lits)):
                add([-lits[i], -lits[j]])

    def at_most(lits, k):
        # Sinz sequential counter: at most k of lits are true (1 <= k < len(lits))
        prev = None
        last = len(lits) - 1
        for i, x in enumerate(lits):
            if prev is not None:
                add([-x, -prev[k - 1]])
            if i == last:
                break
            cur = [new() for _ in range(k)]
            add([-x, cur[0]])
            if prev is not None:
                for j in range(k):
                    add([-prev[j], cur[j]])
                for j in range(1, k):
                    add([-x, -prev[j - 1], cur[j]])
            prev = cur

    ordv = {}

    def le(v):
        # order variables: le(v)[c] <-> f(v) <= c  for c in 0..s-1 (lazy)
        o = ordv.get(v)
        if o is None:
            b = v * m + 1
            o = ordv[v] = [new() for _ in range(s)]
            for c in range(s):
                add([-(b + c), o[c]])
                add([-o[c], -(b + c + 1)])
                if c:
                    add([-o[c - 1], o[c]])
                    add([-o[c], o[c - 1], b + c])
                else:
                    add([-o[0], b])
        return o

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
                blocked = 1 + (c > 0) + (c < s)
                if d > m - blocked:
                    add([-(base + c)])

    # ---- conflicts: distance 1 (gap >= 2) and distance 2 (distinct) ----
    cov = [set() for _ in range(n)]     # pairs already covered by compact AMOs
    if m * sum(len(x) for x in sq) // 2 > CONF_BUDGET:
        seen_nb = set()
        for v in range(n):
            key = tuple(nbr[v])
            if deg[v] >= NB_AMO and key not in seen_nb:
                seen_nb.add(key)        # neighbours of v are pairwise distinct
                for c in range(m):
                    amo([u * m + c + 1 for u in key], 4)
                for u in key:
                    cov[u] |= adj[v]
    for u in range(n):
        bu = u * m + 1
        au = adj[u]
        cu = cov[u]
        for v in sorted(sq[u]):
            if v <= u:
                continue
            bv = v * m + 1
            if v in au:
                for c in range(m):
                    add([-(bu + c), -(bv + c)])
                for c in range(s):
                    add([-(bu + c), -(bv + c + 1)])
                    add([-(bu + c + 1), -(bv + c)])
            elif v not in cu:
                for c in range(m):
                    add([-(bu + c), -(bv + c)])

    # ---- symmetry breaking per connected component ----
    seen = [False] * n
    for r in range(n):
        if seen[r]:
            continue
        seen[r] = True
        comp, stack = [], [r]
        while stack:
            v = stack.pop()
            comp.append(v)
            for u in nbr[v]:
                if not seen[u]:
                    seen[u] = True
                    stack.append(u)
        if len(comp) == 1:              # isolated vertex: label 0
            add([r * m + 1])
            continue
        if s == 0:
            continue
        comp.sort()
        add([v * m + 1 for v in comp])  # translate: smallest label is 0
        groups = {}
        for v in comp:
            groups.setdefault((0, tuple(nbr[v])), []).append(v)
            groups.setdefault((1, tuple(sorted(adj[v] | {v}))), []).append(v)
        twin = {}
        for g in groups.values():
            if len(g) > 1:
                for v in g:
                    twin[v] = g
        p = max(comp, key=lambda v: (deg[v], len(sq[v]), -v))
        bp = p * m + 1
        first = p
        if p in twin:
            top = (s - 1) // 2
        else:
            top = h = s // 2
            if s % 2 == 0:
                first = max(nbr[p], key=lambda u: (deg[u], -u))
                for c in range(h + 2, m):
                    add([-(bp + h), -(first * m + c + 1)])
        for c in range(top + 1, m):
            add([-(bp + c)])
        if first in twin:               # chain head of its twin class
            g = twin[first]
            g.remove(first)
            g.insert(0, first)
        for key, g in groups.items():
            gap = key[0] + 1            # false twins differ by >= 1, true twins by >= 2
            if len(g) > 1 and s >= gap:
                for a, b in zip(g, g[1:]):      # f(a) + gap <= f(b)
                    oa, ob = le(a), le(b)
                    add([oa[s - gap]])
                    for c in range(s):
                        add([-ob[c], oa[c - gap]] if c >= gap else [-ob[c]])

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
        for u in nbr[v]:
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
        budget -= m * (len(q) + 2 * max(k, 0) + 4)
        if k <= 0:                                # any m members use every label
            for l in range(m):
                add([u * m + l + 1 for u in q[:m]])
            continue
        hs = [new() for _ in range(m)]
        for l in range(m):
            add([-hs[l]] + [u * m + l + 1 for u in q])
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

    return counter[0], clauses, {"n": n, "m": m}


def decode(model_lits, instance, meta):
    n = int(meta.get("n", 0) or 0)
    m = int(meta.get("m", 0) or 0)
    lab = [0] * n
    if m > 0:
        top = n * m
        for lit in model_lits:
            if 0 < lit <= top:
                v, c = divmod(lit - 1, m)
                lab[v] = c
    return {"labeling": lab}
