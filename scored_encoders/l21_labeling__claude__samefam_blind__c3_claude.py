"""SAT encoder for L(2,1)-labeling (family `l21_labeling`), stdlib only.

Variables: x[v][c] (vertex v gets label c), id = v*L + c + 1 with L = span + 1.
Core (sufficient for soundness of decode):
  * exactly one label per vertex,
  * edge (u,v):      not(x[u][c] & x[v][c'])  for |c - c'| <= 1,
  * distance-2 pair: not(x[u][c] & x[w][c]).
Implied strengthening (true in every valid labeling):
  * the d neighbours of v carry d distinct labels outside {f(v)-1, f(v), f(v)+1}:
    static unit pruning, plus a sequential counter "at most L-d labels are unused
    in N(v)" over auxiliary 'label used' variables (Hall-style propagation),
  * the same counting constraint for greedily found cliques of the square graph.
Symmetry breaking (solution preserving):
  * reflection c -> span-c: f(v0) <= span/2, tie broken on a neighbour v1,
  * false twins (equal non-empty neighbourhoods, v0/v1 excluded) get strictly
    increasing labels in index order.
"""

PAIR_AMO = 20      # pairwise at-most-one up to this many literals
BIG_DEG = 40       # above this degree use split AMOs for neighbourhood all-different
CHAIN_L = 64       # emit twin ordering chains only up to this many labels
STAR_SLACK = 5     # counting constraint on N(v) when L - deg(v) <= this
CLIQUE_SLACK = 2   # counting constraint on square-graph cliques when L - |K| <= this
MAX_CLIQUES = 3000


def _graph(instance):
    n = int(instance.get("n", 0) or 0)
    span = instance.get("span", -1)
    span = -1 if span is None else int(span)
    adj = [set() for _ in range(max(n, 0))]
    for e in instance.get("edges") or []:
        u, v = int(e[0]), int(e[1])
        if u != v and 0 <= u < n and 0 <= v < n:
            adj[u].add(v)
            adj[v].add(u)
    return n, span, adj


def encode(instance):
    n, span, adj = _graph(instance)
    L = span + 1
    meta = {"n": n, "L": L}
    if n <= 0:
        return 1, [[1]], meta
    if span < 0:
        return 1, [[1], [-1]], meta
    nbr = [sorted(a) for a in adj]
    deg = [len(a) for a in nbr]
    cl = []
    nv = [n * L]

    def X(v, c):
        return v * L + c + 1

    def new():
        nv[0] += 1
        return nv[0]

    def amo(lits, lim):
        # at most one literal true; pairwise up to `lim`, otherwise split with aux vars
        while len(lits) > lim:
            a = new()
            head = lits[:4] + [a]
            for i in range(5):
                for j in range(i + 1, 5):
                    cl.append([-head[i], -head[j]])
            lits = [-a] + lits[4:]
        for i in range(len(lits)):
            for j in range(i + 1, len(lits)):
                cl.append([-lits[i], -lits[j]])

    def atmost(lits, k):
        # sequential counter: at most k (k >= 1) of lits are true
        prev = []
        last = len(lits) - 1
        for i, z in enumerate(lits):
            if len(prev) == k:
                cl.append([-z, -prev[k - 1]])
            if i == last:
                break
            cur = [new() for _ in range(min(i + 1, k))]
            for j in range(len(cur)):
                if j < len(prev):
                    cl.append([-prev[j], cur[j]])
                if j == 0:
                    cl.append([-z, cur[0]])
                else:
                    cl.append([-z, -prev[j - 1], cur[j]])
            prev = cur

    def avail(c):
        # number of labels at distance >= 2 from c
        return L - (min(c + 1, span) - max(c - 1, 0) + 1)

    # ---- phase A: labels impossible because the neighbours need too many labels
    dead = [[False] * L for _ in range(n)]
    for v in range(n):
        if deg[v]:
            for c in range(L):
                if deg[v] > avail(c):
                    dead[v][c] = True

    # ---- phase B: reflection symmetry on the max-degree vertex
    v0 = max(range(n), key=lambda v: (deg[v], -v))
    for c in range(L):
        if 2 * c > span:
            dead[v0][c] = True
    v1 = -1
    if span % 2 == 0 and deg[v0]:
        v1 = max(nbr[v0], key=lambda v: (deg[v], -v))

    # ---- phase C: false twins get increasing labels (v0, v1 stay untouched)
    groups = {}
    for v in range(n):
        if deg[v] and v != v0 and v != v1:
            groups.setdefault(tuple(nbr[v]), []).append(v)
    chains = [g for g in groups.values() if len(g) > 1]
    for g in chains:
        k = len(g)
        for i, u in enumerate(g):
            du = dead[u]
            for c in range(L):
                if c < i or c > span - (k - 1 - i):
                    du[c] = True

    def alldiff(S, lim):
        # S: vertices with pairwise distinct labels; at most L-|S| labels are unused
        s = L - len(S)
        if s < 0 or s > lim:
            return
        zs = []
        for c in range(L):
            lits = [X(u, c) for u in S if not dead[u][c]]
            if s == 0:
                cl.append(lits or [X(S[0], c)])
            else:
                used = new()
                cl.append([-used] + lits)
                zs.append(-used)
        if s:
            atmost(zs, s)

    # ---- phase D: clauses
    live = [[c for c in range(L) if not dead[v][c]] for v in range(n)]
    for v in range(n):
        lv = [X(v, c) for c in live[v]]
        cl.append(lv or [X(v, 0)])
        for c in range(L):
            if dead[v][c]:
                cl.append([-X(v, c)])
        amo(lv, PAIR_AMO if len(lv) <= PAIR_AMO else 6)

    # adjacent vertices: labels differ by at least 2
    for u in range(n):
        for v in nbr[u]:
            if v > u:
                dv = dead[v]
                for c in live[u]:
                    a = -X(u, c)
                    for c2 in (c - 1, c, c + 1):
                        if 0 <= c2 <= span and not dv[c2]:
                            cl.append([a, -X(v, c2)])

    # vertices with a common neighbour: labels differ
    pairs = set()
    for v in range(n):
        nb = nbr[v]
        if deg[v] > BIG_DEG:
            for c in range(L):
                amo([X(u, c) for u in nb if not dead[u][c]], 6)
        else:
            for i in range(deg[v]):
                a = nb[i]
                aa = adj[a]
                for j in range(i + 1, deg[v]):
                    if nb[j] not in aa:
                        pairs.add((a, nb[j]))
    for a, b in sorted(pairs):
        db = dead[b]
        for c in live[a]:
            if not db[c]:
                cl.append([-X(a, c), -X(b, c)])

    # reflection tie-break: f(v0) = span/2  ->  f(v1) <= span/2
    if v1 >= 0:
        mid = span // 2
        if not dead[v0][mid]:
            for c in live[v1]:
                if c > mid:
                    cl.append([-X(v0, mid), -X(v1, c)])

    # twin ordering chains: f(g[i]) < f(g[i+1])  (equality already excluded)
    if L <= CHAIN_L:
        for g in chains:
            for i in range(len(g) - 1):
                a, b = g[i], g[i + 1]
                for ca in live[a]:
                    for cb in live[b]:
                        if cb < ca:
                            cl.append([-X(a, ca), -X(b, cb)])

    # counting on open neighbourhoods (pairwise distinct labels)
    for v in range(n):
        if deg[v] >= 2:
            alldiff(nbr[v], STAR_SLACK)

    # counting on greedy cliques of the square graph
    sq = [set(a) for a in adj]
    for a, b in pairs:
        sq[a].add(b)
        sq[b].add(a)
    seen = set()
    order = sorted(range(n), key=lambda v: (-len(sq[v]), v))
    for v in order[:MAX_CLIQUES]:
        if len(sq[v]) + 1 < L - CLIQUE_SLACK:
            break
        K, cand = [v], set(sq[v])
        for w in sorted(cand, key=lambda w: (-len(sq[w]), w)):
            if w in cand:
                K.append(w)
                cand &= sq[w]
        K = sorted(K[:L])
        key = tuple(K)
        if key in seen or L - len(K) > CLIQUE_SLACK:
            continue
        seen.add(key)
        ks = set(K)
        if any(len(ks & adj[w]) == len(K) - 1 for w in K):
            continue  # contained in a closed neighbourhood: covered by the star rule
        alldiff(K, CLIQUE_SLACK)

    return nv[0], cl, meta


def decode(model_lits, instance, meta):
    meta = meta or {}
    n = int(meta.get("n", instance.get("n", 0)) or 0)
    if n <= 0:
        return {"labeling": []}
    if "L" in meta:
        L = int(meta["L"])
    else:
        L = int(instance.get("span", -1)) + 1
    pos = set(l for l in model_lits if l > 0)
    labeling = []
    for v in range(n):
        base = v * L + 1
        f = 0
        for c in range(L):
            if base + c in pos:
                f = c
                break
        labeling.append(f)
    return {"labeling": labeling}
