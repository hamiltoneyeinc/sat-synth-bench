"""Sound CNF encoder for list coloring (direct encoding, stdlib only).

Pipeline (all polynomial-time, no search):
  1. Drop edges whose endpoint lists are disjoint (they can never conflict).
  2. Peel vertices that are always extendable: fewer live conflicting neighbours
     than list colours, a colour no live neighbour owns, or (bounded effort) a
     Hall violation: the list colours cannot be matched to distinct live
     neighbours owning them, so no neighbourhood colouring blocks every colour.
     Peeled vertices are coloured greedily in reverse order by decode().  If
     everything would be peeled, the full instance is encoded instead.
  3. Symmetry breaking.  Let G_c be the kernel conflict graph induced on the
     vertices owning colour c.  If a vertex set D is a connected component of
     G_c for every c in S, each vertex of D owns all of S and no neighbour
     outside D owns any colour of S, so permuting S inside D preserves proper
     list colourings.  For S = [s0 < s1 < ...] and a vertex sequence w0, w1, ...
     in D (greedy clique first) relabel S by first occurrence along it.  Hence
       (a) w_i never uses s_j with j > i               (list reduction), and
       (b) w_i uses s_j (j >= 1) only if an earlier w_t uses s_{j-1}.
     Distinct classes have disjoint (vertex, colour) pair sets D x S and a
     relabeling only moves vertices of D among colours of S, so all classes can
     be canonicalised together.
  4. Direct encoding: ALO + AMO per vertex, one binary clause per edge and
     common colour.  Dense-core vertices receive the highest variable indices.
"""
import heapq

EXT = 8              # sequence vertices beyond |S|-1 that get precedence clauses
PLEN = 12            # longest precedence clause emitted (dropping clauses is sound)
HALL = 40            # max live degree for the matching-based peel test
HALL_WORK = 3000000  # total work budget for matching tests (skipping is sound)


def _read(instance):
    n = int(instance.get("n", 0) or 0)
    raw = instance.get("lists") or []
    L = []
    for v in range(n):
        L.append(sorted(set(int(c) for c in raw[v])) if v < len(raw) and raw[v] else [])
    adj = [set() for _ in range(n)]
    loop = False
    for e in instance.get("edges") or []:
        u, v = int(e[0]), int(e[1])
        if not (0 <= u < n and 0 <= v < n):
            continue
        if u == v:
            loop = True
        else:
            adj[u].add(v)
            adj[v].add(u)
    return n, L, adj, loop


def _peel(n, L, Ls, eadj):
    """Remove always-extendable vertices; returns (alive flags, removal order)."""
    alive = [True] * n
    deg = [len(eadj[v]) for v in range(n)]
    cnt = [dict.fromkeys(L[v], 0) for v in range(n)]
    for v in range(n):
        cv = cnt[v]
        for u in eadj[v]:
            for c in L[u]:
                if c in cv:
                    cv[c] += 1
    budget = [HALL_WORK]

    def hall_free(v):  # True iff no matching saturates L[v] into live neighbours
        nb = sorted(u for u in eadj[v] if alive[u])
        match = {}

        def aug(c, seen):
            budget[0] -= len(nb)
            for u in nb:
                if u not in seen and c in Ls[u]:
                    seen.add(u)
                    if u not in match or aug(match[u], seen):
                        match[u] = c
                        return True
            return False

        return any(not aug(c, set()) for c in L[v])

    def free(v):
        if deg[v] < len(L[v]):
            return True
        if deg[v] > HALL or budget[0] <= 0:
            return 0 in cnt[v].values()
        cs = sorted(cnt[v].values())
        if cs[0] == 0:
            return True
        if all(x > i for i, x in enumerate(cs)):  # Hall condition surely holds
            return False
        return hall_free(v)

    queued = [False] * n
    stack = []
    for v in range(n):
        if free(v):
            queued[v] = True
            stack.append(v)
    order = []
    while stack:
        v = stack.pop()
        alive[v] = False
        order.append(v)
        for u in sorted(eadj[v]):
            if alive[u] and not queued[u]:
                deg[u] -= 1
                cu = cnt[u]
                for c in L[v]:
                    if c in cu:
                        cu[c] -= 1
                if free(u):
                    queued[u] = True
                    stack.append(u)
    return alive, order


def _classes(kernel, L, Ls, kadj):
    """Map vertex tuple D -> sorted colours c for which D is a component of G_c."""
    occ = {}
    for v in kernel:
        for c in L[v]:
            occ.setdefault(c, []).append(v)
    groups = {}
    for c in sorted(occ):
        seen = set()
        for s in occ[c]:
            if s in seen:
                continue
            seen.add(s)
            comp, stack = [s], [s]
            while stack:
                v = stack.pop()
                for u in kadj[v]:
                    if u not in seen and c in Ls[u]:
                        seen.add(u)
                        comp.append(u)
                        stack.append(u)
            groups.setdefault(tuple(sorted(comp)), []).append(c)
    return groups


def _sym_vertices(VS, kadj, need):
    """Pick `need` vertices: a greedy clique first, then tightly attached ones."""
    vs = set(VS)
    nb = {v: kadj[v] & vs for v in VS}
    rank = {v: (len(nb[v]), -v) for v in VS}
    best = []
    for s in sorted(VS, key=rank.__getitem__, reverse=True)[:30]:
        cl, cand = [s], set(nb[s])
        while cand and len(cl) < need:
            if len(cand) > 400:
                w = max(cand, key=rank.__getitem__)
            else:
                w = max(cand, key=lambda x: (len(nb[x] & cand), rank[x]))
            cl.append(w)
            cand &= nb[w]
        if len(cl) > len(best):
            best = cl
            if len(best) >= need:
                break
    chosen = best[:need]
    if len(chosen) < need:
        inc = set(chosen)
        score = {v: len(nb[v] & inc) for v in VS if v not in inc}
        while score and len(chosen) < need:
            w = max(score, key=lambda x: (score[x], rank[x]))
            del score[w]
            chosen.append(w)
            for u in nb[w]:
                if u in score:
                    score[u] += 1
    return chosen


def _break_symmetry(kernel, L, Ls, kadj):
    """Return (reduced lists, [(vertex sequence, colour class), ...])."""
    NL = {v: list(L[v]) for v in kernel}
    chains = []
    for VS, S in _classes(kernel, L, Ls, kadj).items():
        m = len(S)
        if m < 2:
            continue
        ws = _sym_vertices(VS, kadj, min(len(VS), m - 1 + EXT))
        for i, w in enumerate(ws[:m - 1]):
            drop = set(S[i + 1:])
            NL[w] = [c for c in NL[w] if c not in drop]
        chains.append((ws, S))
    return NL, chains


def _core_order(kernel, kadj, NL):
    """Smallest-slack-last order: least constrained first, dense core last."""
    d = {v: len(kadj[v]) - len(NL[v]) for v in kernel}
    heap = [(d[v], v) for v in kernel]
    heapq.heapify(heap)
    done, seq = set(), []
    while heap:
        k, v = heapq.heappop(heap)
        if v in done or k != d[v]:
            continue
        done.add(v)
        seq.append(v)
        for u in kadj[v]:
            if u not in done:
                d[u] -= 1
                heapq.heappush(heap, (d[u], u))
    return seq


def _pairs(g, clauses):
    for i in range(len(g)):
        for j in range(i + 1, len(g)):
            clauses.append([-g[i], -g[j]])


def _amo(lits, ax, clauses):
    """At-most-one: pairwise for <= 6 literals, otherwise chained groups of 3."""
    lits = list(lits)
    while len(lits) > 6:  # uses exactly max(0, (len - 5) // 2) auxiliaries
        ax += 1
        _pairs(lits[:3] + [ax], clauses)
        lits = [-ax] + lits[3:]
    _pairs(lits, clauses)
    return ax


def encode(instance):
    n, L, adj, loop = _read(instance)
    meta = {"kv": [], "order": []}
    if n == 0:
        return 1, [[1]], meta
    if loop or any(not l for l in L):
        return 1, [[1], [-1]], meta
    Ls = [set(l) for l in L]
    eadj = [set(u for u in adj[v] if not Ls[v].isdisjoint(Ls[u])) for v in range(n)]
    alive, order = _peel(n, L, Ls, eadj)
    if not any(alive):
        alive, order = [True] * n, []
    kernel = [v for v in range(n) if alive[v]]
    kadj = {v: set(u for u in eadj[v] if alive[u]) for v in kernel}
    NL, chains = _break_symmetry(kernel, L, Ls, kadj)
    seq = _core_order(kernel, kadj, NL)
    nv = sum(max(0, (len(NL[v]) - 5) // 2) for v in seq)  # aux variables come first
    ax = 0
    clauses = []
    var = {}
    kv = []
    for v in seq:
        ids = list(range(nv + 1, nv + 1 + len(NL[v])))
        nv += len(ids)
        var[v] = dict(zip(NL[v], ids))
        clauses.append(list(ids))
        ax = _amo(ids, ax, clauses)
        kv.append([v, list(NL[v]), list(ids)])
    for ws, S in chains:  # precedence: w_i uses s_j only if earlier w_t uses s_{j-1}
        m = len(S)
        for i in range(1, len(ws)):
            for j in range(max(1, i + 2 - PLEN), min(i, m - 1) + 1):
                cl = [-var[ws[i]][S[j]]]
                cl.extend(var[ws[t]][S[j - 1]] for t in range(j - 1, i))
                clauses.append(cl)
    for v in seq:
        dv = var[v]
        for u in sorted(kadj[v]):
            if u > v:
                du = var[u]
                for c, x in dv.items():
                    y = du.get(c)
                    if y:
                        clauses.append([-x, -y])
    meta["kv"] = kv
    meta["order"] = list(order)
    return nv, clauses, meta


def decode(model_lits, instance, meta):
    n = int(instance.get("n", 0) or 0)
    pos = set(int(l) for l in model_lits if int(l) > 0)
    col = [None] * n
    for v, cs, ids in meta.get("kv", []):
        col[v] = next((c for c, x in zip(cs, ids) if x in pos), cs[0] if cs else None)
    order = meta.get("order", [])
    if order:
        _, L, adj, _ = _read(instance)
        for v in reversed(order):
            used = set(col[u] for u in adj[v])
            col[v] = next((c for c in L[v] if c not in used), L[v][0] if L[v] else None)
    return {"coloring": col}
