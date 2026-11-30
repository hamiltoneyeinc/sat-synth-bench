"""SAT encoder for list_coloring: direct encoding on a reduced kernel.

Everything below is polynomial-time constraint generation; CaDiCaL does all search.
  1. Drop edges whose endpoint lists are disjoint (they can never conflict).
  2. Peel vertices that can always be coloured last (fewer live neighbours than
     list colours, or a list colour no live neighbour owns).  decode() colours
     them greedily in reverse removal order.  The kernel is an induced
     sub-instance, hence equisatisfiable.  If everything peels, the full
     instance is encoded instead (no trivial short-circuit).
  3. Merge false twins (same kernel neighbourhood and same list): a twin is
     non-adjacent to its representative and may copy its colour.
  4. Symmetry breaking, per connected component: colours owned by exactly the
     same vertices are interchangeable.  For such a class c_0 < c_1 < ... and a
     vertex sequence q_0, q_1, ... (greedy clique first), relabel the class in
     order of first use along the sequence: q_i never uses c_j with j > i, and
     c_j at position p needs c_{j-1} at an earlier position (value precedence).
     Classes are disjoint colour sets permuted independently, so this is sound.
  5. Direct encoding: one variable for 2-colour domains, else ALO + AMO; one
     binary clause per edge and shared colour.
  6. Implied clauses: in a clique whose domains span exactly |clique| colours,
     every colour of the span is used by some clique vertex (Hall tightness).
"""


def _prep(instance):
    n = int(instance.get("n", 0) or 0)
    raw = instance.get("lists") or []
    lists = [sorted(set(int(c) for c in (raw[v] if v < len(raw) else []))) for v in range(n)]
    lsets = [set(l) for l in lists]
    adj = [set() for _ in range(n)]
    bad = any(not l for l in lists)
    for e in instance.get("edges") or []:
        u, v = int(e[0]), int(e[1])
        if not (0 <= u < n and 0 <= v < n):
            continue
        if u == v:
            bad = True  # a self-loop can never be properly coloured
        elif not lsets[u].isdisjoint(lsets[v]):
            adj[u].add(v)
            adj[v].add(u)
    return n, lists, [sorted(a) for a in adj], bad


def _peel(n, lists, adj):
    """Iteratively remove vertices that are always colourable after the rest."""
    cnt = []
    for v in range(n):
        cv = dict.fromkeys(lists[v], 0)
        for u in adj[v]:
            for c in lists[u]:
                if c in cv:
                    cv[c] += 1
        cnt.append(cv)
    deg = [len(a) for a in adj]
    alive, queued = [True] * n, [False] * n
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
        for u in adj[v]:
            if alive[u]:
                deg[u] -= 1
                cu = cnt[u]
                hit = deg[u] < len(lists[u])
                for c in lists[v]:
                    if c in cu:
                        cu[c] -= 1
                        if cu[c] == 0:
                            hit = True
                if hit and not queued[u]:
                    queued[u] = True
                    stack.append(u)
    return alive, order


def _symmetry(reps, lists, radj):
    """Per component, find interchangeable colour classes; return (vertex sequence, colours)."""
    comp = {}
    for s in reps:
        if s not in comp:
            comp[s] = s
            stack = [s]
            while stack:
                for y in radj[stack.pop()]:
                    if y not in comp:
                        comp[y] = s
                        stack.append(y)
    occ = {}
    for v in reps:
        for c in lists[v]:
            occ.setdefault((comp[v], c), []).append(v)
    groups = {}
    for key in sorted(occ):
        groups.setdefault(tuple(occ[key]), []).append(key[1])
    plans = []
    for sig, cls in groups.items():
        m = len(cls)
        if m < 2:
            continue
        members = set(sig)
        rank = sorted(sig, key=lambda x: (-len(radj[x]), x))
        best = []
        for s in rank[:12]:
            cl, cand = [s], radj[s] & members
            while cand:
                if len(cand) <= 48:
                    w = max(cand, key=lambda x: (len(radj[x] & cand), len(radj[x]), -x))
                else:
                    w = max(cand, key=lambda x: (len(radj[x]), -x))
                cl.append(w)
                cand = cand & radj[w]
            if len(cl) > len(best):
                best = cl
        inb = set(best)
        rest = sorted((x for x in rank if x not in inb),
                      key=lambda x: (-len(radj[x] & inb), -len(radj[x]), x))
        limit = max(m + 16, 2000 // (m - 1))
        plans.append(((best + rest)[:limit], cls))
    return plans


def _amo(xs, clauses, nv):
    """At-most-one: pairwise up to 6 literals, otherwise split with commander variables."""
    while len(xs) > 6:
        nv += 1
        head = xs[:3] + [nv]
        clauses.extend([-head[i], -head[j]] for i in range(4) for j in range(i + 1, 4))
        xs = [-nv] + xs[3:]
    clauses.extend([-xs[i], -xs[j]] for i in range(len(xs)) for j in range(i + 1, len(xs)))
    return nv


def _covers(reps, radj, lit, clauses):
    """Implied clauses: a clique whose domains span exactly |clique| colours uses all of them."""
    dom = {v: frozenset(lit[v]) for v in reps}
    seen, work, emitted = set(), 0, 0
    for u in sorted(reps, key=lambda x: (len(dom[x]), -len(radj[x]), x)):
        if work > 500000 or emitted > 6000:
            break
        cl, span, cand = [u], set(dom[u]), set(radj[u])
        while cand and len(span) >= len(cl):
            work += len(cand)
            w = min(cand, key=lambda x: (len(dom[x] - span), len(dom[x]), -len(radj[x]), x))
            cl.append(w)
            span |= dom[w]
            cand &= radj[w]
            if len(span) == len(cl) >= 3:
                key = frozenset(cl)
                if key not in seen:
                    seen.add(key)
                    for c in sorted(span):
                        clauses.append([lit[x][c] for x in cl if c in dom[x]])
                    emitted += len(span)


def encode(instance):
    n, lists, adj, bad = _prep(instance)
    meta = {"order": [], "twins": [], "reps": [], "info": []}
    if n == 0:
        return 1, [[1]], meta
    if bad:  # degenerate: a vertex with an empty list, or a self-loop
        return 1, [[1], [-1]], meta

    alive, order = _peel(n, lists, adj)
    if not any(alive):
        alive, order = [True] * n, []  # never short-circuit: encode everything

    # False twins: identical kernel neighbourhood and identical list.
    seen, twins, reps, kadj = {}, [], [], {}
    for v in range(n):
        if alive[v]:
            kadj[v] = frozenset(u for u in adj[v] if alive[u])
            r = seen.setdefault((kadj[v], tuple(lists[v])), v)
            if r == v:
                reps.append(v)
            else:
                twins.append([v, r])
    rset = set(reps)
    radj = {v: kadj[v] & rset for v in reps}

    plans = _symmetry(reps, lists, radj)
    forbid = {v: set() for v in reps}
    for seq, cls in plans:
        for i, v in enumerate(seq[:len(cls) - 1]):
            forbid[v].update(cls[i + 1:])

    # Variables: low-degree vertices first so the dense core gets the highest indices.
    clauses, nv, lit = [], 0, {}
    for v in sorted(reps, key=lambda x: (len(radj[x]), x)):
        dom = [c for c in lists[v] if c not in forbid[v]]
        if len(dom) == 2:
            nv += 1
            lit[v] = {dom[0]: nv, dom[1]: -nv}
        else:
            xs = list(range(nv + 1, nv + len(dom) + 1))
            nv += len(dom)
            lit[v] = dict(zip(dom, xs))
            clauses.append(xs)              # at least one colour
            nv = _amo(xs, clauses, nv)      # at most one colour

    # Edge conflicts.
    for v in reps:
        lv = lit[v]
        for u in adj[v]:
            if u > v and u in lit:
                lu = lit[u]
                for c, x in lv.items():
                    y = lu.get(c)
                    if y is not None:
                        clauses.append([-x, -y])

    # Value precedence along each class sequence (ladder of one-sided prefix variables).
    for seq, cls in plans:
        last = len(seq) - 1
        for j in range(1, min(len(cls), len(seq))):
            a, b = cls[j - 1], cls[j]
            prev = lit[seq[j - 1]][a]
            for p in range(j, last + 1):
                lp = lit[seq[p]]
                clauses.append([-lp[b], prev])
                if p < last:
                    nv += 1
                    clauses.append([-nv, prev, lp[a]])
                    prev = nv

    _covers(reps, radj, lit, clauses)

    if not clauses:
        nv += 1
        clauses.append([nv])
    meta = {"order": order, "twins": twins, "reps": reps,
            "info": [[[x, c] for c, x in lit[v].items()] for v in reps]}
    return nv, clauses, meta


def decode(model_lits, instance, meta):
    n, lists, adj, _ = _prep(instance)
    pos = set(l for l in model_lits if l > 0)
    col = [None] * n
    for v, pairs in zip(meta["reps"], meta["info"]):
        for x, c in pairs:
            if (abs(x) in pos) == (x > 0):
                col[v] = int(c)
                break
    for w, r in meta["twins"]:
        col[w] = col[r]
    # Peeled vertices: reverse removal order guarantees a free colour.
    for v in reversed(meta["order"]):
        used = set(col[u] for u in adj[v] if col[u] is not None)
        free = [c for c in lists[v] if c not in used]
        col[v] = free[0] if free else (lists[v][0] if lists[v] else 0)
    for v in range(n):
        if col[v] is None:
            col[v] = lists[v][0] if lists[v] else 0
    return {"coloring": col}
