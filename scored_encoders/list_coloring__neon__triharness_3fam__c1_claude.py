"""SAT encoder for list_coloring.

Direct encoding (one literal per vertex/colour, at-least-one clause per vertex,
one binary conflict clause per edge and shared colour).  At-most-one clauses are
omitted: they are blocked clauses, and decode() picks any true colour.

Polynomial, satisfiability-preserving reductions done before encoding:
  * peeling: a vertex is removed when it has more colours than (still present)
    neighbours sharing a colour with it, or owns a colour no present neighbour
    may use; decode() re-inserts such vertices greedily in reverse order.
  * value symmetry: colours contained in exactly the same lists are
    interchangeable, so for a fixed vertex sequence the i-th vertex may only use
    the first i+1 colours of such a class (value precedence, clique first).
  * vertices with exactly two colours use a single Boolean variable.
"""


def _prep(instance):
    n = int(instance.get("n", 0) or 0)
    raw = list(instance.get("lists", []) or [])
    lists = [sorted(set(int(c) for c in (raw[v] if v < len(raw) else [])))
             for v in range(n)]
    adj = [set() for _ in range(n)]
    bad = False
    for e in instance.get("edges", []) or []:
        u, v = int(e[0]), int(e[1])
        if u == v:
            bad = bad or 0 <= u < n          # self loop: never colourable
        elif 0 <= u < n and 0 <= v < n:
            adj[u].add(v)
            adj[v].add(u)
    return n, lists, adj, bad


def _peel(n, lists, adj):
    """Remove vertices that can always be coloured after all remaining ones."""
    ls = [set(L) for L in lists]
    sh = [{} for _ in range(n)]      # sh[v][w]: colours shared by neighbours v, w
    cc = [{} for _ in range(n)]      # cc[v][c]: active neighbours of v allowing c
    for v in range(n):
        lv, cv = ls[v], cc[v]
        for w in sorted(adj[v]):
            if w > v:
                s = lv & ls[w]
                if s:
                    s = tuple(sorted(s))
                    sh[v][w] = s
                    sh[w][v] = s
                    cw = cc[w]
                    for c in s:
                        cv[c] = cv.get(c, 0) + 1
                        cw[c] = cw.get(c, 0) + 1
    size = [len(L) for L in lists]
    deg = [len(d) for d in sh]
    active = [True] * n
    order = []
    stack = [v for v in range(n - 1, -1, -1)
             if size[v] > deg[v] or len(cc[v]) < size[v]]
    while stack:
        v = stack.pop()
        if not active[v]:
            continue
        active[v] = False
        order.append(v)
        for w, s in sh[v].items():
            if active[w]:
                deg[w] -= 1
                cw = cc[w]
                for c in s:
                    if cw[c] == 1:
                        del cw[c]
                    else:
                        cw[c] -= 1
                if size[w] > deg[w] or len(cw) < size[w]:
                    stack.append(w)
    return active, order


def _greedy_clique(start, pool, kadj, limit):
    seq = [start]
    cand = pool & kadj[start]
    while cand and len(seq) < limit:
        if len(cand) > 1500:
            v = max(cand, key=lambda w: (len(kadj[w]), -w))
        else:
            v = max(cand, key=lambda w: (len(kadj[w] & cand), -w))
        seq.append(v)
        cand &= kadj[v]
    return seq


def _order(vs, kadj, limit):
    """Vertex sequence of length <= limit: greedy clique, then dense extension."""
    pool = set(vs)
    limit = min(limit, len(vs))
    best = []
    for s in sorted(vs, key=lambda w: (-len(kadj[w]), w))[:6]:
        q = _greedy_clique(s, pool, kadj, limit)
        if len(q) > len(best):
            best = q
        if len(best) >= limit:
            break
    seq = best
    if len(seq) < limit:
        chosen = set(seq)
        cnt = {}
        for v in seq:
            for w in kadj[v]:
                cnt[w] = cnt.get(w, 0) + 1
        while len(seq) < limit:
            v = max((w for w in vs if w not in chosen),
                    key=lambda w: (cnt.get(w, 0), len(kadj[w]), -w))
            seq.append(v)
            chosen.add(v)
            for w in kadj[v]:
                cnt[w] = cnt.get(w, 0) + 1
    return seq


def _break_symmetry(K, kl, kadj):
    """Sound value-precedence pruning for classes of interchangeable colours."""
    occ = {}
    for v in K:
        for c in kl[v]:
            occ.setdefault(c, []).append(v)
    groups = {}
    for c in sorted(occ):
        groups.setdefault(tuple(occ[c]), []).append(c)
    for vs, cs in groups.items():
        m = len(cs)
        if m < 2:
            continue
        # In some solution the j-th colour of the class first appears no earlier
        # than position j of the sequence, so position i never needs cs[i+1:].
        for i, v in enumerate(_order(vs, kadj, m - 1)):
            drop = set(cs[i + 1:])
            kl[v] = [c for c in kl[v] if c not in drop]


def encode(instance):
    n, lists, adj, bad = _prep(instance)
    if n <= 0:
        return 1, [[1]], {"vars": [], "order": []}
    if bad or any(not L for L in lists):
        return 1, [[1], [-1]], {"vars": [], "order": [], "unsat": True}
    active, order = _peel(n, lists, adj)
    if len(order) == n:                 # fully reducible: encode everything
        active, order = [True] * n, []
    K = [v for v in range(n) if active[v]]
    kadj = {v: {w for w in adj[v] if active[w]} for v in K}
    kl = {v: list(lists[v]) for v in K}
    _break_symmetry(K, kl, kadj)

    lit = {}
    info = []
    clauses = []
    nv = 0
    for v in K:
        cs = kl[v]
        base = nv + 1
        if len(cs) == 2:                # one variable: true -> cs[0], false -> cs[1]
            lit[v] = {cs[0]: base, cs[1]: -base}
            nv += 1
        else:
            lit[v] = {c: base + i for i, c in enumerate(cs)}
            clauses.append(list(range(base, base + len(cs))))
            nv += len(cs)
        info.append([v, cs, base])
    for u in K:
        du = lit[u]
        for w in sorted(kadj[u]):
            if w > u:
                dw = lit[w]
                a, b = (du, dw) if len(du) <= len(dw) else (dw, du)
                for c, x in a.items():
                    y = b.get(c)
                    if y is not None:
                        clauses.append([-x, -y])
    if not clauses:                     # keep the CNF well formed and non-empty
        nv += 1
        clauses.append([nv])
    return nv, clauses, {"vars": info, "order": order}


def decode(model_lits, instance, meta):
    n, lists, adj, _ = _prep(instance)
    pos = {l for l in model_lits if l > 0}
    col = [None] * n
    for v, cs, base in meta.get("vars", []):
        if len(cs) == 2:
            col[v] = cs[0] if base in pos else cs[1]
        else:
            for i, c in enumerate(cs):
                if base + i in pos:
                    col[v] = c
                    break
    order = [v for v in reversed(meta.get("order", []))]
    seen = set(order)
    order += [v for v in range(n) if col[v] is None and v not in seen]
    for v in order:                     # greedy completion of peeled vertices
        used = {col[w] for w in adj[v]}
        col[v] = next((c for c in lists[v] if c not in used),
                      lists[v][0] if lists[v] else 0)
    return {"coloring": col}
