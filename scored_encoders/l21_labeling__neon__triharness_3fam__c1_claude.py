"""SAT encoder for L(2,1)-labeling (family `l21_labeling`).

Direct encoding: x[v][c] <=> f(v) == c, for c in 0..s (s = effective span).

Clauses
  * exactly-one label per vertex (ALO + AMO; AMO pairwise or cut-encoding),
  * dist 1 : forbid (c,c), (c,c+1), (c+1,c)            (binary clauses),
  * dist 2 : forbid (c,c)                              (binary clauses),
  * implied degree clauses (hold in EVERY valid labeling, hence sound):
      the deg(v) neighbours of v are pairwise at distance <= 2, so they carry
      pairwise distinct labels, none within 1 of f(v).  If f(v)=c blocks b
      labels and deg(v) > (s+1)-b then f(v) != c (unit).  If deg(v) == (s+1)-b
      then every unblocked label is used by some neighbour (surjectivity).
  * symmetry breaking (sound): f -> s - f restricted to one connected
    component maps valid labelings to valid labelings.  Per component pick a
    vertex v0 and a neighbour v1 and require the lex-leader of that
    involution: f(v0) <= s/2, and if f(v0) == s/2 then f(v1) <= s/2.
    Isolated vertices are unconstrained and get label 0.
  * span capping (sound): a labeling with span min(2(n-1), D^2+2D) always
    exists (distinct even labels / greedy bound), so larger spans are
    equisatisfiable with the capped one and capped witnesses stay valid.

Literals fixed false by unit clauses are dropped from the other clauses
(plain unit resolution; the formula stays logically equivalent).
"""


def _graph(instance):
    n = int(instance.get("n", 0) or 0)
    if n < 0:
        n = 0
    adj = [set() for _ in range(n)]
    for e in instance.get("edges", None) or []:
        u, v = int(e[0]), int(e[1])
        if u != v and 0 <= u < n and 0 <= v < n:
            adj[u].add(v)
            adj[v].add(u)
    return n, adj


def _amo(lits, clauses, nv):
    """At-most-one over lits; returns the updated variable counter."""
    lits = list(lits)
    while len(lits) > 6:
        nv += 1
        grp = lits[:3] + [nv]
        for i in range(4):
            for j in range(i + 1, 4):
                clauses.append([-grp[i], -grp[j]])
        lits = [-nv] + lits[3:]
    m = len(lits)
    for i in range(m):
        for j in range(i + 1, m):
            clauses.append([-lits[i], -lits[j]])
    return nv


def encode(instance):
    n, adj = _graph(instance)
    span = int(instance.get("span", -1))
    if n <= 0:
        return 1, [[1]], {"n": 0, "k": 0}
    if span < 0:
        return 1, [[1], [-1]], {"n": n, "k": 0}

    nbr = [sorted(a) for a in adj]
    deg = [len(a) for a in nbr]
    D = max(deg)
    s = min(span, 2 * (n - 1), D * D + 2 * D)
    k = s + 1

    # ---- domains: degree-based implied pruning -------------------------
    ok = [[True] * k for _ in range(n)]
    for v in range(n):
        d = deg[v]
        row = ok[v]
        if d == 0:
            for c in range(1, k):
                row[c] = False  # isolated vertex: unconstrained, fix to 0
            continue
        for c in range(k):
            blocked = 1 + (1 if c > 0 else 0) + (1 if c < s else 0)
            if d > k - blocked:
                row[c] = False

    # ---- symmetry breaking: label reversal per connected component -----
    sym = []
    seen = [False] * n
    for r in range(n):
        if seen[r] or deg[r] == 0:
            continue
        comp = [r]
        seen[r] = True
        i = 0
        while i < len(comp):
            for w in nbr[comp[i]]:
                if not seen[w]:
                    seen[w] = True
                    comp.append(w)
            i += 1
        v0 = max(comp, key=lambda x: (deg[x], -x))
        row = ok[v0]
        for c in range(k):
            if 2 * c > s:
                row[c] = False
        if s % 2 == 0:
            v1 = max(nbr[v0], key=lambda x: (deg[x], -x))
            sym.append((v0, v1))

    clauses = []
    nv = n * k

    # ---- exactly one label per vertex ----------------------------------
    for v in range(n):
        base = v * k + 1
        row = ok[v]
        lits = []
        for c in range(k):
            if row[c]:
                lits.append(base + c)
            else:
                clauses.append([-(base + c)])
        if not lits:
            # empty domain: full ALO clashes with the units above (UNSAT)
            clauses.append([base + c for c in range(k)])
        else:
            clauses.append(lits)
            nv = _amo(lits, clauses, nv)

    # ---- distance-1 and distance-2 conflicts ---------------------------
    for u in range(n):
        ou = ok[u]
        bu = u * k + 1
        cu = [c for c in range(k) if ou[c]]
        if not cu:
            continue
        d2 = set()
        for w in nbr[u]:
            for v in nbr[w]:
                if v > u:
                    d2.add(v)
            if w > u:
                ov = ok[w]
                bv = w * k + 1
                for c in cu:
                    a = -(bu + c)
                    if ov[c]:
                        clauses.append([a, -(bv + c)])
                    if c > 0 and ov[c - 1]:
                        clauses.append([a, -(bv + c - 1)])
                    if c < s and ov[c + 1]:
                        clauses.append([a, -(bv + c + 1)])
        d2 -= adj[u]
        for v in sorted(d2):
            ov = ok[v]
            bv = v * k + 1
            for c in cu:
                if ov[c]:
                    clauses.append([-(bu + c), -(bv + c)])

    # ---- implied surjectivity clauses for tight neighbourhoods ---------
    for v in range(n):
        d = deg[v]
        if d == 0:
            continue
        row = ok[v]
        base = v * k + 1
        for c in range(k):
            if not row[c]:
                continue
            blocked = 1 + (1 if c > 0 else 0) + (1 if c < s else 0)
            if d != k - blocked:
                continue
            for c2 in range(k):
                if c2 < c - 1 or c2 > c + 1:
                    cl = [-(base + c)]
                    for u in nbr[v]:
                        if ok[u][c2]:
                            cl.append(u * k + c2 + 1)
                    clauses.append(cl)

    # ---- second level of the reversal lex-leader (s even) --------------
    h = s // 2
    for v0, v1 in sym:
        if not ok[v0][h]:
            continue
        a = -(v0 * k + h + 1)
        row = ok[v1]
        for c in range(h + 1, k):
            if row[c]:
                clauses.append([a, -(v1 * k + c + 1)])

    return nv, clauses, {"n": n, "k": k}


def decode(model_lits, instance, meta):
    n = int(meta.get("n", 0))
    k = int(meta.get("k", 0))
    if n <= 0:
        return {"labeling": []}
    pos = set()
    for l in model_lits:
        if l > 0:
            pos.add(l)
    labeling = []
    for v in range(n):
        base = v * k + 1
        f = 0
        for c in range(k):
            if base + c in pos:
                f = c
                break
        labeling.append(f)
    return {"labeling": labeling}
