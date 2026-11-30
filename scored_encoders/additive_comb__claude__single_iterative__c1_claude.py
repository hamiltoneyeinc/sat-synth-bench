"""SAT encoder for the `additive_comb` family (stdlib only, deterministic).

Variables
  k == 2 : one variable per integer x (true = colour 1, false = colour 0).
  k != 2 : direct encoding v(x,c) = (x-1)*k + c + 1 with exactly-one colour per integer.
Constraints
  Every forbidden monochromatic set S of colour c (a solution set {x,y,z} of
  a*x + b*y = cc*z, or an arithmetic progression) gives the clause OR_{e in S} -v(e,c).
  Forbidden sets are deduplicated and subsumed sets are dropped per colour.
Symmetry breaking (sound)
  Colours whose forbidden families are identical are interchangeable.  Inside
  each such class c_1 < c_2 < ... we impose value precedence: colour c_{j+1} may
  be used at x only if c_j is used at some y < x.  Any valid colouring can be
  relabelled inside each class by order of first occurrence, so
  satisfiability is preserved exactly.
"""
from itertools import combinations
from math import gcd, comb


def _families(N, k, rules):
    """Per colour: set of sorted tuples, each a forbidden monochromatic set."""
    fam = [set() for _ in range(k)]
    for r in rules:
        if not isinstance(r, dict):
            continue
        c = r.get("color")
        if not isinstance(c, int) or c < 0 or c >= k:
            continue  # no integer ever gets a colour outside 0..k-1
        S = fam[c]
        eq = r.get("eq") or ()
        if len(eq) == 3 and eq[0] > 0 and eq[1] > 0 and eq[2] > 0:
            a, b, cc = int(eq[0]), int(eq[1]), int(eq[2])
            dist = bool(r.get("distinct", False))
            step = cc // gcd(b, cc)      # period of y solving b*y = -a*x (mod cc)
            lim = cc * N
            for x in range(1, N + 1):
                ax = a * x
                ymax = min(N, (lim - ax) // b)
                if ymax < 1:
                    break                # only gets smaller as x grows
                y0 = 0
                for y in range(1, min(step, ymax) + 1):
                    if (ax + b * y) % cc == 0:
                        y0 = y
                        break
                if not y0:
                    continue
                for y in range(y0, ymax + 1, step):
                    z = (ax + b * y) // cc   # 1 <= z <= N by construction
                    if dist and (x == y or x == z or y == z):
                        continue
                    S.add(tuple(sorted({x, y, z})))
        L = r.get("ap_len") or 0
        if isinstance(L, int) and L >= 3:
            span = L - 1
            for d in range(1, (N - 1) // span + 1):
                for s in range(1, N - span * d + 1):
                    S.add(tuple(range(s, s + span * d + 1, d)))
    return fam


def _minimize(S):
    """Drop forbidden sets that strictly contain another forbidden set."""
    sizes = sorted({len(t) for t in S})
    if len(sizes) < 2:
        return S
    out = set()
    for t in S:
        n = len(t)
        sub = False
        for r in sizes:
            if r >= n:
                break
            if comb(n, r) > 400:
                continue  # optional optimisation only; skipping is always sound
            for s in combinations(t, r):
                if s in S:
                    sub = True
                    break
            if sub:
                break
        if not sub:
            out.add(t)
    return out


def encode(instance):
    N = int(instance.get("N", 0) or 0)
    k = int(instance.get("k", 0) or 0)
    rules = instance.get("rules") or []
    meta = {"N": N, "k": k}
    if N <= 0:
        return 1, [[1]], meta            # nothing to colour: trivially satisfiable
    if k <= 0:
        return 1, [[1], [-1]], meta      # integers exist but no colours

    fam = [_minimize(S) for S in _families(N, k, rules)]
    clauses = []

    if k == 2:
        nv = N

        def P(x, c):
            return x if c else -x
    else:
        nv = N * k

        def P(x, c):
            return (x - 1) * k + c + 1

        for x in range(1, N + 1):
            base = (x - 1) * k
            clauses.append([base + c + 1 for c in range(k)])
            for c1 in range(k):
                for c2 in range(c1 + 1, k):
                    clauses.append([-(base + c1 + 1), -(base + c2 + 1)])

    # forbidden monochromatic sets
    for c in range(k):
        for t in sorted(fam[c]):
            clauses.append([-P(e, c) for e in t])

    # symmetry breaking between colours with identical forbidden families
    groups = {}
    for c in range(k):
        groups.setdefault(frozenset(fam[c]), []).append(c)
    for g in sorted(groups.values()):
        if len(g) < 2:
            continue
        if k == 2:
            clauses.append([-P(1, 1)])   # integer 1 takes colour 0
            continue
        for j in range(len(g) - 1):
            cj, cn = g[j], g[j + 1]
            clauses.append([-P(1, cn)])  # c_{j+1} cannot be used at x = 1
            prev = 0
            for x in range(1, N):
                nv += 1
                u = nv                   # u <-> colour cj used at some y <= x
                clauses.append([-P(x, cj), u])
                if prev:
                    clauses.append([-prev, u])
                    clauses.append([-u, prev, P(x, cj)])
                else:
                    clauses.append([-u, P(x, cj)])
                clauses.append([-P(x + 1, cn), u])
                prev = u
    return nv, clauses, meta


def decode(model_lits, instance, meta):
    N = int(meta.get("N", 0))
    k = int(meta.get("k", 0))
    if N <= 0:
        return {"coloring": []}
    pos = {l for l in model_lits if l > 0}
    if k == 2:
        return {"coloring": [1 if x in pos else 0 for x in range(1, N + 1)]}
    col = []
    for x in range(1, N + 1):
        base = (x - 1) * k
        col.append(next((c for c in range(k) if base + c + 1 in pos), 0))
    return {"coloring": col}
