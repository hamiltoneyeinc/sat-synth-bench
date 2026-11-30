"""SAT encoder for the `additive_comb` family (stdlib only, deterministic).

Encoding
  * k == 2 : one Boolean per integer (false = colour 0, true = colour 1).
  * k != 2 : direct encoding x[i][c] with at-least-one (and pairwise at-most-one
             for small k; it is redundant for soundness because every forbidden-set
             clause is purely negative, so any true colour may be decoded).
  * Each rule is expanded (polynomial time) into the family of forbidden integer
    sets of its colour; one clause per (deduplicated, subsumption-reduced) set.
Symmetry breaking (all conditions are verified on the emitted families):
  * colours whose forbidden families are identical are interchangeable ->
    value-precedence chain inside every such class;
  * if every family is closed under i -> N+1-i, the reflection is a symmetry ->
    (truncated) lex-leader constraint  colouring <=lex reversed colouring.
  Both sets of clauses are implied for the lexicographically smallest proper
  colouring of each orbit of the generated symmetry group, hence sound.
"""
from itertools import combinations
from math import gcd

AMO_MAX_K = 10   # pairwise at-most-one only up to this many colours
LEX_DEPTH = 50   # number of mirrored pairs used by the reflection lex-leader


def _inv(a, m):
    try:
        return pow(a, -1, m)
    except (ValueError, TypeError):  # very old Pythons
        return next(t for t in range(1, m) if (a * t) % m == 1)


def _to_int(v, default=0):
    try:
        return int(v)
    except (TypeError, ValueError):
        return default


def _eq_triple(e):
    try:
        t = tuple(int(v) for v in e)
    except (TypeError, ValueError):
        return None
    return t if len(t) == 3 and min(t) > 0 else None


def _eq_sets(a, b, c, N, distinct, out):
    """All sets {x,y,z} in 1..N with a*x + b*y == c*z (only real solutions visited)."""
    g = gcd(b, c)
    m = c // g
    inv = _inv((b // g) % m, m) if m > 1 else 0
    for x in range(1, N + 1):
        ax = a * x
        ymax = min(N, (c * N - ax) // b)
        if ymax < 1:
            break
        if ax % g:
            continue
        y0 = (-(ax // g) * inv) % m or m
        if a == b and y0 < x:          # x,y symmetric: enumerate y >= x only
            y0 += (x - y0 + m - 1) // m * m
        for y in range(y0, ymax + 1, m):
            z = (ax + b * y) // c
            s = tuple(sorted({x, y, z}))
            if distinct and len(s) < 3:
                continue
            out.add(s)


def _ap_sets(L, N, out):
    d = 1
    while (L - 1) * d < N:
        span = (L - 1) * d
        for s in range(1, N - span + 1):
            out.add(tuple(range(s, s + span + 1, d)))
        d += 1


def _family(eqs, L, N):
    """Reduced family of forbidden sets (sorted tuples) for one colour signature."""
    fam = set()
    for (a, b, c, dis) in sorted(eqs):
        _eq_sets(a, b, c, N, dis, fam)
    if L >= 3:
        _ap_sets(L, N, fam)
    small = sorted({len(s) for s in fam if len(s) <= 3})

    def subsumed(s):
        n = len(s)
        for r in small:
            if r >= n or (r == 3 and n > 16):
                break
            for t in combinations(s, r):
                if t in fam:
                    return True
        return False

    if len({len(s) for s in fam}) <= 1:
        return frozenset(fam)
    return frozenset(s for s in fam if not subsumed(s))


def _closed_under_reflection(fam, N):
    R = N + 1
    return all(tuple(R - x for x in reversed(s)) in fam for s in fam)


def encode(instance):
    N = _to_int(instance.get("N"))
    k = _to_int(instance.get("k"))
    rules = instance.get("rules") or []
    meta = {"N": max(N, 0), "k": k}
    if N <= 0:                       # empty ground set: trivially colourable
        return 1, [[1]], meta
    if k <= 0:                       # no colours for a non-empty set
        return 1, [[1], [-1]], meta

    # ---- per-colour rule signatures -------------------------------------
    eqs = [set() for _ in range(k)]
    apl = [0] * k
    for r in rules:
        c = r.get("color")
        try:
            c = int(c)
        except (TypeError, ValueError):
            continue
        if not 0 <= c < k:
            continue                 # colour never used: rule is vacuous
        e = _eq_triple(r.get("eq") or ())
        if e is not None:
            a, b, cc = e
            g = gcd(gcd(a, b), cc)
            a, b = sorted((a // g, b // g))
            eqs[c].add((a, b, cc // g, bool(r.get("distinct", False))))
        L = _to_int(r.get("ap_len"))
        if L >= 3:                   # a shorter forbidden AP subsumes longer ones
            apl[c] = L if not apl[c] else min(apl[c], L)

    cache = {}
    fams = []
    for c in range(k):
        sig = (frozenset(eqs[c]), apl[c])
        if sig not in cache:
            cache[sig] = _family(sig[0], sig[1], N)
        fams.append(cache[sig])

    groups = {}                      # identical family -> interchangeable colours
    for c in range(k):
        groups.setdefault(fams[c], []).append(c)

    # ---- variables ---------------------------------------------------------
    if k == 2:
        nv = N

        def lit(i, c):
            return i if c else -i
    else:
        nv = N * k

        def lit(i, c):
            return (i - 1) * k + c + 1

    cl = []
    if k != 2:
        for i in range(1, N + 1):
            row = [lit(i, c) for c in range(k)]
            cl.append(row)
            if k <= AMO_MAX_K:
                for p, q in combinations(row, 2):
                    cl.append([-p, -q])

    # ---- forbidden monochromatic sets ---------------------------------------
    for fam, cols in groups.items():
        S = sorted(fam)
        for c in cols:
            neg = [0] + [-lit(i, c) for i in range(1, N + 1)]
            cl.extend([neg[x] for x in s] for s in S)

    # ---- value precedence inside each class of interchangeable colours ------
    for fam, cols in groups.items():
        for j in range(len(cols) - 1):
            a, b = cols[j], cols[j + 1]
            cl.append([-lit(1, b)])  # b cannot appear before a has appeared
            if k == 2:
                continue             # integer 1 has colour 0: nothing more to say
            prev = 0
            for i in range(1, N):    # u = "colour a is used by some integer <= i"
                nv += 1
                u = nv
                xa = lit(i, a)
                cl.append([-xa, u])
                if prev:
                    cl.append([-prev, u])
                    cl.append([-u, prev, xa])
                else:
                    cl.append([-u, xa])
                cl.append([-lit(i + 1, b), u])
                prev = u

    # ---- reflection symmetry: colouring <=lex reversed colouring ------------
    if k >= 2 and N >= 2 and all(_closed_under_reflection(f, N) for f in groups):
        depth = min(N // 2, LEX_DEPTH)
        prev = 0
        for t in range(1, depth + 1):
            i, j = t, N + 1 - t
            pre = [-prev] if prev else []
            for p in range(k):
                for q in range(p):   # prefix equal -> not (colour(i) > colour(j))
                    cl.append(pre + [-lit(i, p), -lit(j, q)])
            if t == depth:
                break
            nv += 1
            e = nv                   # e <- prefix equal and colour(i) == colour(j)
            for p in range(k):
                cl.append(pre + [-lit(i, p), -lit(j, p), e])
            prev = e

    return nv, cl, meta


def decode(model_lits, instance, meta):
    meta = meta or {}
    N = _to_int(meta.get("N", instance.get("N")))
    k = _to_int(meta.get("k", instance.get("k")))
    if N <= 0:
        return {"coloring": []}
    pos = set(l for l in model_lits if l > 0)
    if k == 2:
        return {"coloring": [1 if i in pos else 0 for i in range(1, N + 1)]}
    col = []
    for i in range(1, N + 1):
        base = (i - 1) * k + 1
        col.append(next((c for c in range(k) if base + c in pos), 0))
    return {"coloring": col}
