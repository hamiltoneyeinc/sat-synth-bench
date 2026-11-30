"""SAT encoder for the `additive_comb` family (stdlib only, deterministic).

Encoding
  * k == 2 : one Boolean per integer (false = colour 0, true = colour 1).
  * k != 2 : direct encoding x[i][c] with at-least-one and (for small k) pairwise
             at-most-one.  AMO is redundant for soundness: every forbidden-set
             clause is purely negative, so any true colour may be decoded.
  * Each rule is expanded in polynomial time into the family of forbidden integer
    sets of its colour (equation solutions as sets {x,y,z}, arithmetic
    progressions); families are deduplicated and subsumption-reduced, and one
    clause is emitted per set and colour.
Symmetry breaking (every condition is verified on the emitted families)
  Let P be a fixed order of the integers in which i and N+1-i are adjacent, and
  compare colourings lexicographically along P with colours ordered numerically.
  * colours with identical families are interchangeable -> value precedence
    along P inside every such class;
  * if every family is closed under i -> N+1-i the reflection R is a symmetry ->
    truncated lex-leader clauses  col <= col.R  and  col <= s.col.R  where s swaps
    the first two colours of an interchangeable class.
  All these clauses hold for the lex-smallest proper colouring of each orbit of
  the generated symmetry group, so satisfiability is preserved exactly.
"""
from itertools import combinations
from math import gcd

AMO_MAX_K = 10                       # pairwise at-most-one only up to this many colours
LEX_DEPTH = 48                       # mirrored pairs used per lex-leader chain
SUB_LIMIT = {1: 1 << 30, 2: 24, 3: 12}   # max set size checked against r-subsets


def _to_int(v, default=0):
    try:
        return int(v)
    except (TypeError, ValueError, OverflowError):
        return default


def _eq_sets(a, b, c, N, distinct, out):
    """All sets {x,y,z} within 1..N with a*x + b*y == c*z (only solutions visited)."""
    g = gcd(b, c)
    m = c // g
    inv = pow((b // g) % m, -1, m) if m > 1 else 0
    for x in range(1, N + 1):
        ax = a * x
        ymax = min(N, (c * N - ax) // b)
        if ymax < 1:
            break
        if ax % g:
            continue
        y0 = (-(ax // g) * inv) % m or m
        if a == b and y0 < x:          # x,y interchangeable: enumerate y >= x only
            y0 += (x - y0 + m - 1) // m * m
        for y in range(y0, ymax + 1, m):
            s = tuple(sorted({x, y, (ax + b * y) // c}))
            if len(s) == 3 or not distinct:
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
    sizes = {len(s) for s in fam}
    if len(sizes) <= 1:
        return frozenset(fam)
    small = sorted(r for r in sizes if r <= 3)

    def subsumed(s):
        n = len(s)
        for r in small:
            if r >= n or n > SUB_LIMIT[r]:
                break
            if any(t in fam for t in combinations(s, r)):
                return True
        return False

    return frozenset(s for s in fam if not subsumed(s))


def _closed_under_reflection(fam, N):
    R = N + 1
    return all(tuple(R - x for x in reversed(s)) in fam for s in fam)


def encode(instance: dict) -> tuple:
    N = _to_int(instance.get("N"))
    k = _to_int(instance.get("k"))
    meta = {"N": max(N, 0), "k": k}
    if N <= 0:                       # empty ground set: trivially colourable
        return 1, [[1]], meta
    if k <= 0:                       # no colours for a non-empty set
        return 1, [[1], [-1]], meta

    # ---- per-colour rule signatures ---------------------------------------
    eqs = [set() for _ in range(k)]
    apl = [0] * k
    for r in instance.get("rules") or []:
        if not isinstance(r, dict):
            continue
        c = _to_int(r.get("color"), -1)
        if not 0 <= c < k:
            continue                 # colour never used: rule is vacuous
        try:
            e = tuple(int(v) for v in r.get("eq") or ())
        except (TypeError, ValueError, OverflowError):
            e = ()
        if len(e) == 3 and min(e) > 0:
            g = gcd(gcd(e[0], e[1]), e[2])
            a, b = sorted((e[0] // g, e[1] // g))
            eqs[c].add((a, b, e[2] // g, bool(r.get("distinct", False))))
        L = _to_int(r.get("ap_len"))
        if L >= 3:                   # a shorter forbidden AP subsumes longer ones
            apl[c] = min(apl[c], L) if apl[c] else L

    cache, groups = {}, {}           # identical family -> interchangeable colours
    for c in range(k):
        sig = (frozenset(eqs[c]), apl[c])
        if sig not in cache:
            cache[sig] = _family(sig[0], sig[1], N)
        groups.setdefault(cache[sig], []).append(c)

    # ---- variables ----------------------------------------------------------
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
                cl.extend([-p, -q] for p, q in combinations(row, 2))

    # ---- forbidden monochromatic sets (and occurrence weights) ---------------
    deg = [0] * (N + 2)
    for fam, cols in groups.items():
        S = sorted(fam, key=lambda s: (len(s), s))
        for s in S:
            w = len(cols) << max(0, 6 - len(s))
            for x in s:
                deg[x] += w
        for c in cols:
            neg = [0] + [-lit(i, c) for i in range(1, N + 1)]
            cl.extend([neg[x] for x in s] for s in S)

    # ---- comparison order: heavy integers first, mirror pairs kept adjacent ---
    R = N + 1
    P = sorted(range(1, R), key=lambda i: (-(deg[i] + deg[R - i]), min(i, R - i), i))

    # ---- value precedence along P inside each class of interchangeable colours
    for cols in groups.values():
        for j in range(len(cols) - 1):
            a, b = cols[j], cols[j + 1]
            cl.append([-lit(P[0], b)])       # b cannot appear before a has appeared
            if k == 2:
                continue                     # P[0] has colour 0: nothing more to say
            prev = lit(P[0], a)              # prev = "a is used on P[0..t-1]"
            for t in range(1, N):
                cl.append([-lit(P[t], b), prev])
                if t == N - 1:
                    break
                nv += 1
                xa = lit(P[t], a)
                cl.append([-xa, nv])
                cl.append([-prev, nv])
                cl.append([-nv, prev, xa])
                prev = nv

    # ---- reflection symmetry: col <=lex col.R and col <=lex swap.col.R --------
    if k >= 2 and N >= 2 and all(_closed_under_reflection(f, N) for f in groups):
        ident = list(range(k))
        perms = [ident]
        for cols in groups.values():
            if len(cols) > 1:
                sg = ident[:]
                sg[cols[0]], sg[cols[1]] = cols[1], cols[0]
                perms.append(sg)
        depth = LEX_DEPTH * (4 if k == 2 else 1)
        seq = [i for i in P if 2 * i <= R]   # first member of each pair / midpoint
        for sg in perms:
            prev, cnt = 0, 0
            for i in seq:
                j = R - i
                pre = [-prev] if prev else []
                if i == j:                   # fixed point: compare c with sg(c)
                    bad = [p for p in range(k) if sg[p] < p]
                    if not bad:
                        continue             # always equal, keep comparing
                    cl.extend(pre + [-lit(i, p)] for p in bad)
                    break                    # truncate (sound) after the fixed point
                # prefix equal -> not (colour(i) = p  and  sg(colour(j)) = q < p)
                cl.extend(pre + [-lit(i, p), -lit(j, sg[q])]
                          for p in range(k) for q in range(p))
                cnt += 1
                if cnt >= depth:
                    break
                nv += 1                      # nv <- prefix equal and this pair equal
                cl.extend(pre + [-lit(i, p), -lit(j, sg[p]), nv] for p in range(k))
                prev = nv

    if not cl:
        cl.append([1])
    return nv, cl, meta


def decode(model_lits: list, instance: dict, meta: dict) -> dict:
    meta = meta or {}
    N = _to_int(meta.get("N", instance.get("N")))
    k = _to_int(meta.get("k", instance.get("k")))
    if N <= 0:
        return {"coloring": []}
    pos = {l for l in model_lits if l > 0}
    if k == 2:
        return {"coloring": [1 if i in pos else 0 for i in range(1, N + 1)]}
    col = []
    for i in range(1, N + 1):
        base = (i - 1) * k + 1
        col.append(next((c for c in range(k) if base + c in pos), 0))
    return {"coloring": col}
