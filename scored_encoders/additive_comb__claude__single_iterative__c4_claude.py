"""SAT encoder for the `additive_comb` family (stdlib only, deterministic).

Variables
  k == 2 : one variable per integer x (true = colour 1, false = colour 0).
  k != 2 : direct encoding v(x,c) = (x-1)*k + c + 1, exactly one colour per x.
Constraints
  Every forbidden monochromatic set S of colour c (a solution set {x,y,z} of
  a*x + b*y = cc*z, or an arithmetic progression) gives OR_{e in S} -v(e,c).
  Forbidden sets are deduplicated and subsumed sets are dropped per colour.
Symmetry breaking (each sound, and sound together)
  1. Colours with identical forbidden families are interchangeable.  Inside
     each such class c_0 < c_1 < ... we impose value precedence: c_{j+1} may be
     used at x only if c_j is used at some y < x (relabel by first occurrence).
  2. If every family is invariant under the reflection x -> N+1-x, reversing a
     valid colouring is valid, so a lex-leader constraint between a sequence
     and its mirror image keeps at least one of each colouring/reverse pair.
     a) No interchangeable colours (so (1) emits nothing): compare the colours
        directly, (col(1), col(2), ..) <=lex (col(N), col(N-1), ..).
     b) Otherwise compare s_i = [col(i) == col(i+1)], which is unchanged by
        any colour relabelling and mirrored by the reflection:
        (s_1, s_2, ..) <=lex (s_{N-1}, s_{N-2}, ..).  Reverse first if needed,
        then relabel as in (1): the relabelling keeps every s_i, so one valid
        colouring satisfies (1) and (2b) simultaneously.
"""
from itertools import combinations
from math import gcd, comb


def _int(v):
    """v as an int when it is integer-valued, otherwise None."""
    try:
        i = int(v)
    except (TypeError, ValueError, OverflowError):
        return None
    return i if i == v else None


def _eq3(eq):
    """Return (a, b, cc) as positive ints, or None if the equation is inactive."""
    try:
        a, b, c = [_int(v) for v in eq]
    except (TypeError, ValueError):
        return None
    if a is None or b is None or c is None or min(a, b, c) <= 0:
        return None
    return a, b, c


def _families(N, k, rules):
    """Per colour: set of sorted tuples, each a forbidden monochromatic set."""
    fam = [set() for _ in range(k)]
    for r in rules:
        if not isinstance(r, dict):
            continue
        c = _int(r.get("color"))
        if c is None or c < 0 or c >= k:
            continue  # no integer ever gets a colour outside 0..k-1
        S = fam[c]
        abc = _eq3(r.get("eq"))
        if abc:
            a, b, cc = abc
            dist = bool(r.get("distinct", False))
            g = gcd(b, cc)
            step = cc // g               # period of y solving b*y = -a*x (mod cc)
            lim = cc * N
            for x in range(1, N + 1):
                ax = a * x
                ymax = min(N, (lim - ax) // b)   # guarantees z <= N
                if ymax < 1:
                    break                # only gets smaller as x grows
                if ax % g:
                    continue             # congruence has no solution
                y0 = 0
                for y in range(1, min(step, ymax) + 1):
                    if (ax + b * y) % cc == 0:
                        y0 = y
                        break
                if not y0:
                    continue
                for y in range(y0, ymax + 1, step):
                    z = (ax + b * y) // cc       # 1 <= z <= N by construction
                    if dist and (x == y or x == z or y == z):
                        continue
                    S.add(tuple(sorted({x, y, z})))
        L = _int(r.get("ap_len"))
        if L is not None and L >= 3:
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


def _reflective(N, fam):
    """True iff every colour's forbidden family is closed under x -> N+1-x."""
    for S in fam:
        for t in S:
            if tuple(N + 1 - e for e in reversed(t)) not in S:
                return False
    return True


def encode(instance):
    N = _int(instance.get("N")) or 0
    k = _int(instance.get("k")) or 0
    rules = instance.get("rules") or []
    if not isinstance(rules, (list, tuple)):
        rules = []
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
            row = [P(x, c) for c in range(k)]
            clauses.append(row)
            for i in range(k):
                for j in range(i + 1, k):
                    clauses.append([-row[i], -row[j]])

    # forbidden monochromatic sets (short ones first)
    for c in range(k):
        for t in sorted(fam[c], key=lambda t: (len(t), t)):
            clauses.append([-P(e, c) for e in t])

    # (1) value precedence between colours with identical forbidden families
    groups = {}
    for c in range(k):
        groups.setdefault(frozenset(fam[c]), []).append(c)
    sym = False
    for grp in groups.values():          # insertion order: deterministic
        for idx in range(1, len(grp)):
            sym = True
            cj, cn = grp[idx - 1], grp[idx]
            # the idx-th member needs idx earlier class colours: unusable at x <= idx
            for x in range(1, min(idx, N) + 1):
                clauses.append([-P(x, cn)])
            if k == 2:
                continue                 # integer 1 has colour 0: nothing more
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

    # (2) reflection symmetry (lex-leader against the mirror image)
    m = (N - 1) // 2 if sym else N // 2
    if k >= 2 and m >= 1 and _reflective(N, fam):
        e = 0                            # e: compared prefixes equal so far
        for i in range(1, m + 1):
            pre = [-e] if e else []
            A = B = 0
            if sym:                      # (2b) "same colour as next" pattern
                pair = []
                for p in (i, N - i):     # s <-> colour(p) == colour(p+1)
                    nv += 1
                    for c in range(k):
                        clauses.append([-P(p, c), -P(p + 1, c), nv])
                        clauses.append([-nv, -P(p, c), P(p + 1, c)])
                    pair.append(nv)
                A, B = pair
            elif k == 2:                 # (2a) colours are the booleans
                A, B = i, N + 1 - i
            nxt = 0
            if i < m:
                nv += 1
                nxt = nv                 # prefixes still equal after position i
            if A:
                clauses.append(pre + [-A, B])        # prefix equal -> A <= B
                if nxt:
                    clauses.append(pre + [-A, nxt])
                    clauses.append(pre + [B, nxt])
            else:                        # (2a) colour(i) <= colour(N+1-i)
                p, q = i, N + 1 - i
                for c1 in range(k):
                    for c2 in range(c1):
                        clauses.append(pre + [-P(p, c1), -P(q, c2)])
                    if nxt:
                        clauses.append(pre + [-P(p, c1), -P(q, c1), nxt])
            e = nxt
    return nv, clauses, meta


def decode(model_lits, instance, meta):
    meta = meta or {}
    N = _int(meta.get("N", instance.get("N", 0))) or 0
    k = _int(meta.get("k", instance.get("k", 0))) or 0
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
