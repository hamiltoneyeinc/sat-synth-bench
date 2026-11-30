"""SAT encoder for the additive_comb family (Schur / van der Waerden style colorings).

Encoding:
  * k == 2: one Boolean per integer (false = color 0, true = color 1).
  * otherwise: direct encoding x[i][c] with at-least-one and pairwise at-most-one.
  * each forbidden monochromatic set S for color c becomes OR(-x[v][c] for v in S),
    after duplicate removal and cheap subsumption (pairs subsume triples, etc.).
Symmetry breaking (all provably sound):
  * colors whose forbidden-set families are identical are interchangeable; value
    precedence is enforced inside each such class (first occurrences are ordered).
  * if every family is invariant under the reflection i -> N+1-i, a truncated
    lex-leader is posted on the color-permutation-invariant signature
    s_i = [color(i) == color(i+1)], i.e. s <=lex reverse(s).  Because the signature
    is invariant under color renaming, it composes soundly with value precedence.
"""
from itertools import combinations
from math import gcd, comb

_SUB_CAP = 300     # max number of sub-tuples tested per set during subsumption
_LEX_CAP = 8       # number of signature pairs used for reflection breaking
_AMO_MAX_K = 12    # pairwise at-most-one only for small k (it is optional)


def _eq_sets(N, a, b, cc, distinct):
    """All sets {x,y,z} in 1..N with a*x + b*y == cc*z (pairwise distinct if asked)."""
    out = set()
    step = cc // gcd(b, cc)
    for x in range(1, N + 1):
        ax = a * x
        ymax = min(N, (cc * N - ax) // b)
        if ymax < 1:
            break
        y0 = 0
        for y in range(1, min(step, ymax) + 1):
            if (ax + b * y) % cc == 0:
                y0 = y
                break
        if not y0:
            continue
        for y in range(y0, ymax + 1, step):
            z = (ax + b * y) // cc
            if z < 1 or z > N:
                continue
            if distinct and (x == y or x == z or y == z):
                continue
            out.add(tuple(sorted({x, y, z})))
    return out


def _ap_sets(N, L):
    """All arithmetic progressions of length L (difference >= 1) inside 1..N."""
    out = set()
    span = L - 1
    for d in range(1, (N - 1) // span + 1):
        for s in range(1, N - span * d + 1):
            out.add(tuple(range(s, s + span * d + 1, d)))
    return out


def _reduce(fam):
    """Drop sets that contain a smaller kept set (semantically equivalent family)."""
    by = {}
    for S in fam:
        by.setdefault(len(S), set()).add(S)
    kept = {}
    for m in sorted(by):
        rs = [r for r in kept if kept[r] and comb(m, r) <= _SUB_CAP]
        cur = set()
        for S in by[m]:
            if not any(sub in kept[r] for r in rs for sub in combinations(S, r)):
                cur.add(S)
        kept[m] = cur
    return frozenset(S for cur in kept.values() for S in cur)


def encode(instance):
    N = int(instance.get("N") or 0)
    k = int(instance.get("k") or 0)
    meta = {"N": max(N, 0), "k": k}
    if N <= 0:
        return 1, [[1]], meta
    if k <= 0:
        return 1, [[1], [-1]], meta

    # ---- forbidden monochromatic sets per color -------------------------------
    raw = [set() for _ in range(k)]
    cache = {}
    for r in instance.get("rules") or []:
        try:
            c = int(r.get("color"))
        except (TypeError, ValueError):
            continue
        if c < 0 or c >= k:
            continue
        eq = r.get("eq") or ()
        if len(eq) == 3 and min(eq) > 0:
            key = (int(eq[0]), int(eq[1]), int(eq[2]), bool(r.get("distinct", False)))
            if key not in cache:
                cache[key] = _eq_sets(N, *key)
            raw[c] |= cache[key]
        L = r.get("ap_len") or 0
        if L >= 3:
            L = int(L)
            if L not in cache:
                cache[L] = _ap_sets(N, L)
            raw[c] |= cache[L]

    red = {}
    fam = []
    for c in range(k):
        key = frozenset(raw[c])
        if key not in red:
            red[key] = _reduce(key)
        fam.append(red[key])
    groups = {}
    for c in range(k):
        groups.setdefault(fam[c], []).append(c)

    # ---- variables ------------------------------------------------------------
    if k == 2:
        nv = N

        def lit(i, c):
            return i if c else -i
    else:
        nv = N * k

        def lit(i, c):
            return (i - 1) * k + c + 1

    clauses = []
    if k != 2:
        for i in range(1, N + 1):
            base = (i - 1) * k
            clauses.append([base + c + 1 for c in range(k)])
            if k <= _AMO_MAX_K:
                for c1 in range(k):
                    for c2 in range(c1 + 1, k):
                        clauses.append([-(base + c1 + 1), -(base + c2 + 1)])

    # ---- core constraints -----------------------------------------------------
    for c in range(k):
        for S in sorted(fam[c], key=lambda t: (len(t), t)):
            clauses.append([-lit(v, c) for v in S])

    # ---- value precedence inside classes of interchangeable colors -------------
    for G in groups.values():
        for j in range(len(G) - 1):
            g, h = G[j], G[j + 1]
            clauses.append([-lit(1, h)])
            if len(G) == k and j == 0:
                continue  # integer 1 is forced to color g, the chain is trivial
            prev = 0
            for i in range(1, N):
                nv += 1
                p = nv  # p may be true only if color g occurs among 1..i
                cl = [-p, lit(i, g)]
                if prev:
                    cl.append(prev)
                clauses.append(cl)
                clauses.append([-lit(i + 1, h), p])
                prev = p

    # ---- reflection breaking on the adjacent-equality signature ----------------
    T = min((N - 1) // 2, _LEX_CAP)
    if k >= 2 and T >= 1 and all(
            tuple(N + 1 - v for v in S[::-1]) in F for F in groups for S in F):
        q = 0  # 0 stands for "true" (prefix equal so far)
        for i in range(1, T + 1):
            ab = []
            for pos in (i, N - i):
                nv += 1
                e = nv  # e <-> color(pos) == color(pos + 1)
                for c in range(k):
                    clauses.append([-e, -lit(pos, c), lit(pos + 1, c)])
                    clauses.append([e, -lit(pos, c), -lit(pos + 1, c)])
                ab.append(e)
            a, b = ab
            pre = [-q] if q else []
            clauses.append(pre + [-a, b])
            if i < T:
                nv += 1
                nq = nv
                clauses.append(pre + [-a, nq])
                clauses.append(pre + [b, nq])
                q = nq

    return nv, clauses, meta


def decode(model_lits, instance, meta):
    N = int(meta.get("N", instance.get("N") or 0) or 0)
    k = int(meta.get("k", instance.get("k") or 0) or 0)
    if N <= 0:
        return {"coloring": []}
    if k <= 0:
        return {"coloring": [0] * N}
    pos = set(l for l in model_lits if l > 0)
    if k == 2:
        return {"coloring": [1 if i in pos else 0 for i in range(1, N + 1)]}
    col = []
    for i in range(1, N + 1):
        base = (i - 1) * k
        chosen = 0
        for c in range(k):
            if base + c + 1 in pos:
                chosen = c
                break
        col.append(chosen)
    return {"coloring": col}
