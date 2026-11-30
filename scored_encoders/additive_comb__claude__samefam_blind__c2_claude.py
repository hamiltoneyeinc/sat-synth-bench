"""SAT encoder for the `additive_comb` family (stdlib only, deterministic).

Variables
  k == 2 : one variable per integer x (true = colour 1, false = colour 0).
  k != 2 : v(x, c) = (x-1)*k + c + 1, with an at-least-one clause per x.
           At-most-one is deliberately omitted: every constraint clause is
           purely negative in the colour literals, so any model stays valid
           when each x keeps just one of its true colours (decode keeps the
           first).

Constraints
  Each rule yields forbidden sets (the distinct values of a solution x,y,z or
  of an arithmetic progression); each becomes one clause.  Sets are
  de-duplicated and sets containing a smaller forbidden set are dropped.

Symmetry breaking (all provably sound)
  * Colours with identical forbidden families are interchangeable; value
    precedence (first use of c_j precedes first use of c_{j+1}) is imposed
    with a chain of auxiliary prefix variables.
  * If every family is closed under x -> N+1-x, reflection is broken by a
    lex constraint on the vector e_i = [colour(i) == colour(i+1)].  That
    vector is invariant under any colour bijection, so both breakers can be
    satisfied simultaneously by some member of each solution orbit.
"""
from itertools import combinations
from math import gcd

LEX_CAP = 20  # number of leading positions compared by the reflection breaker


def _families(N, k, rules):
    """Forbidden sets (sorted tuples of distinct integers) for each colour."""
    fam = [set() for _ in range(k)]
    for r in rules or ():
        c = r.get("color")
        if not isinstance(c, int) or not 0 <= c < k:
            continue  # nobody can receive that colour: rule is vacuous
        F = fam[c]
        eq = r.get("eq") or (0, 0, 0)
        a, b, cc = (int(v or 0) for v in eq) if len(eq) == 3 else (0, 0, 0)
        if a > 0 and b > 0 and cc > 0:
            dist = bool(r.get("distinct", False))
            g = gcd(b, cc)
            m = cc // g
            inv = pow(b // g, -1, m) if m > 1 else 0
            top = cc * N
            for x in range(1, N + 1):
                ax = a * x
                if ax + b > top:
                    break
                if ax % g:
                    continue
                # y must satisfy b*y == -a*x (mod cc)  <=>  y == y0 (mod m)
                y0 = (-(ax // g) * inv) % m or m
                for y in range(y0, min(N, (top - ax) // b) + 1, m):
                    z = (ax + b * y) // cc
                    if dist and (x == y or y == z or x == z):
                        continue
                    F.add(tuple(sorted({x, y, z})))
        L = int(r.get("ap_len") or 0)
        if L >= 3:
            for d in range(1, (N - 1) // (L - 1) + 1):
                span = (L - 1) * d
                for s in range(1, N - span + 1):
                    F.add(tuple(range(s, s + span + 1, d)))
    return fam


def _reduce(F):
    """Drop sets that contain a smaller forbidden set of size <= 3."""
    sizes = [r for r in sorted({len(t) for t in F}) if r <= 3]
    out = [t for t in F
           if not any(s in F for r in sizes if r < len(t)
                      for s in combinations(t, r))]
    out.sort()
    return out


def encode(instance):
    N = int(instance.get("N") or 0)
    k = int(instance.get("k") or 0)
    meta = {"N": N, "k": k}
    if N <= 0:
        return 1, [[1]], meta           # empty ground set: vacuously SAT
    if k <= 0:
        return 1, [[1], [-1]], meta     # no colours available: UNSAT

    fam = [_reduce(F) for F in _families(N, k, instance.get("rules"))]

    if k == 2:
        def lit(x, c):
            return x if c else -x
    else:
        def lit(x, c):
            return (x - 1) * k + c + 1

    cnt = [N if k == 2 else N * k]

    def new():
        cnt[0] += 1
        return cnt[0]

    clauses = []
    if k != 2:
        for x in range(1, N + 1):
            clauses.append([lit(x, c) for c in range(k)])
    for c in range(k):
        for t in fam[c]:
            clauses.append([-lit(x, c) for x in t])

    # An unconstrained colour makes the instance trivially satisfiable.
    free = [c for c in range(k) if not fam[c]]
    if free:
        clauses.extend([lit(x, free[0])] for x in range(1, N + 1))
        return cnt[0], clauses, meta

    # ---- colour symmetry: value precedence inside interchangeable classes
    groups = {}
    for c in range(k):
        groups.setdefault(tuple(fam[c]), []).append(c)
    for cls in groups.values():
        m = len(cls)
        for j in range(m - 1):
            lo, hi = cls[j], cls[j + 1]
            clauses.append([-lit(1, hi)])
            if N < 2 or (j == 0 and m == k):
                continue  # integer 1 is forced to cls[0]: chain is implied
            # p[x] may be true only if some y <= x has colour lo
            p = [0] + [new() for _ in range(N - 1)]
            clauses.append([-p[1], lit(1, lo)])
            for x in range(2, N + 1):
                clauses.append([-lit(x, hi), p[x - 1]])
                if x < N:
                    clauses.append([-p[x], p[x - 1], lit(x, lo)])

    # ---- reflection symmetry x -> N+1-x (when every family is closed)
    T = min((N - 1) // 2, LEX_CAP)
    S = [set(F) for F in fam]
    if k >= 2 and T >= 1 and all(
            tuple(N + 1 - x for x in reversed(t)) in S[c]
            for c in range(k) for t in fam[c]):

        def same(i):
            """Aux variable e <-> (colour(i) == colour(i+1))."""
            e = new()
            for c in range(1 if k == 2 else k):
                a, b = lit(i, c), lit(i + 1, c)
                clauses.append([-e, -a, b])
                clauses.append([-e, a, -b])
            for c in range(k):
                clauses.append([e, -lit(i, c), -lit(i + 1, c)])
            return e

        s = 0  # literal "prefixes are equal so far" (0 means constant true)
        for i in range(1, T + 1):
            x, y = same(i), same(N - i)
            pre = [-s] if s else []
            clauses.append(pre + [-x, y])          # x_i <= y_i
            if i < T:
                ns = new()
                clauses.append(pre + [-x, ns])     # equal here -> stay equal
                clauses.append(pre + [y, ns])
                s = ns

    return cnt[0], clauses, meta


def decode(model_lits, instance, meta):
    meta = meta or {}
    N = int(meta.get("N", instance.get("N") or 0))
    k = int(meta.get("k", instance.get("k") or 0))
    if N <= 0:
        return {"coloring": []}
    pos = set(l for l in model_lits if l > 0)
    if k == 2:
        return {"coloring": [1 if x in pos else 0 for x in range(1, N + 1)]}
    coloring = []
    for x in range(1, N + 1):
        base = (x - 1) * k + 1
        coloring.append(next((c for c in range(k) if base + c in pos), 0))
    return {"coloring": coloring}
