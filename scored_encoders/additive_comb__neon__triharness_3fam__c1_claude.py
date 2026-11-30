"""Sound CNF encoder for the `additive_comb` family (stdlib only).

Model
-----
* k == 2 : one Boolean per integer x (true <=> colour 1).
* k != 2 : direct encoding v(x,c) with at-least-one + at-most-one per integer.
* Every forbidden configuration (solution of a*x+b*y=cc*z, or an arithmetic
  progression) yields one clause "not all members have colour c".  Forbidden
  sets are deduplicated and cheaply subsumption-reduced.

Symmetry breaking (both are lex-leader constraints for the SAME order: the
vector (col(1),...,col(N)) compared lexicographically with numeric colours, so
the lex-minimal element of every solution orbit satisfies all of them):
* Colours whose emitted forbidden-set families are identical are
  interchangeable; inside each such class first occurrences must appear in
  increasing colour index (value precedence).
* If every emitted family is invariant under x -> N+1-x, the colouring must be
  lex <= its mirror image (truncated chain, which is a weaker, sound form).
"""
from itertools import combinations
from math import gcd

LEX_DEPTH = 20  # number of mirror pairs used by the reflection lex-leader


def _eq_sets(N, a, b, cc, distinct, out):
    """All sets {x,y,z} within 1..N with a*x + b*y == cc*z."""
    step = cc // gcd(b, cc)
    for x in range(1, N + 1):
        ax = a * x
        ymax = min(N, (cc * N - ax) // b)
        if ymax < 1:
            break
        for y0 in range(1, min(step, ymax) + 1):
            if (ax + b * y0) % cc == 0:
                for y in range(y0, ymax + 1, step):
                    z = (ax + b * y) // cc
                    if distinct and (x == y or x == z or y == z):
                        continue
                    out.add(tuple(sorted({x, y, z})))
                break


def _ap_sets(N, L, out):
    """All arithmetic progressions of length L (difference >= 1) within 1..N."""
    for d in range(1, (N - 1) // (L - 1) + 1):
        span = (L - 1) * d
        for s in range(1, N - span + 1):
            out.add(tuple(range(s, s + span + 1, d)))


def _families(N, k, rules):
    fam = [set() for _ in range(k)]
    for rule in rules:
        c = rule.get("color", -1)
        c = -1 if c is None else int(c)
        if not 0 <= c < k:
            continue  # nobody can receive this colour: rule is vacuous
        eq = rule.get("eq") or ()
        if len(eq) >= 3:
            a, b, cc = int(eq[0]), int(eq[1]), int(eq[2])
            if a > 0 and b > 0 and cc > 0:
                _eq_sets(N, a, b, cc, bool(rule.get("distinct", False)), fam[c])
        L = int(rule.get("ap_len") or 0)
        if L >= 3:
            _ap_sets(N, L, fam[c])
    return fam


def _reduce(fam):
    """Drop sets that contain a smaller forbidden set of size <= 3."""
    by = {}
    for s in fam:
        by.setdefault(len(s), set()).add(s)
    small = [r for r in sorted(by) if r <= 3]
    out = set()
    for s in fam:
        n = len(s)
        if any(r < n and any(t in by[r] for t in combinations(s, r))
               for r in small):
            continue
        out.add(s)
    return out


def _amo(lits, clauses, nv):
    """At-most-one: pairwise for short lists, sequential counter otherwise."""
    n = len(lits)
    if n <= 6:
        for i in range(n):
            for j in range(i + 1, n):
                clauses.append([-lits[i], -lits[j]])
        return nv
    prev = 0
    for l in lits[:-1]:
        nv += 1
        clauses.append([-l, nv])
        if prev:
            clauses.append([-prev, nv])
            clauses.append([-prev, -l])
        prev = nv
    clauses.append([-prev, -lits[-1]])
    return nv


def encode(instance):
    N = int(instance.get("N", 0) or 0)
    k = int(instance.get("k", 0) or 0)
    meta = {"N": N, "k": k}
    if N <= 0:
        return 1, [[1]], meta            # empty ground set: vacuously SAT
    if k <= 0:
        return 1, [[1], [-1]], meta      # no colours for a non-empty set

    fam = [_reduce(f) for f in _families(N, k, instance.get("rules") or [])]

    if k == 2:
        nv = N

        def lit(x, c):
            return x if c else -x
    else:
        nv = N * k

        def lit(x, c):
            return (x - 1) * k + c + 1

    clauses = []

    # --- every integer gets exactly one colour ---------------------------
    if k != 2:
        for x in range(1, N + 1):
            row = [lit(x, c) for c in range(k)]
            clauses.append(row)
            nv = _amo(row, clauses, nv)

    # --- forbidden monochromatic configurations --------------------------
    for c in range(k):
        for s in sorted(fam[c]):
            clauses.append([-lit(x, c) for x in s])

    # --- colour symmetry: value precedence inside interchangeable classes -
    sig = {}
    for c in range(k):
        sig.setdefault(frozenset(fam[c]), []).append(c)
    for cls in sig.values():
        m = len(cls)
        for j in range(m - 1):
            lo, hi = cls[j], cls[j + 1]
            # hi is the (j+2)-th class colour: needs j+1 earlier positions
            for x in range(1, min(j + 1, N) + 1):
                clauses.append([-lit(x, hi)])
            if (j == 0 and m == k) or N < j + 2:
                continue  # col(1) is forced to cls[0]: chain is implied
            u = lit(j + 1, lo)  # "lo used somewhere in 1..x-1"
            for x in range(j + 2, N + 1):
                clauses.append([-lit(x, hi), u])
                if x < N:
                    nv += 1
                    clauses.append([-nv, u, lit(x, lo)])
                    u = nv

    # --- reflection symmetry x -> N+1-x (only if it is a real symmetry) ---
    if N >= 2 and any(fam) and all(
            all(tuple(N + 1 - v for v in reversed(s)) in f for s in f)
            for f in fam):
        depth = min(N // 2, LEX_DEPTH)
        e = 0  # e true <= positions 1..i-1 equal their mirror images
        for i in range(1, depth + 1):
            j = N + 1 - i
            pre = [-e] if e else []
            for c in range(k):
                for c2 in range(c):
                    clauses.append(pre + [-lit(i, c), -lit(j, c2)])
            if i < depth:
                nv += 1
                for c in range(k):
                    clauses.append(pre + [-lit(i, c), -lit(j, c), nv])
                e = nv

    return nv, clauses, meta


def decode(model_lits, instance, meta):
    N = int(instance.get("N", 0) or 0)
    k = int(instance.get("k", 0) or 0)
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
