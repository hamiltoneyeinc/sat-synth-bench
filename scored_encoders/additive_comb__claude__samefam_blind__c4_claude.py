"""Sound CNF encoder for the `additive_comb` family (Schur / van der Waerden style).

Encoding
  * k == 2 : one Boolean per integer (false = colour 0, true = colour 1).
  * else   : direct encoding x[i][c], at-least-one per integer plus pairwise
             at-most-one for small k.  At-most-one is optional for soundness:
             every constraint clause is purely negative in the colour literals,
             so decode may keep the first true colour of each integer.
  * Every forbidden set S of colour c (distinct values of an equation solution,
    or an arithmetic progression) becomes the clause "not all of S have colour
    c".  Sets are de-duplicated and supersets of smaller forbidden sets are
    dropped, which leaves a logically equivalent family.
  * Integers are ranked by constraint degree (`order`); the most constrained
    ones get the highest variable indices and auxiliaries the lowest.

Symmetry breaking (jointly sound)
  * Colours with identical forbidden families are interchangeable.  Inside
    each such class value precedence along `order` is imposed (class colour
    j+1 may only be used after class colour j was used earlier in `order`);
    any solution can be relabelled inside its classes to satisfy it.
  * If every family is closed under the reflection i -> N+1-i, the reflected
    colouring of a solution is a solution.  With a_t = [col(u_t) == col(u_t+1)]
    and b_t = the same test on the mirrored pair, reflection swaps the vectors
    a and b, so one of the two colourings satisfies a <=lex b (truncated).
    Both vectors are invariant under every colour bijection, hence the
    relabelling used for value precedence never disturbs this constraint.
  * A colour with no forbidden set at all makes the instance trivially
    satisfiable; unit clauses then select that monochromatic colouring.
"""
from itertools import combinations
from math import comb, gcd

_SUB_CAP = 400     # max sub-tuples probed per (set size, subset size) pair
_LEX_CAP = 12      # number of mirrored signature pairs in the reflection chain
_AMO_MAX_K = 12    # pairwise at-most-one only for small k (it is optional)


def _eq_sets(N, a, b, cc, distinct):
    """All value sets {x, y, z} within 1..N with a*x + b*y == cc*z."""
    out = set()
    step = cc // gcd(b, cc)          # valid y for a fixed x form a class mod step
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
    """Drop sets that contain a smaller kept set (equivalent constraint family)."""
    by = {}
    for S in fam:
        by.setdefault(len(S), []).append(S)
    kept = {}
    for m in sorted(by):
        rs = [r for r in kept if kept[r] and comb(m, r) <= _SUB_CAP]
        kept[m] = set(S for S in by[m] if not any(
            sub in kept[r] for r in rs for sub in combinations(S, r)))
    return frozenset(S for cur in kept.values() for S in cur)


def encode(instance):
    N = int(instance.get("N") or 0)
    k = int(instance.get("k") or 0)
    meta = {"N": max(N, 0), "k": k, "off": 0, "slot": []}
    if N <= 0:
        return 1, [[1]], meta            # empty ground set: vacuously SAT
    if k <= 0:
        return 1, [[1], [-1]], meta      # no colours available: UNSAT

    # ---- forbidden monochromatic sets per colour ------------------------------
    raw = [set() for _ in range(k)]
    cache = {}
    for r in instance.get("rules") or []:
        try:
            c = int(r.get("color"))
        except (TypeError, ValueError):
            continue
        if not 0 <= c < k:
            continue                     # nobody can get that colour: vacuous
        eq = r.get("eq") or ()
        if len(eq) == 3:
            a, b, cc = (int(v or 0) for v in eq)
            if a > 0 and b > 0 and cc > 0:
                key = (a, b, cc, bool(r.get("distinct", False)))
                if key not in cache:
                    cache[key] = _eq_sets(N, *key)
                raw[c] |= cache[key]
        L = int(r.get("ap_len") or 0)
        if L >= 3:
            if L not in cache:
                cache[L] = _ap_sets(N, L)
            raw[c] |= cache[L]

    red, fam = {}, []
    for c in range(k):
        key = frozenset(raw[c])
        if key not in red:
            red[key] = _reduce(key)
        fam.append(red[key])
    groups = {}                          # identical families => interchangeable
    for c in range(k):
        groups.setdefault(fam[c], []).append(c)

    # ---- element order (most constrained first) and variable layout -----------
    deg = [0] * (N + 1)
    for F, G in groups.items():
        for S in F:
            for v in S:
                deg[v] += len(G)
    order = sorted(range(1, N + 1), key=lambda i: (-deg[i], i))
    slot = [0] * (N + 1)
    for rank, e in enumerate(order):
        slot[e] = N - 1 - rank
    meta["slot"] = slot
    width = 1 if k == 2 else k
    P = N * width                        # primary variables are 1..P for now

    if k == 2:
        def lit(i, c):
            return slot[i] + 1 if c else -(slot[i] + 1)
    else:
        def lit(i, c):
            return slot[i] * k + c + 1

    clauses = []
    if k != 2:
        for i in order:
            row = [lit(i, c) for c in range(k)]
            clauses.append(row)
            if k <= _AMO_MAX_K:
                for c1 in range(k):
                    for c2 in range(c1 + 1, k):
                        clauses.append([-row[c1], -row[c2]])

    # ---- core constraints -----------------------------------------------------
    for c in range(k):
        for S in sorted(fam[c], key=lambda t: (len(t), t)):
            clauses.append([-lit(v, c) for v in S])

    # ---- an unconstrained colour: the monochromatic colouring is a solution ---
    free = [c for c in range(k) if not fam[c]]
    if free:
        clauses.extend([lit(i, free[0])] for i in range(1, N + 1))
        return P, clauses, meta

    nv = P
    # ---- value precedence (along `order`) inside interchangeable classes ------
    for G in groups.values():
        m = len(G)
        for j in range(m - 1):
            lo, hi = G[j], G[j + 1]
            clauses.append([-lit(order[0], hi)])
            if m == k and j == 0:
                continue                 # order[0] is forced to G[0]: implied
            prev = 0
            for t in range(1, N):
                nv += 1                  # nv true only if lo occurs in order[:t]
                cl = [-nv, lit(order[t - 1], lo)]
                if prev:
                    cl.append(prev)
                clauses.append(cl)
                clauses.append([-lit(order[t], hi), nv])
                prev = nv

    # ---- reflection breaking on a colour-renaming-invariant signature ---------
    half = [e for e in order if 2 * e <= N + 1]
    T = min(len(half) - 1, _LEX_CAP)
    if k >= 2 and T >= 1 and all(
            tuple(N + 1 - v for v in S[::-1]) in F for F in groups for S in F):
        q = 0                            # 0 stands for "prefix equal" == true
        for i in range(T):
            u, v = half[i], half[i + 1]
            ab = []
            for s, w in ((u, v), (N + 1 - u, N + 1 - v)):
                nv += 1                  # nv <-> colour(s) == colour(w)
                for c in range(k):
                    clauses.append([-nv, -lit(s, c), lit(w, c)])
                    clauses.append([nv, -lit(s, c), -lit(w, c)])
                ab.append(nv)
            a, b = ab
            pre = [-q] if q else []
            clauses.append(pre + [-a, b])            # a_i <= b_i
            if i < T - 1:
                nv += 1
                clauses.append(pre + [-a, nv])       # equal here -> stay equal
                clauses.append(pre + [b, nv])
                q = nv

    # ---- renumber: auxiliaries first, primary variables on top ----------------
    off = nv - P
    if off:
        def rn(l):
            v = abs(l)
            v = v + off if v <= P else v - P
            return v if l > 0 else -v
        clauses = [[rn(l) for l in cl] for cl in clauses]
    meta["off"] = off
    return nv, clauses, meta


def decode(model_lits, instance, meta):
    meta = meta or {}
    N = int(meta.get("N", instance.get("N") or 0) or 0)
    k = int(meta.get("k", instance.get("k") or 0) or 0)
    if N <= 0:
        return {"coloring": []}
    slot = meta.get("slot") or []
    if k <= 0 or len(slot) != N + 1:
        return {"coloring": [0] * N}
    off = int(meta.get("off", 0) or 0)
    true = set(l for l in model_lits if l > 0)
    if k == 2:
        return {"coloring": [1 if off + slot[i] + 1 in true else 0
                             for i in range(1, N + 1)]}
    col = []
    for i in range(1, N + 1):
        base = off + slot[i] * k + 1
        col.append(next((c for c in range(k) if base + c in true), 0))
    return {"coloring": col}
