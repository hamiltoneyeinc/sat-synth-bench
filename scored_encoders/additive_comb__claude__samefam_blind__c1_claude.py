"""Sound CNF encoder for the `additive_comb` family (Schur / van der Waerden style).

Encoding
  * k == 2 : one Boolean per integer (False = color 0, True = color 1).
  * else   : direct encoding x[i][c] with at-least-one + at-most-one per integer.
  * Every forbidden set S of color c (equation solutions, arithmetic progressions)
    becomes the clause "not all of S have color c".  Sets are deduplicated and
    subsumed sets are dropped (logically equivalent family).

Symmetry breaking (all constraints are lex-leader constraints for one fixed
element order `order` and color-index value order, hence jointly sound):
  * Colors whose forbidden families are *identical* are interchangeable; value
    precedence along `order` (color cls[j] may only appear after cls[j-1]) is the
    lex-leader of that color-permutation group.
  * If every family is invariant under the reflection i -> N+1-i, a truncated
    lex-leader chain "coloring <= reflected coloring" is added (plus, for two
    interchangeable colors, the chain for reflection composed with the swap).
The lex-minimal member of every solution orbit satisfies all of them.
"""
from itertools import combinations
from math import comb, gcd, isqrt

_SUB_BUDGET = 3000000   # max subset probes per subsumption pass
_LEX_DEPTH = 10         # number of mirrored pairs compared by a lex chain
_PREC_LITS = 1000000    # literal budget for the value-precedence clauses


def _eq_sets(N, a, b, cc, distinct, out):
    """Add every solution set {x, y, z} of a*x + b*y == cc*z within 1..N."""
    step = cc // gcd(b, cc)
    lim = cc * N
    for x in range(1, N + 1):
        ax = a * x
        if ax + b > lim:
            break
        y0 = 0
        for y in range(1, min(step, N) + 1):
            if (ax + b * y) % cc == 0:
                y0 = y
                break
        if not y0:
            continue
        for y in range(y0, N + 1, step):
            s = ax + b * y
            if s > lim:
                break
            z = s // cc
            if x == y or x == z or y == z:
                if not distinct:
                    out.add(tuple(sorted({x, y, z})))
            elif x < y < z:
                out.add((x, y, z))
            else:
                out.add(tuple(sorted((x, y, z))))


def _ap_sets(N, L, out):
    """Add every arithmetic progression of length L (difference >= 1) in 1..N."""
    d = 1
    while (L - 1) * d < N:
        span = (L - 1) * d
        for s in range(1, N - span + 1):
            out.add(tuple(range(s, s + span + 1, d)))
        d += 1


def _reduce(fam):
    """Drop sets that contain a smaller kept set (equivalent constraint family)."""
    by = {}
    for t in fam:
        by.setdefault(len(t), []).append(t)
    kept, ksizes = set(), []
    for s in sorted(by):
        cur = by[s]
        for q in ksizes:
            if comb(s, q) * len(cur) <= _SUB_BUDGET:
                cur = [t for t in cur
                       if not any(u in kept for u in combinations(t, q))]
        if cur:
            kept.update(cur)
            ksizes.append(s)
    return kept


def _family(N, sig):
    fam = set()
    for r in sorted(sig):
        if r[0] == "a":
            _ap_sets(N, r[1], fam)
        else:
            _eq_sets(N, r[1], r[2], r[3], r[4], fam)
    return sorted(_reduce(fam), key=lambda t: (len(t), t))


def _signatures(instance, k):
    """Per color: normalized set of active rule parts."""
    sigs = [set() for _ in range(k)]
    for r in instance.get("rules") or []:
        c = r.get("color")
        c = -1 if c is None else int(c)
        if c < 0 or c >= k:
            continue
        eq = r.get("eq") or []
        if len(eq) == 3:
            a, b, cc = int(eq[0]), int(eq[1]), int(eq[2])
            if a > 0 and b > 0 and cc > 0:
                g = gcd(gcd(a, b), cc)
                a, b = sorted((a // g, b // g))
                sigs[c].add(("e", a, b, cc // g, bool(r.get("distinct", False))))
        L = int(r.get("ap_len") or 0)
        if L >= 3:
            sigs[c].add(("a", L))
    return sigs


def encode(instance):
    N = int(instance.get("N", 0) or 0)
    k = int(instance.get("k", 0) or 0)
    meta = {"N": N, "k": k, "mode": "triv", "pos": [], "off": 0}
    if N <= 0:
        return 1, [[1]], meta
    if k <= 0:
        return 1, [[1], [-1]], meta
    sigs = _signatures(instance, k)
    cache, fams, classes = {}, [], {}
    for c in range(k):
        key = frozenset(sigs[c])
        if key not in cache:
            fl = _family(N, key)
            cache[key] = (fl, frozenset(fl))
        fl, fs = cache[key]
        fams.append(fl)
        classes.setdefault(fs, []).append(c)   # identical families => same class
    deg = [0] * (N + 1)
    for fl in fams:
        for t in fl:
            for i in t:
                deg[i] += 1
    # Most constrained integers first; they also get the highest variable indices.
    order = sorted(range(1, N + 1), key=lambda i: (-deg[i], i))
    pos = [0] * (N + 1)
    for rank, e in enumerate(order):
        pos[e] = N - 1 - rank
    binm = k == 2
    width = 1 if binm else k
    sym2 = binm and len(classes) == 1 and bool(fams[0])
    refl = k >= 2 and any(fams) and all(
        tuple(N + 1 - i for i in reversed(t)) in fs
        for fl, fs in cache.values() for t in fl)
    off = aux = 0
    lexcl = []

    def lex(anti):
        """Lex-leader chain: coloring <= reflected (anti: and color-swapped) one."""
        nonlocal aux
        pre, seen, cnt = [], set(), 0
        for e in order:
            f = N + 1 - e
            if e in seen:
                continue
            a, b = off + pos[e] * width + 1, off + pos[f] * width + 1
            if e == f:
                if anti:
                    lexcl.append(pre + [-a])
                    return
                continue
            seen.add(f)
            if binm:
                lexcl.append(pre + [-a, -b if anti else b])
            else:
                for c in range(1, k):
                    for c2 in range(c):
                        lexcl.append(pre + [-(a + c), -(b + c2)])
            cnt += 1
            if cnt >= _LEX_DEPTH:
                return
            aux += 1
            if binm:
                lexcl.append(pre + [a, -b if anti else b, aux])
                lexcl.append(pre + [-a, b if anti else -b, aux])
            else:
                for c in range(k):
                    lexcl.append(pre + [-(a + c), -(b + c), aux])
            pre = [-aux]

    if refl:
        for _ in (0, 1):          # pass 1 counts aux vars, pass 2 uses the offset
            aux = 0
            del lexcl[:]
            lex(False)
            if sym2:
                lex(True)
            off = aux

    clauses = list(lexcl)
    nv = off + N * width
    meta.update(mode="bin" if binm else "dir", pos=pos, off=off)
    if binm:
        if sym2:
            clauses.append([-(off + pos[order[0]] + 1)])
        for c in (0, 1):
            sg = 1 - 2 * c
            for t in fams[c]:
                clauses.append([sg * (off + pos[i] + 1) for i in t])
        return nv, clauses, meta

    for i in range(1, N + 1):
        lits = [off + pos[i] * k + c + 1 for c in range(k)]
        clauses.append(lits)
        if k <= 8:
            for u in range(k):
                for v in range(u + 1, k):
                    clauses.append([-lits[u], -lits[v]])
        else:                     # sequential at-most-one
            for u in range(k - 1):
                s = nv + u + 1
                clauses.append([-lits[u], s])
                clauses.append([-lits[u + 1], -s])
                if u:
                    clauses.append([-(s - 1), s])
            nv += k - 1
    for cls in classes.values():  # value precedence inside interchangeable classes
        m = len(cls)
        if m < 2 or not fams[cls[0]]:
            continue
        T = min(N, max(m, isqrt(_PREC_LITS // (m - 1))))
        for j in range(1, m):
            prev = []
            for e in order[:T]:
                base = off + pos[e] * k + 1
                clauses.append([-(base + cls[j])] + prev)
                prev.append(base + cls[j - 1])
    for c in range(k):
        for t in fams[c]:
            clauses.append([-(off + pos[i] * k + c + 1) for i in t])
    return nv, clauses, meta


def decode(model_lits, instance, meta):
    N, k = int(meta["N"]), int(meta["k"])
    mode, pos, off = meta["mode"], meta["pos"], int(meta["off"])
    if N <= 0 or mode == "triv":
        return {"coloring": []}
    true = set(l for l in model_lits if l > 0)
    col = []
    for i in range(1, N + 1):
        if mode == "bin":
            col.append(1 if off + pos[i] + 1 in true else 0)
        else:
            base = off + pos[i] * k + 1
            col.append(next((c for c in range(k) if base + c in true), 0))
    return {"coloring": col}
