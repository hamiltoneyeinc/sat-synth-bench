"""SAT encoder for synth_css_dist (CSS code minimum distance, decision form).

Variables: x_i = i+1 (X-type operator), z_i = n+i+1 (Z-type operator),
s = 2n+1 (true: the X operator is the witness, false: the Z operator).

For the X side (the Z side is the mirror image):
  * HZ x = 0 via Tseitin-chained XOR constraints;
  * p_j <-> x.L_j, where the L_j represent a basis of ker(HX)/rowspace(HZ).
    Given HZ x = 0, x is outside rowspace(HX) iff some p_j is true;
  * weight(x) <= W via a truncated totalizer;
  * symmetry breaking: let x* be the (weight, lex)-minimal solution. For every
    h in rowspace(HX), x*+h is again a nontrivial logical, hence
    |x* & h| <= |h|/2, and on equality x*[min(h)] = 0. All these constraints
    hold simultaneously for x*, so adding them for any set of stabiliser
    elements h preserves satisfiability.
The all-zero vector satisfies every per-side constraint, so the unused side is
forced to zero by s. Only polynomial-time GF(2) linear algebra is done here.
"""
from itertools import combinations
from math import comb


def _wt(v):
    return bin(v).count("1")


def _bits(m):
    out = []
    while m:
        b = m & -m
        out.append(b.bit_length() - 1)
        m ^= b
    return out


def _masks(rows):
    out = []
    for r in rows:
        m = 0
        for i in r:
            m |= 1 << int(i)
        out.append(m)
    return out


def _add(piv, r):
    """Reduce r by the fully reduced basis piv; insert it if nonzero."""
    for p, b in piv.items():
        if r >> p & 1:
            r ^= b
    if r:
        p = (r & -r).bit_length() - 1
        for q in piv:
            if piv[q] >> p & 1:
                piv[q] ^= r
        piv[p] = r
    return r


def _logicals(n, A, B):
    """Representatives of a basis of ker(A) / rowspace(B)."""
    pa, pb, out = {}, {}, []
    for r in A:
        _add(pa, r)
    for r in B:
        _add(pb, r)
    for f in range(n):
        if f not in pa:
            v = 1 << f
            for p, b in pa.items():
                if b >> f & 1:
                    v |= 1 << p
            r = _add(pb, v)
            if r:
                out.append(r)
    return out


def _shrink(vecs, stab):
    """Greedy weight reduction by adding stab elements / other vectors.
    Every step is an elementary operation, so spans are preserved."""
    vecs = list(vecs)
    for _ in range(20):
        ch = False
        for i in range(len(vecs)):
            w = _wt(vecs[i])
            for g in stab + vecs[:i] + vecs[i + 1:]:
                u = vecs[i] ^ g
                if _wt(u) < w:
                    vecs[i], w, ch = u, _wt(u), True
        if not ch:
            break
    return vecs


def _span(gens, wcap=8, limit=2000):
    """Generators plus low-weight sums of up to three overlapping generators."""
    gens = sorted(set(g for g in gens if g))
    seen = set(gens)
    front = gens
    for _ in range(2):
        nxt = []
        for e in front:
            if len(seen) >= limit:
                break
            for g in gens:
                h = e ^ g
                if e & g and h and h not in seen and _wt(h) <= wcap:
                    seen.add(h)
                    nxt.append(h)
        front = nxt
    return sorted(seen, key=lambda h: (_wt(h), h))


def encode(instance):
    n = int(instance.get("n", 0))
    W = min(int(instance.get("max_weight", 0)), n)
    meta = {"n": n}
    bad = (1, [[1], [-1]], meta)
    if n <= 0 or W < 1:
        return bad
    HX = _shrink(_masks(instance.get("HX", [])), [])
    HZ = _shrink(_masks(instance.get("HZ", [])), [])
    SX, SZ = _span(HX), _span(HZ)
    LZ = _shrink(_logicals(n, HX, HZ), SZ)  # detect nontrivial X operators
    LX = _shrink(_logicals(n, HZ, HX), SX)  # detect nontrivial Z operators
    if not LZ and not LX:
        return bad
    clauses = []
    s = 2 * n + 1
    nv = [s]

    def new():
        nv[0] += 1
        return nv[0]

    def direct(vs):  # XOR(vs) == 0, direct encoding
        m = len(vs)
        for a in range(1 << m):
            if _wt(a) & 1:
                clauses.append([-vs[i] if a >> i & 1 else vs[i] for i in range(m)])

    def xor0(vs):
        vs = list(vs)
        while len(vs) > 6:
            t = new()
            direct(vs[:4] + [t])
            vs = vs[4:] + [t]
        direct(vs)

    def tot(vs, top=False):  # out[t-1] is forced true when >= t inputs are true
        if len(vs) == 1:
            return vs
        h = len(vs) // 2
        a, b = tot(vs[:h]), tot(vs[h:])
        c = [] if top else [new() for _ in range(min(len(a) + len(b), W))]
        for i in range(len(a) + 1):
            for j in range(len(b) + 1):
                t = i + j
                if 1 <= t <= W + 1 and (t > W or not top):
                    cl = ([-a[i - 1]] if i else []) + ([-b[j - 1]] if j else [])
                    clauses.append(cl + [c[t - 1]] if t <= W else cl)
        return c

    def symm(xv, stab):
        budget = 8000
        for h in stab:
            w = _wt(h)
            hw = w // 2
            if w > 2 * W or w > 12:
                continue
            cost = comb(w, hw + 1) if w & 1 else comb(w - 1, hw - 1) + comb(w - 1, hw + 1)
            if cost > budget:
                continue
            budget -= cost
            sup = [xv[i] for i in _bits(h)]
            if w & 1:
                for T in combinations(sup, hw + 1):
                    clauses.append([-v for v in T])
            else:
                for T in combinations(sup[1:], hw - 1):
                    clauses.append([-sup[0]] + [-v for v in T])
                if hw < W:
                    for T in combinations(sup[1:], hw + 1):
                        clauses.append([-v for v in T])

    def side(xv, checks, stab, logs):
        for c in dict.fromkeys(checks):
            xor0([xv[i] for i in _bits(c)])
        ps = []
        for L in logs:
            ps.append(new())
            xor0([xv[i] for i in _bits(L)] + [ps[-1]])
        if W < n:
            tot(xv, True)
        symm(xv, stab)
        return ps

    xs = list(range(1, n + 1))
    zs = list(range(n + 1, 2 * n + 1))
    pX = side(xs, HZ, SX, LZ)
    pZ = side(zs, HX, SZ, LX)
    clauses.append([-s] + pX)
    clauses.append([s] + pZ)
    for i in range(n):
        clauses.append([-s, -zs[i]])
        clauses.append([s, -xs[i]])
    return nv[0], clauses, meta


def _valid(sup, comm, stab, W):
    if not 1 <= len(sup) <= W:
        return False
    v = 0
    for i in sup:
        v |= 1 << i
    if any(_wt(v & c) & 1 for c in comm):
        return False
    piv = {}
    for r in stab:
        _add(piv, r)
    return _add(piv, v) != 0


def decode(model_lits, instance, meta):
    n = int(instance.get("n", meta.get("n", 0)))
    W = int(instance.get("max_weight", 0))
    pos = set(l for l in model_lits if l > 0)
    HX = _masks(instance.get("HX", []))
    HZ = _masks(instance.get("HZ", []))
    xs = [i for i in range(n) if i + 1 in pos]
    zs = [i for i in range(n) if n + i + 1 in pos]
    if _valid(xs, HZ, HX, W):
        return {"type": "X", "support": xs}
    if _valid(zs, HX, HZ, W):
        return {"type": "Z", "support": zs}
    if 2 * n + 1 in pos:
        return {"type": "X", "support": xs}
    return {"type": "Z", "support": zs}
