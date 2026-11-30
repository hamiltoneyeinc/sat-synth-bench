"""SAT encoder for synth_css_dist (CSS code minimum distance), stdlib only.

Two independent copies joined by a selector s (variable 2n+1):
  X copy (vars 1..n):     HZ.x = 0, |x| <= W, p_i <-> <LZ_i, x>,  s -> OR p_i, -s -> x = 0
  Z copy (vars n+1..2n):  HX.z = 0, |z| <= W, q_i <-> <LX_i, z>, -s -> OR q_i,  s -> z = 0
LZ_i are representatives of ker(HX) modulo rowspace(HZ) (polynomial-time
Gaussian elimination), so for x in ker(HZ): x notin rowspace(HX) iff some
<LZ_i, x> = 1.  Symmetrically for the Z copy.

Sound symmetry breaking (stabilizer degeneracy): if a nontrivial logical of
weight <= W exists, take the (weight, lexicographic)-minimum element x* of the
set of ALL nontrivial logicals of that type.  For every stabilizer r of the same
type, x*+r is again a nontrivial logical, hence x* < x*+r, i.e.
  |x* & r| <= |r|/2, and if |x* & r| == |r|/2 then x*[min(r)] = 0.
These constraints are emitted for generators and low-weight sums of two
generators.  The all-zero vector satisfies them, so the inactive copy stays
satisfiable.
"""
from itertools import combinations


def _wt(v):
    return bin(v).count("1")


def _bits(v):
    out, i = [], 0
    while v:
        if v & 1:
            out.append(i)
        v >>= 1
        i += 1
    return out


def _masks(rows, n):
    out, seen = [], set()
    for row in rows or []:
        m = 0
        for i in row:
            if 0 <= i < n:
                m ^= 1 << i
        if m and m not in seen:
            seen.add(m)
            out.append(m)
    return out


def _insert(piv, r):
    """Insert r into a reduced echelon basis {pivot_bit: row}; False if dependent."""
    for p, b in piv.items():
        if (r >> p) & 1:
            r ^= b
    if not r:
        return False
    p = (r & -r).bit_length() - 1
    for q in list(piv):
        if (piv[q] >> p) & 1:
            piv[q] ^= r
    piv[p] = r
    return True


def _logicals(A, B, n):
    """Vectors of ker(A) that, together with rowspace(B), span ker(A)."""
    piv = {}
    for r in A:
        _insert(piv, r)
    ker = []
    for f in range(n):
        if f not in piv:
            v = 1 << f
            for p, b in piv.items():
                if (b >> f) & 1:
                    v |= 1 << p
            ker.append(v)
    ker.sort(key=_wt)
    span = {}
    for r in B:
        _insert(span, r)
    reps = [v for v in ker if _insert(span, v)]
    # Greedy weight reduction by elementary operations (keeps span mod B, stays in ker A).
    pool = [g for g in B if all(_wt(g & a) % 2 == 0 for a in A)]
    changed = True
    while changed:
        changed = False
        for i in range(len(reps)):
            for g in pool + reps[:i] + reps[i + 1:]:
                t = reps[i] ^ g
                if t and _wt(t) < _wt(reps[i]):
                    reps[i] = t
                    changed = True
    return reps


def encode(instance):
    n = int(instance.get("n", 0) or 0)
    W = int(instance.get("max_weight", 0) or 0)
    k = int(instance.get("k", 0) or 0)
    if n <= 0 or k <= 0 or W < 1:
        return 1, [[1], [-1]], {"n": n, "trivial": True}
    W = min(W, n)
    HX = _masks(instance.get("HX"), n)
    HZ = _masks(instance.get("HZ"), n)
    LZ = _logicals(HX, HZ, n)  # detect nontrivial X logicals
    LX = _logicals(HZ, HX, n)  # detect nontrivial Z logicals
    sel = 2 * n + 1
    cnt = [sel]
    clauses = []
    add = clauses.append

    def new():
        cnt[0] += 1
        return cnt[0]

    def emit(vs):
        """Direct CNF of XOR(vs) = 0."""
        m = len(vs)
        for a in range(1 << m):
            if _wt(a) & 1:
                add([-v if (a >> i) & 1 else v for i, v in enumerate(vs)])

    def xor0(vs, tail=None):
        """XOR(vs) = 0, or tail <-> XOR(vs) when tail is given."""
        vs = list(vs)
        lim = 4 if tail is None else 3
        while len(vs) > lim:
            t = new()
            emit(vs[:3] + [t])
            vs = vs[3:] + [t]
        emit(vs if tail is None else vs + [tail])

    def atmost(vs, K):
        """Truncated one-directional totalizer: sum(vs) <= K."""
        if K >= len(vs):
            return
        if K <= 0:
            for v in vs:
                add([-v])
            return

        def build(lo, hi, top):
            if hi - lo == 1:
                return [vs[lo]]
            mid = (lo + hi) // 2
            A = build(lo, mid, False)
            B = build(mid, hi, False)
            out = [] if top else [new() for _ in range(min(hi - lo, K))]
            for a in range(len(A) + 1):
                for b in range(len(B) + 1):
                    j = a + b
                    if j == 0 or j > K + 1 or (top and j <= K):
                        continue
                    c = []
                    if a:
                        c.append(-A[a - 1])
                    if b:
                        c.append(-B[b - 1])
                    if j <= K:
                        c.append(out[j - 1])
                    add(c)
            return out

        build(0, len(vs), True)

    def localmin(xv, gens):
        """(weight, lex)-minimality of x against x + r for low-weight stabilizers r."""
        elems = list(gens)
        seen = set(gens)
        lim = len(gens) + 8 * n
        for i in range(len(gens)):
            for j in range(i + 1, len(gens)):
                if len(elems) >= lim:
                    break
                if gens[i] & gens[j]:
                    t = gens[i] ^ gens[j]
                    if t and t not in seen and _wt(t) <= 8:
                        seen.add(t)
                        elems.append(t)
        for m in elems:
            r = [xv[i] for i in _bits(m)]
            w = len(r)
            h = w // 2
            if w > 10:
                atmost(r, h)
            elif w % 2:
                for S in combinations(r, h + 1):
                    add([-v for v in S])
            else:
                for S in combinations(r[1:], h - 1):
                    add([-r[0]] + [-v for v in S])
                for S in combinations(r[1:], h + 1):
                    add([-v for v in S])

    def side(xv, checks, stabs, reps, s):
        for c in checks:
            xor0([xv[i] for i in _bits(c)])
        atmost(xv, W)
        localmin(xv, stabs)
        ps = []
        for L in reps:
            p = new()
            xor0([xv[i] for i in _bits(L)], p)
            ps.append(p)
        add([-s] + ps)
        for v in xv:
            add([s, -v])

    side(list(range(1, n + 1)), HZ, HX, LZ, sel)
    side(list(range(n + 1, 2 * n + 1)), HX, HZ, LX, -sel)
    meta = {"n": n, "sel": sel, "LZ": [_bits(v) for v in LZ],
            "LX": [_bits(v) for v in LX]}
    return cnt[0], clauses, meta


def decode(model_lits, instance, meta):
    n = int(instance.get("n", 0) or 0)
    pos = set(l for l in model_lits if l > 0)
    cands = [("X", 0, instance.get("HZ") or [], meta.get("LZ") or []),
             ("Z", n, instance.get("HX") or [], meta.get("LX") or [])]
    if meta.get("sel", 2 * n + 1) not in pos:
        cands.reverse()
    for typ, off, checks, reps in cands:
        sup = [i for i in range(n) if off + i + 1 in pos]
        S = set(sup)
        if not sup:
            continue
        if any(sum(1 for i in c if i in S) % 2 for c in checks):
            continue
        if any(sum(1 for i in L if i in S) % 2 for L in reps):
            return {"type": typ, "support": sup}
    typ, off = cands[0][0], cands[0][1]
    return {"type": typ, "support": [i for i in range(n) if off + i + 1 in pos]}
