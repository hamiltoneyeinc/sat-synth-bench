"""SAT encoder for synth_css_dist (CSS code minimum distance, decision version).

Two blocks of n variables (x = X-type operator, z = Z-type operator) plus a selector s.
Per block (shown for X; the Z block is the mirror image):
  * parity (XOR) constraints: x commutes with every row of a sparsified generating set of HZ;
  * nontriviality: x is outside rowspace(HX)  <=>  x.L = 1 for some Z-logical representative L
    (basis of ker(HX)/rowspace(HZ) from GF(2) elimination), via Tseitin XORs t_j and one clause;
  * weight <= W via a truncated totalizer;
  * sound symmetry breaking on stabilizer degeneracy: if any solution exists, take the nontrivial
    logical x* of minimum weight and, among those, lexicographically least.  For every stabilizer
    h in rowspace(HX), x*+h is also a nontrivial logical, hence |x* & h| <= |h|/2, and on a tie
    x*[min h] = 0.  Emitted as short negative clauses for low-weight stabilizer elements.
The selector picks the active block and zeroes the other one (the all-zero vector satisfies every
unconditional constraint of a block), so the two searches do not interfere.
"""
from itertools import combinations
from math import factorial


def _pc(x):
    return bin(x).count("1")


def _nck(n, k):
    return factorial(n) // (factorial(k) * factorial(n - k)) if 0 <= k <= n else 0


def _rows(H):
    out = []
    for sup in H:
        m = 0
        for q in sup:
            m ^= 1 << int(q)
        out.append(m)
    return out


def _bits(m):
    out = []
    while m:
        b = m & -m
        out.append(b.bit_length() - 1)
        m ^= b
    return out


def _insert(piv, r):
    """Reduce r by the RREF basis piv ([pivot, row] pairs); insert if independent."""
    for p, b in piv:
        if r >> p & 1:
            r ^= b
    if r:
        p = r.bit_length() - 1
        for e in piv:
            if e[1] >> p & 1:
                e[1] ^= r
        piv.append([p, r])
    return r


def _nullspace(rows, n):
    piv = []
    for r in rows:
        _insert(piv, r)
    pcols = set(p for p, _ in piv)
    out = []
    for f in range(n):
        if f not in pcols:
            v = 1 << f
            for p, b in piv:
                if b >> f & 1:
                    v |= 1 << p
            out.append(v)
    return out


def _logicals(A, B, n):
    """Vectors of ker(A) that, together with rowspace(B), span ker(A)."""
    piv = []
    for r in B:
        _insert(piv, r)
    return [v for v in _nullspace(A, n) if _insert(piv, v)]


def _sparsify(vs, extra=()):
    """Greedy weight reduction by invertible row operations (span is preserved)."""
    vs, extra = list(vs), list(extra)
    k = len(vs)
    for _ in range(40):
        changed = False
        for i in range(k):
            wi = _pc(vs[i])
            for j in range(k + len(extra)):
                if j != i:
                    c = vs[i] ^ (vs[j] if j < k else extra[j - k])
                    wc = _pc(c)
                    if wc < wi:
                        vs[i], wi, changed = c, wc, True
        if not changed:
            break
    return vs


def _stab_elems(base, W, limit=3000):
    """Low-weight elements of the stabilizer row space: rows plus sums of 2-3 overlapping rows."""
    base = [r for r in base if r]
    rcap, scap = min(2 * W, 12), min(2 * W, 8)
    seen = set(r for r in base if _pc(r) <= rcap)
    frontier = sorted(seen)
    for _ in range(2):
        new = set()
        for e in frontier:
            for r in base:
                if e & r:
                    c = e ^ r
                    if c and c not in seen and _pc(c) <= scap:
                        new.add(c)
            if len(seen) + len(new) > limit:
                break
        seen |= new
        frontier = sorted(new)
    return sorted(seen, key=lambda h: (_pc(h), h))


class _B:
    def __init__(self, nv):
        self.nv = nv
        self.cl = []

    def new(self):
        self.nv += 1
        return self.nv

    def _par(self, vs, rhs):
        w = len(vs)
        for m in range(1 << w):
            if (_pc(m) & 1) != rhs:
                self.cl.append([-vs[i] if m >> i & 1 else vs[i] for i in range(w)])

    def xor(self, vs, rhs):
        """XOR of vs equals rhs; long XORs are cut into arity-4 pieces (tree shaped)."""
        vs = list(vs)
        while len(vs) > 5:
            a = self.new()
            self._par(vs[:3] + [a], 0)
            vs = vs[3:] + [a]
        self._par(vs, rhs)

    def _merge(self, a, c, W, top):
        m = 0 if top else min(len(a) + len(c), W)
        r = [self.new() for _ in range(m)]
        for i in range(len(a) + 1):
            for j in range(len(c) + 1):
                k = i + j
                if k == 0 or k > W + 1 or (top and k <= W):
                    continue
                cl = ([-a[i - 1]] if i else []) + ([-c[j - 1]] if j else [])
                if k <= W:
                    cl.append(r[k - 1])
                self.cl.append(cl)
        for i in range(1, m):
            self.cl.append([-r[i], r[i - 1]])
        return r

    def atmost(self, xs, W):
        """sum(xs) <= W, totalizer truncated at W (overflow W+1 is a direct conflict clause)."""
        if W >= len(xs):
            return
        nodes = [[x] for x in xs]
        while len(nodes) > 1:
            top = len(nodes) == 2
            nxt = [self._merge(nodes[i], nodes[i + 1], W, top)
                   for i in range(0, len(nodes) - 1, 2)]
            if len(nodes) & 1:
                nxt.append(nodes[-1])
            nodes = nxt

    def stab(self, var, elems, W, budget=30000):
        """Minimum-weight / lex-least coset representative constraints (see module docstring)."""
        for h in elems:
            q = [var[i] for i in _bits(h)]
            w = len(q)
            if w > 2 * W:
                continue
            t = (w - 1) // 2
            cost = _nck(w - 1, t) + _nck(w - 1, w // 2 + 1)
            if cost > budget:
                break
            budget -= cost
            for S in combinations(q[1:], t):  # x[min h] = 1  ->  |x & h| <= (w-1)//2
                self.cl.append([-q[0]] + [-v for v in S])
            for S in combinations(q[1:], w // 2 + 1):  # |x & h| <= w//2
                self.cl.append([-v for v in S])


def _side(b, n, off, checks, stabs, sstabs, logs, W, css):
    var = [off + q + 1 for q in range(n)]
    for h in sorted(set(checks)):
        b.xor([var[q] for q in _bits(h)], 0)
    ts = []
    for L in logs:
        t = b.new()
        ts.append(t)
        b.xor([var[q] for q in _bits(L)] + [t], 0)
    b.atmost(var, W)
    if css:
        b.stab(var, _stab_elems(sorted(set(stabs) | set(sstabs)), W), W)
    return ts


def encode(instance):
    n = int(instance.get("n", 0))
    W = int(instance.get("max_weight", 0))
    triv = (1, [[1], [-1]], {"trivial": True})
    if n <= 0 or W < 1:
        return triv
    HX = _rows(instance.get("HX") or [])
    HZ = _rows(instance.get("HZ") or [])
    LZ = _logicals(HX, HZ, n)  # Z-type representatives: detect nontrivial X operators
    LX = _logicals(HZ, HX, n)  # X-type representatives: detect nontrivial Z operators
    if not LZ and not LX:
        return triv
    W = min(W, n)
    css = all(_pc(a & c) % 2 == 0 for a in HX for c in HZ)
    SX, SZ = HX, HZ
    if css:
        SX, SZ = _sparsify(HX), _sparsify(HZ)
        LZ, LX = _sparsify(LZ, SZ), _sparsify(LX, SX)
    b = _B(2 * n + 1)
    s = 2 * n + 1
    tx = _side(b, n, 0, SZ, HX, SX, LZ, W, css)
    tz = _side(b, n, n, SX, HZ, SZ, LX, W, css)
    b.cl.append([-s] + tx)
    b.cl.append([s] + tz)
    for q in range(1, n + 1):
        b.cl.append([s, -q])
        b.cl.append([-s, -(n + q)])
    return b.nv, b.cl, {"n": n, "s": s}


def _valid(sup, checks, stabs, W):
    v = 0
    for q in sup:
        v |= 1 << q
    if not 1 <= len(sup) <= W or any(_pc(v & h) & 1 for h in checks):
        return False
    piv = []
    for r in stabs:
        _insert(piv, r)
    return _insert(piv, v) != 0


def decode(model_lits, instance, meta):
    n = int(instance.get("n", 0))
    W = int(instance.get("max_weight", 0))
    pos = set(l for l in model_lits if l > 0)
    HX = _rows(instance.get("HX") or [])
    HZ = _rows(instance.get("HZ") or [])
    cand = [("X", [q for q in range(n) if q + 1 in pos], HZ, HX),
            ("Z", [q for q in range(n) if n + q + 1 in pos], HX, HZ)]
    if meta.get("s") not in pos:
        cand.reverse()
    for typ, sup, checks, stabs in cand:
        if _valid(sup, checks, stabs, W):
            return {"type": typ, "support": sup}
    return {"type": cand[0][0], "support": cand[0][1]}
