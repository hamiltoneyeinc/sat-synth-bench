"""SAT encoder for synth_css_dist (CSS code minimum distance, decision version).

Variables: x block 1..n (X-type operator), z block n+1..2n (Z-type operator), selector s = 2n+1.
Per block (shown for X; the Z block is the mirror image):
  * parity (XOR) constraints: x commutes with a low-weight generating set of rowspace(HZ), plus
    some of the lightest redundant elements of that row space (implied; extra propagation);
  * nontriviality: x is outside rowspace(HX)  <=>  x.L = 1 for some Z-logical representative L
    (basis of ker(HX)/rowspace(HZ) from GF(2) elimination), via Tseitin XORs t_j = x.L_j and one
    clause; t_j is also tied to a few other light members of the coset L_j + rowspace(HZ)
    (implied by the parity checks, because x.h = 0 for every h in rowspace(HZ));
  * weight <= W via a truncated totalizer (weight >= 1 follows from nontriviality);
  * sound symmetry breaking on stabilizer degeneracy: if any solution exists, take the nontrivial
    logical x* of minimum weight and, among those, lexicographically least.  For every stabilizer
    h in rowspace(HX), x*+h is also a nontrivial logical, hence |x* & h| <= |h|/2, and on a tie
    x*[min h] = 0.  Emitted as short negative clauses for low-weight stabilizer elements.
The selector picks the active block and zeroes the other one (the all-zero vector satisfies every
unconditional constraint of a block), so the two searches do not interfere.  If rowspace(HX) ==
rowspace(HZ) the X and Z problems are literally the same set, so only the X block is encoded.
"""
from itertools import combinations

_pc = getattr(int, "bit_count", None) or (lambda x: bin(x).count("1"))
_wkey = lambda v: (_pc(v), v)

def _rows(H, n):
    out = []
    for sup in H or []:
        m = 0
        for q in sup:
            if 0 <= int(q) < n:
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
        if (r >> p) & 1:
            r ^= b
    if r:
        p = r.bit_length() - 1
        for e in piv:
            if (e[1] >> p) & 1:
                e[1] ^= r
        piv.append([p, r])
    return r

def _basis(rows):
    piv = []
    for r in rows:
        _insert(piv, r)
    return piv

def _nullspace(rows, n):
    piv = _basis(rows)
    pcols = set(p for p, _ in piv)
    out = []
    for f in range(n):
        if f not in pcols:
            v = 1 << f
            for p, b in piv:
                if (b >> f) & 1:
                    v |= 1 << p
            out.append(v)
    return out

def _logicals(A, B, n):
    """Vectors of ker(A) that, together with rowspace(B), span ker(A) (needs B inside ker(A))."""
    piv = _basis(B)
    return [v for v in _nullspace(A, n) if _insert(piv, v)]

def _sparsify(vs, extra=()):
    """Greedy weight reduction by invertible row operations (span modulo extra is preserved)."""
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

def _reps(L, pool, span, m):
    """Light members of the coset L + stabilizers, lightest first (at most m + 1 of them).
    span = every nonzero stabilizer (exact search) or None (two rounds of moves by pool)."""
    cap = _pc(L) + 2
    seen, front = {L}, [L]
    if span is not None:
        seen.update(c for c in (L ^ h for h in span) if _pc(c) <= cap)
    else:
        for _ in range(2):
            new = set(e ^ h for e in front for h in pool) - seen
            front = sorted((c for c in new if _pc(c) <= cap), key=_wkey)[:4 * m + 4]
            seen.update(front)
    out = sorted((c for c in seen if c), key=_wkey)
    return [c for c in out[:m + 1] if _pc(c) <= _pc(out[0]) + 2]

def _gens(H, lim=14):
    """(generating set of rowspace(H) used as parity checks, all nonzero span elements or None).
    Small rank: Gray-code walk over the whole span, minimum-weight basis (matroid greedy) plus
    the lightest redundant elements.  Larger rank: greedily sparsified rows, span not listed."""
    basis = [b for _, b in _basis(H)]
    if len(basis) > lim:
        return [r for r in _sparsify(H) if r], None
    cur, allv = 0, []
    for i in range(1, 1 << len(basis)):
        cur ^= basis[(i & -i).bit_length() - 1]
        allv.append(cur)
    allv.sort(key=_wkey)
    piv, gens = [], []
    for h in allv:
        if len(gens) < len(basis) and _insert(piv, h):
            gens.append(h)
    return sorted(set(gens + allv[:2 * len(basis)])), allv

def _stab_elems(base, allv, W, limit=3000):
    """Low-weight stabilizer elements: the whole span if listed, else sums of 2-4 touching rows."""
    base = [r for r in base if r]
    rcap, scap = min(2 * W, 12), min(2 * W, 8)
    seen = set(r for r in base if _pc(r) <= rcap)
    frontier = sorted(seen) if allv is None else []
    seen.update(h for h in allv or [] if _pc(h) <= scap)
    for _ in range(3):
        new = set()
        for e in frontier:
            if len(seen) + len(new) > limit:
                break
            for r in base:
                if e & r:
                    c = e ^ r
                    if c and c not in seen and _pc(c) <= scap:
                        new.add(c)
        seen |= new
        frontier = sorted(new)
    return sorted(seen, key=_wkey)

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
                self.cl.append([-vs[i] if (m >> i) & 1 else vs[i] for i in range(w)])

    def xor(self, vs, rhs):
        """XOR of vs equals rhs; long XORs are cut into arity-4 pieces."""
        vs = list(vs)
        while len(vs) > 5:
            a = self.new()
            self._par(vs[:3] + [a], 0)
            vs = vs[3:] + [a]
        if vs or not rhs:  # never emit an empty clause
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
            if w == 0 or w > min(2 * W, 12):
                continue  # w > 2W: |x & h| <= W < w/2 already; w > 12: too many clauses
            t, u = (w - 1) // 2, w // 2 + 1
            new = [[-q[0]] + [-v for v in S] for S in combinations(q[1:], t)]  # x[min h] = 1
            if u <= W:  # |x & h| <= w//2 (otherwise implied by the weight bound)
                new += [[-v for v in S] for S in combinations(q[1:], u)]
            if len(new) <= budget:
                budget -= len(new)
                self.cl += new

def _side(b, n, off, checks, elems, logs, pool, span, W):
    var = [off + q + 1 for q in range(n)]
    for h in sorted(set(checks)):
        b.xor([var[q] for q in _bits(h)], 0)
    m = min(8, 24 // max(1, len(logs)))
    if span is not None and len(span) * len(logs) > 800000:
        span = None
    ts = []
    for L in logs:
        t = b.new()
        ts.append(t)
        for R in _reps(L, pool, span, m) or [L]:  # every R is in the coset of L: x.R = x.L
            b.xor([var[q] for q in _bits(R)] + [t], 0)
    b.atmost(var, W)
    b.stab(var, elems, W)
    return ts

def encode(instance):
    n = int(instance.get("n") or 0)
    W = int(instance.get("max_weight") or 0)
    triv = (1, [[1], [-1]], {"trivial": True})
    if n <= 0 or W < 1:
        return triv
    HX, HZ = _rows(instance.get("HX"), n), _rows(instance.get("HZ"), n)
    css = all(_pc(a & c) % 2 == 0 for a in HX for c in HZ)
    if css:
        LZ = _logicals(HX, HZ, n)  # Z-type representatives: detect nontrivial X operators
        LX = _logicals(HZ, HX, n)  # X-type representatives: detect nontrivial Z operators
    else:  # never for valid instances; a full kernel basis is an exact detector regardless
        LZ, LX = _nullspace(HX, n), _nullspace(HZ, n)
    if not LZ and not LX:
        return triv  # k <= 0: no nontrivial logical operator exists
    W = min(W, n)
    (CX, EX), (CZ, EZ) = _gens(HX), _gens(HZ)  # same row spaces as HX / HZ
    ex, ez, sx, sz = [], [], None, None
    if css:  # coset arguments (sparsification, representatives, symmetry breaking)
        LZ, LX = _sparsify(LZ, CZ), _sparsify(LX, CX)
        ex, ez, sx, sz = _stab_elems(HX + CX, EX, W), _stab_elems(HZ + CZ, EZ, W), EX, EZ
        if EX is None:  # span not listed: add light sums of rows as redundant parity checks
            CX = CX + [h for h in ex if _pc(h) <= 6][:2 * len(CX)]
        if EZ is None:
            CZ = CZ + [h for h in ez if _pc(h) <= 6][:2 * len(CZ)]
    # equal row spaces: the X and Z solution sets coincide, one block suffices
    dual = len(_basis(HX)) == len(_basis(HZ)) == len(_basis(HX + HZ))
    s = 2 * n + 1
    b = _B(s)
    tx = _side(b, n, 0, CZ, ex, LZ, ez[:256], sz, W)
    tz = [] if dual else _side(b, n, n, CX, ez, LX, ex[:256], sx, W)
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
    return _insert(_basis(stabs), v) != 0

def decode(model_lits, instance, meta):
    n = int(instance.get("n") or 0)
    W = int(instance.get("max_weight") or 0)
    pos = set(int(l) for l in model_lits if int(l) > 0)
    HX, HZ = _rows(instance.get("HX"), n), _rows(instance.get("HZ"), n)
    cand = [("X", [q for q in range(n) if q + 1 in pos], HZ, HX),
            ("Z", [q for q in range(n) if n + q + 1 in pos], HX, HZ)]
    if (meta or {}).get("s") not in pos:
        cand.reverse()
    for typ, sup, checks, stabs in cand:
        if _valid(sup, checks, stabs, W):
            return {"type": typ, "support": sup}
    return {"type": cand[0][0], "support": cand[0][1]}
