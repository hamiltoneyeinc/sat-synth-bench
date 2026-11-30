"""SAT encoder for synth_css_dist (CSS code minimum distance <= max_weight).

Two independent copies of the qubit variables are used: x (candidate X-logical) and
z (candidate Z-logical).  For each side the hard constraints are
  * commutation: every (row-reduced) check of the opposite type has even overlap,
  * cardinality: weight <= W (Sinz sequential counter),
  * p_i <-> <v, L_i> for a basis L_1..L_k of the opposite-type logical operators
    (v in ker(H_other) is outside rowspace(H_same) iff some p_i is true).
One final clause OR(p_i) v OR(q_j) asks for a nontrivial operator on either side.

Sound symmetry breaking: if a nontrivial logical of weight <= W exists, take the
lexicographically smallest one among those of globally minimum weight.  For every
stabilizer h of the same type, v+h is again a nontrivial logical, hence
|v & h| <= |h|/2, and if |v & h| == |h|/2 then v[min(h)] = 0.  These constraints are
added for generators and low-weight pair products; the all-zero vector satisfies
them, so the unused side is never blocked.
"""
from itertools import combinations

_DIRECT = 10  # stabilizers up to this weight get clause-enumerated symmetry breaking


def _pc(v):
    return bin(v).count("1")


def _mask(row):
    m = 0
    for q in row:
        m ^= 1 << int(q)
    return m


def _bits(m):
    out, i = [], 0
    while m:
        if m & 1:
            out.append(i)
        m >>= 1
        i += 1
    return out


def _rows(instance, key, n):
    full = (1 << n) - 1
    return [m for m in (_mask(r) & full for r in (instance.get(key) or [])) if m]


def _insert(basis, r):
    """Insert r into a fully reduced GF(2) basis; return the reduced remainder."""
    for pb, br in basis:
        if r >> pb & 1:
            r ^= br
    if r:
        pb = r.bit_length() - 1
        for e in basis:
            if e[1] >> pb & 1:
                e[1] ^= r
        basis.append([pb, r])
    return r


def _kernel(rows, n):
    basis = []
    for r in rows:
        _insert(basis, r)
    piv = set(pb for pb, _ in basis)
    ker = []
    for f in range(n):
        if f in piv:
            continue
        v = 1 << f
        for pb, br in basis:
            if br >> f & 1:
                v |= 1 << pb
        ker.append(v)
    return ker


def _logicals(HA, HB, n):
    """Basis of ker(HA) modulo rowspace(HB)."""
    basis = []
    for r in HB:
        _insert(basis, r)
    return [v for v in _kernel(HA, n) if _insert(basis, v)]


def _shrink(vecs, extra, passes=30):
    """Greedy weight reduction by elementary row operations (span is preserved)."""
    vecs = list(vecs)
    m = len(vecs)
    for _ in range(passes):
        changed = False
        for i in range(m):
            w = _pc(vecs[i])
            for j in range(m + len(extra)):
                if j == i:
                    continue
                t = vecs[i] ^ (vecs[j] if j < m else extra[j - m])
                wt = _pc(t)
                if wt < w:
                    vecs[i], w, changed = t, wt, True
        if not changed:
            break
    return [v for v in vecs if v]


def _stabs(orig, shr, n):
    """Stabilizer group elements used for symmetry breaking."""
    seen, out = set(), []
    for h in shr + orig:
        if h and h not in seen:
            seen.add(h)
            out.append(h)
    ext = []
    for i in range(len(out)):
        for j in range(i):
            if out[i] & out[j]:
                t = out[i] ^ out[j]
                if t and t not in seen and _pc(t) <= 8:
                    seen.add(t)
                    ext.append(t)
    ext.sort(key=lambda t: (_pc(t), t))
    return out + ext[:4 * n]


def encode(instance):
    n = int(instance.get("n", 0))
    W = int(instance.get("max_weight", 0))
    meta = {"n": n, "xoff": 0, "zoff": n}
    bad = (1, [[1], [-1]], meta)
    if n <= 0 or W < 1:
        return bad
    HX, HZ = _rows(instance, "HX", n), _rows(instance, "HZ", n)
    SX, SZ = _shrink(HX, []), _shrink(HZ, [])
    LZ = _shrink(_logicals(HX, HZ, n), SZ)  # detect nontrivial X operators
    LX = _shrink(_logicals(HZ, HX, n), SX)  # detect nontrivial Z operators
    if not LZ and not LX:
        return bad

    P = 2 * n
    cnt = [P]
    cls = []
    add = cls.append

    def new():
        cnt[0] += 1
        return cnt[0]

    def par(vs):  # XOR(vs) == 0, direct encoding
        for b in range(1 << len(vs)):
            if _pc(b) & 1:
                add([-v if b >> i & 1 else v for i, v in enumerate(vs)])

    def xor0(lits):  # XOR(lits) == 0, chained with Tseitin variables
        lits = list(lits)
        while len(lits) > 4:
            t = new()
            par(lits[:3] + [t])
            lits = [t] + lits[3:]
        par(lits)

    def counter(lits, K, cap):
        """Sinz registers: result[j] is forced true if >= j+1 of lits are true.
        With cap, additionally enforce at most K true literals."""
        prev = []
        for x in lits:
            if cap and len(prev) == K:
                add([-x, -prev[K - 1]])
            cur = []
            for j in range(min(K, len(prev) + 1)):
                v = new()
                cur.append(v)
                if j < len(prev):
                    add([-prev[j], v])
                add([-x, v] if j == 0 else [-x, -prev[j - 1], v])
            prev = cur
        return prev

    def atmost(lits, K):
        if K <= 0:
            for x in lits:
                add([-x])
        elif K < len(lits):
            counter(lits, K, True)

    def symbreak(h):
        s = len(h)
        m = s // 2
        if m > W or (s & 1 and m >= W):
            return  # already implied by the global weight bound
        if s & 1:
            if s <= _DIRECT:
                for c in combinations(h, m + 1):
                    add([-v for v in c])
            else:
                atmost(h, m)
            return
        a, rest = h[0], h[1:]
        if s <= _DIRECT:
            if m < W:
                for c in combinations(rest, m + 1):
                    add([-v for v in c])
            for c in combinations(rest, m - 1):
                add([-a] + [-v for v in c])
        else:
            r = counter(rest, m, True)
            add([-a, -r[m - 2]])

    def side(off, checks, stabs, logs):
        X = [off + i + 1 for i in range(n)]
        for r in checks:
            xor0([X[q] for q in _bits(r)])
        atmost(X, W)
        for h in stabs:
            symbreak([X[q] for q in _bits(h)])
        out = []
        for l in logs:
            p = new()
            xor0([X[q] for q in _bits(l)] + [p])
            out.append(p)
        return out

    goal = side(0, SZ, _stabs(HX, SX, n), LZ) + side(n, SX, _stabs(HZ, SZ, n), LX)
    add(goal)

    # Renumber so that the primary qubit variables get the highest indices.
    nv = cnt[0]
    A = nv - P

    def ren(l):
        v = abs(l)
        v = v + A if v <= P else v - P
        return v if l > 0 else -v

    cls = [[ren(l) for l in c] for c in cls]
    meta = {"n": n, "xoff": A, "zoff": A + n}
    return nv, cls, meta


def decode(model_lits, instance, meta):
    n = int(instance.get("n", meta.get("n", 0)))
    W = int(instance.get("max_weight", 0))
    pos = set(l for l in model_lits if l > 0)
    HX, HZ = _rows(instance, "HX", n), _rows(instance, "HZ", n)
    xoff, zoff = int(meta.get("xoff", 0)), int(meta.get("zoff", n))
    first = None
    for typ, off, comm, stab in (("X", xoff, HZ, HX), ("Z", zoff, HX, HZ)):
        sup = [i for i in range(n) if off + i + 1 in pos]
        if first is None:
            first = {"type": typ, "support": sup}
        if not sup or len(sup) > W:
            continue
        v = _mask(sup)
        if any(_pc(v & r) & 1 for r in comm):
            continue
        basis = []
        for r in stab:
            _insert(basis, r)
        if _insert(basis, v):
            return {"type": typ, "support": sup}
    return first
