"""SAT encoder for synth_css_dist (CSS code minimum distance <= max_weight).

Encoding (one independent copy per logical type, joined by one clause):
  X-type: A = HZ, B = HX.   Z-type: A = HX, B = HZ.
  * x in ker(A): one XOR constraint per row of a (span-preserving) sparsified
    basis of rowspace(A).
  * x not in rowspace(B)  <=>  some u in ker(B) has u.x = 1.  A basis L of
    ker(B) modulo rowspace(A) is found by Gaussian elimination; t_i <-> l_i.x
    (Tseitin XOR) and a single clause OR(all t_i of both types) is added.
  * weight <= W: one-directional totalizer truncated at W.
  * Sound symmetry breaking: let x be the lexicographically smallest among the
    globally minimum-weight nontrivial logicals of its type.  For every
    stabilizer h in rowspace(B) commuting with A, x^h is again a nontrivial
    logical, hence |x & h| <= |h|/2, and on a tie the lowest qubit of h is not
    in x.  All such constraints hold simultaneously for that single x.
Only polynomial-time GF(2) linear algebra is done in Python; CaDiCaL searches.
"""
from itertools import combinations

CAP_ROW, CAP_PAIR, SB_BUDGET = 10, 8, 20000


def _pc(x):
    return bin(x).count("1")


def _mask(row, n):
    m = 0
    for q in row:
        if 0 <= int(q) < n:
            m |= 1 << int(q)
    return m


def _bits(m):
    out = []
    while m:
        low = m & -m
        out.append(low.bit_length() - 1)
        m ^= low
    return out


def _reduce(piv, r):
    for c, p in piv.items():
        if (r >> c) & 1:
            r ^= p
    return r


def _ins(piv, r):
    """Insert r into the RREF basis piv {pivot column: row}; return remainder."""
    r = _reduce(piv, r)
    if r:
        c = (r & -r).bit_length() - 1
        for c2 in list(piv):
            if (piv[c2] >> c) & 1:
                piv[c2] ^= r
        piv[c] = r
    return r


def _basis(rows):
    piv = {}
    for r in rows:
        _ins(piv, r)
    return piv


def _kernel(rows, n):
    piv = _basis(rows)
    ker = []
    for f in range(n):
        if f not in piv:
            v = 1 << f
            for c, p in piv.items():
                if (p >> f) & 1:
                    v |= 1 << c
            ker.append(v)
    return ker


def _same_span(X, Y):
    px, py = _basis(X), _basis(Y)
    return all(_reduce(py, r) == 0 for r in X) and all(_reduce(px, r) == 0 for r in Y)


def _sparsify(rows):
    """Greedy elementary row operations lowering row weights (same rowspace)."""
    orig = [r for r in rows if r]
    rows = list(orig)
    w = [_pc(r) for r in rows]
    for _ in range(30):
        changed = False
        for i in range(len(rows)):
            for j in range(len(rows)):
                if i != j and rows[i] & rows[j] and w[j] < 2 * _pc(rows[i] & rows[j]):
                    rows[i] ^= rows[j]
                    w[i] = _pc(rows[i])
                    changed = True
        if not changed:
            break
    out = sorted(set(r for r in rows if r))
    return out if _same_span(orig, out) else orig


def _tests(A, A2, B, n):
    """Basis of ker(B) modulo rowspace(A), greedily weight-reduced."""
    piv = _basis(A)
    L = []
    for v in _kernel(B, n):
        r = _ins(piv, v)
        if r:
            L.append(r)
    for _ in range(50):
        changed = False
        for i in range(len(L)):
            for g in A2 + L[:i] + L[i + 1:]:
                if _pc(L[i] ^ g) < _pc(L[i]):
                    L[i] ^= g
                    changed = True
        if not changed:
            break
    return L


def _xor_direct(vs, rhs, cl):
    for bits in range(1 << len(vs)):
        if _pc(bits) % 2 != rhs:
            cl.append([-v if (bits >> i) & 1 else v for i, v in enumerate(vs)])


def _xor(vs, rhs, new, cl):
    """XOR of the variables vs equals rhs (Tseitin split into arity <= 4)."""
    vs = list(vs)
    while len(vs) > 4:
        y = new()
        _xor_direct(vs[:3] + [y], 0, cl)
        vs = vs[3:] + [y]
    _xor_direct(vs, rhs, cl)


def _atmost(xs, W, new, cl):
    """At most W of xs are true (truncated one-directional totalizer)."""
    if W >= len(xs):
        return

    def build(lo, hi, root):
        if hi - lo == 1:
            return [xs[lo]]
        mid = (lo + hi) // 2
        a = build(lo, mid, False)
        b = build(mid, hi, False)
        m = 0 if root else min(len(a) + len(b), W)
        o = [new() for _ in range(m)]
        for i in range(len(a) + 1):
            for j in range(len(b) + 1):
                s = i + j
                if s == 0 or s > W + 1:
                    continue
                c = []
                if i:
                    c.append(-a[i - 1])
                if j:
                    c.append(-b[j - 1])
                if s <= m:
                    cl.append(c + [o[s - 1]])
                elif s == W + 1:
                    cl.append(c)
        return o

    build(0, len(xs), True)


def _stab_clauses(xs, A, B2, W, cl):
    """Min-weight + lex-min constraints w.r.t. small stabilizer elements."""
    good = [b for b in B2 if all(_pc(a & b) % 2 == 0 for a in A)]
    S = set(g for g in good if _pc(g) <= CAP_ROW)
    for i in range(len(good)):
        for j in range(i):
            if good[i] & good[j]:
                h = good[i] ^ good[j]
                if 0 < _pc(h) <= CAP_PAIR:
                    S.add(h)
    budget = SB_BUDGET
    for h in sorted(S, key=lambda z: (_pc(z), z)):
        hs = [xs[q] for q in _bits(h)]
        s = len(hs)
        m = s // 2
        if s % 2:
            groups = [combinations(hs, m + 1)]
        else:
            groups = [[(hs[0],) + c for c in combinations(hs[1:], m - 1)],
                      combinations(hs[1:], m + 1)]
        for grp in groups:
            for c in grp:
                if len(c) <= W:
                    cl.append([-v for v in c])
                    budget -= 1
        if budget <= 0:
            break


def _side(n, A, B, W, new, cl):
    """Vectors x with A x = 0, x not in rowspace(B), weight <= W."""
    A = [a for a in A if a]
    B = [b for b in B if b]
    A2 = _sparsify(A)
    B2 = _sparsify(B)
    L = _tests(A, A2, B, n)
    if not L:
        return [], []
    xs = [new() for _ in range(n)]
    for a in A2:
        _xor([xs[q] for q in _bits(a)], 0, new, cl)
    tv = []
    for l in L:
        t = new()
        tv.append(t)
        _xor([xs[q] for q in _bits(l)] + [t], 0, new, cl)
    _atmost(xs, W, new, cl)
    _stab_clauses(xs, A2, B2, W, cl)
    return xs, tv


def _load(instance):
    n = int(instance.get("n", 0) or 0)
    W = int(instance.get("max_weight", 0) or 0)
    HX = [_mask(r, n) for r in (instance.get("HX") or [])]
    HZ = [_mask(r, n) for r in (instance.get("HZ") or [])]
    return n, W, HX, HZ


def encode(instance):
    n, W, HX, HZ = _load(instance)
    triv = (1, [[1], [-1]], {"sides": []})
    if n <= 0 or W < 1:
        return triv
    W = min(W, n)
    cnt = [0]
    cl = []

    def new():
        cnt[0] += 1
        return cnt[0]

    sides = []
    for typ, A, B in (("X", HZ, HX), ("Z", HX, HZ)):
        xs, tv = _side(n, A, B, W, new, cl)
        if tv:
            sides.append({"type": typ, "x": xs, "t": tv})
    if not sides:
        return triv
    cl.append([t for s in sides for t in s["t"]])
    return cnt[0], cl, {"sides": sides}


def _valid(sup, typ, n, W, HX, HZ):
    A, B = (HZ, HX) if typ == "X" else (HX, HZ)
    m = _mask(sup, n)
    if not (1 <= len(sup) <= W):
        return False
    if any(_pc(a & m) % 2 for a in A):
        return False
    return _reduce(_basis(B), m) != 0


def decode(model_lits, instance, meta):
    pos = set(l for l in model_lits if l > 0)
    n, W, HX, HZ = _load(instance)
    cands = []
    for s in meta.get("sides", []):
        sup = sorted(q for q, v in enumerate(s["x"]) if v in pos)
        cands.append((any(t in pos for t in s["t"]), s["type"], sup))
    for flag, typ, sup in cands:
        if flag and _valid(sup, typ, n, W, HX, HZ):
            return {"type": typ, "support": sup}
    for flag, typ, sup in cands:
        if _valid(sup, typ, n, W, HX, HZ):
            return {"type": typ, "support": sup}
    for flag, typ, sup in cands:
        if flag:
            return {"type": typ, "support": sup}
    return {"type": "X", "support": []}
