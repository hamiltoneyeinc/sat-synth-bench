"""Sound SAT encoder for synth_css_dist (CSS code minimum distance, decision form).

Layout: x_i = i+1 (X-type operator), z_i = n+i+1 (Z-type operator), auxiliaries,
and a selector `sel` allocated last (true: X side carries the witness).

X side (the Z side is the mirror image with HX and HZ swapped):
  * HZ x = 0 as chunked XOR constraints (rows greedily weight-reduced, which
    preserves the row space, plus a few implied checks of weight <= 4);
  * q_j <-> <x, L_j>, the L_j representing a basis of ker(HX)/rowspace(HZ).
    rowspace(HX) = ker(HX)^perp and ker(HX) = span(L) + rowspace(HZ), so for
    x in ker(HZ): x not in rowspace(HX) <=> some q_j is true;
  * weight(x) <= W by a truncated one-directional totalizer;
  * symmetry breaking: let x* be the (weight, lex)-minimum over ALL nontrivial
    logicals of this type.  For each nonzero h in rowspace(HX), x*+h is again
    a nontrivial logical and differs from x*, hence |x* & h| <= |h|/2 and on
    equality x*[min(h)] = 0.  x* satisfies all of these at once, so emitting
    them for any set of stabiliser elements preserves satisfiability.
The all-zero vector satisfies every per-side constraint, so the unselected
side is forced to zero.  If rowspace(HX) == rowspace(HZ) the X and Z logical
sets coincide and only one side is encoded.  Preprocessing is polynomial-time
GF(2) linear algebra only; CaDiCaL performs the whole search.
"""
from itertools import combinations
from math import comb

_wt = getattr(int, "bit_count", None) or (lambda v: bin(v).count("1"))


def _bits(m):
    out = []
    while m:
        b = m & -m
        out.append(b.bit_length() - 1)
        m ^= b
    return out


def _masks(rows, n):
    out = []
    for r in rows or []:
        m = 0
        for i in r:
            if 0 <= int(i) < n:
                m |= 1 << int(i)
        out.append(m)
    return out


def _add(piv, r):
    """Reduce r by the fully reduced basis piv; insert the residue if nonzero."""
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


def _basis(rows):
    piv = {}
    for r in rows:
        _add(piv, r)
    return piv


def _orth(v, rows):
    return not any(_wt(v & r) & 1 for r in rows)


def _logicals(n, A, B):
    """Representatives of a basis of ker(A) / span(B), with span(B) in ker(A)."""
    pa, pb, out = _basis(A), _basis(B), []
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


def _shrink(vecs, pool):
    """Greedy weight reduction by adding pool elements / other vectors.
    Every step is an elementary operation, so span(vecs) + span(pool) is kept."""
    vecs = list(vecs)
    for _ in range(30):
        changed = False
        for i in range(len(vecs)):
            v = vecs[i]
            w = _wt(v)
            for g in pool + vecs[:i] + vecs[i + 1:]:
                u = v ^ g
                wu = _wt(u)
                if wu < w:
                    v, w, changed = u, wu, True
            vecs[i] = v
        if not changed:
            break
    return vecs


def _rows(H):
    return list(dict.fromkeys(r for r in _shrink(H, []) if r))


def _span(gens, wcap, limit=3000):
    """Generators plus low-weight sums of up to three overlapping generators."""
    seen = set(gens)
    front = gens
    for _ in range(2):
        nxt = []
        for e in front:
            if len(seen) >= limit:
                break
            for g in gens:
                if e & g:
                    h = e ^ g
                    if h and h not in seen and _wt(h) <= wcap:
                        seen.add(h)
                        nxt.append(h)
        front = nxt
    return sorted(seen, key=lambda h: (_wt(h), h))


def encode(instance):
    n = int(instance.get("n", 0) or 0)
    W = min(int(instance.get("max_weight", 0) or 0), n)
    meta = {"n": n, "sel": 0}
    bad = (1, [[1], [-1]], meta)
    if n <= 0 or W < 1:
        return bad
    HX = _rows(_masks(instance.get("HX"), n))
    HZ = _rows(_masks(instance.get("HZ"), n))
    cap = min(10, 2 * W)
    SX = [h for h in _span(HX, cap) if _orth(h, HZ)]  # X-type stabilisers
    SZ = [h for h in _span(HZ, cap) if _orth(h, HX)]  # Z-type stabilisers
    LZ = _shrink(_logicals(n, HX, [h for h in HZ if _orth(h, HX)]), SZ)
    LX = _shrink(_logicals(n, HZ, [h for h in HX if _orth(h, HZ)]), SX)
    LZ = [v for v in LZ if v]  # detect nontrivial X operators
    LX = [v for v in LX if v]  # detect nontrivial Z operators
    if not LZ and not LX:      # k == 0: no nontrivial logical exists
        return bad
    bx = _basis(HX)
    single = (bool(LZ) and len(bx) == len(_basis(HZ))
              and all(_add(bx, z) == 0 for z in HZ))
    clauses = []
    add = clauses.append
    nv = [n if single else 2 * n]

    def new():
        nv[0] += 1
        return nv[0]

    def direct(vs):  # XOR(vs) == 0: forbid every odd assignment
        for a in range(1 << len(vs)):
            if _wt(a) & 1:
                add([-v if a >> i & 1 else v for i, v in enumerate(vs)])

    def xor0(vs):  # XOR(vs) == 0 with Tseitin chunking
        vs = list(vs)
        while len(vs) > 5:
            t = new()
            direct(vs[:3] + [t])
            vs = vs[3:] + [t]
        direct(vs)

    def tot(vs, top):  # out[t-1] is forced true when >= t inputs are true
        if len(vs) == 1:
            return vs
        h = len(vs) // 2
        a, b = tot(vs[:h], False), tot(vs[h:], False)
        out = [] if top else [new() for _ in range(min(len(vs), W))]
        for i in range(len(a) + 1):
            for j in range(len(b) + 1):
                t = i + j
                if t < 1 or t > W + 1 or (top and t <= W):
                    continue
                c = [-a[i - 1]] if i else []
                if j:
                    c.append(-b[j - 1])
                if t <= W:
                    c.append(out[t - 1])
                add(c)
        return out

    def sym(xv, stab):  # coset (weight, lex)-minimality against x + h
        budget = 25000
        for h in stab:
            w = _wt(h)
            m = w // 2
            if w > 12 or w > 2 * W:
                continue
            big = m + 1 <= W  # longer clauses are implied by weight <= W
            if w & 1:
                cost = comb(w, m + 1) if big else 0
            else:
                cost = comb(w - 1, m - 1) + (comb(w - 1, m + 1) if big else 0)
            if cost > budget:
                continue
            budget -= cost
            neg = [-xv[i] for i in _bits(h)]
            if w & 1:
                if big:
                    for T in combinations(neg, m + 1):
                        add(list(T))
            else:
                for T in combinations(neg[1:], m - 1):
                    add([neg[0]] + list(T))
                if big:
                    for T in combinations(neg[1:], m + 1):
                        add(list(T))

    def side(xv, checks, implied, stab, logs):
        cs = dict.fromkeys(checks)
        for h in implied[:4 * n]:  # light implied parity checks
            if _wt(h) <= 4:
                cs.setdefault(h)
        for c in cs:
            xor0([xv[i] for i in _bits(c)])
        qs = []
        for L in logs:
            qs.append(new())
            xor0([xv[i] for i in _bits(L)] + [qs[-1]])
        if W < n:
            tot(xv, True)
        sym(xv, stab)
        return qs

    xs = list(range(1, n + 1))
    qX = side(xs, HZ, SZ, SX, LZ)
    if single:
        add(qX)
        return nv[0], clauses, meta
    zs = list(range(n + 1, 2 * n + 1))
    qZ = side(zs, HX, SX, SZ, LX)
    sel = new()
    add([-sel] + qX)
    add([sel] + qZ)
    for i in range(n):
        add([-sel, -zs[i]])
        add([sel, -xs[i]])
    meta["sel"] = sel
    return nv[0], clauses, meta


def _valid(sup, comm, stab, W):
    if not 1 <= len(sup) <= W:
        return False
    v = 0
    for i in sup:
        v |= 1 << i
    if not _orth(v, comm):
        return False
    return _add(_basis(stab), v) != 0


def decode(model_lits, instance, meta):
    meta = meta or {}
    n = int(instance.get("n", meta.get("n", 0)) or 0)
    W = int(instance.get("max_weight", 0) or 0)
    pos = set(l for l in model_lits if l > 0)
    HX = _masks(instance.get("HX"), n)
    HZ = _masks(instance.get("HZ"), n)
    sel = int(meta.get("sel", 0) or 0)
    xs = [i for i in range(n) if i + 1 in pos]
    zs = [i for i in range(n) if n + i + 1 in pos] if sel else []
    order = [("X", xs, HZ, HX), ("Z", zs, HX, HZ)]
    if sel and sel not in pos:
        order.reverse()
    for typ, sup, comm, stab in order:
        if _valid(sup, comm, stab, W):
            return {"type": typ, "support": sup}
    return {"type": order[0][0], "support": order[0][1]}
