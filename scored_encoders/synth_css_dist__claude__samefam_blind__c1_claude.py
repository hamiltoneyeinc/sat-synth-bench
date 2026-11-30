"""Sound SAT encoder for synth_css_dist (CSS code minimum-distance decision).

Encoding (two independent halves joined by a single clause):
  X half: x in {0,1}^n, HZ x = 0 (XOR constraints), wt(x) <= W (totalizer),
          q_i <-> <x, L_i> for a basis L_1..L_k of ker(HX)/rowspace(HZ).
  Z half: the same with the roles of HX and HZ swapped.
  Final clause: OR(q_i of X half) OR OR(q_i of Z half).
For x in ker(HZ): x not in rowspace(HX) <=> <x, L_i> = 1 for some i, because
rowspace(HX) = ker(HX)^perp and ker(HX) = span(L_i) + rowspace(HZ).

Symmetry breaking (sound): let x* be the lexicographically smallest among the
minimum-weight nontrivial logicals of a type. For every nonzero stabilizer s of
the same type, x*+s is again a nontrivial logical, so wt(x*+s) >= wt(x*), i.e.
|x* & s| <= |s|/2, and on equality x* <lex x*+s, i.e. x*[min(s)] = 0. These
conditions are emitted as clauses for low-weight stabilizers (rows and sums of
overlapping row pairs). The all-zero vector satisfies them too, so the half
that carries no witness remains satisfiable.

All preprocessing is polynomial-time GF(2) linear algebra (kernel bases and
greedy row-weight reduction, which preserves row spaces and logical cosets).
"""
from itertools import combinations

_wt = getattr(int, "bit_count", None) or (lambda m: bin(m).count("1"))


def _masks(rows, n):
    out = []
    for r in rows:
        m = 0
        for i in r:
            if 0 <= i < n:
                m ^= 1 << i
        out.append(m)
    return out


def _bits(m):
    out = []
    while m:
        b = m & -m
        out.append(b.bit_length() - 1)
        m ^= b
    return out


def _reduce(v, piv):
    while v:
        p = piv.get(v.bit_length() - 1)
        if p is None:
            return v
        v ^= p
    return 0


def _insert(v, piv):
    v = _reduce(v, piv)
    if v:
        piv[v.bit_length() - 1] = v


def _kernel(H, n):
    """Basis of {v : H v = 0 over GF(2)} as bitmasks."""
    m = len(H)
    low = (1 << m) - 1
    piv, ker = {}, []
    for j in range(n):
        v = 1 << (m + j)
        for i, r in enumerate(H):
            if (r >> j) & 1:
                v |= 1 << i
        while v & low:
            b = (v & low) & -(v & low)
            p = piv.get(b)
            if p is None:
                piv[b] = v
                break
            v ^= p
        else:
            ker.append(v >> m)
    return ker


def _logicals(Hc, Hs, n):
    """Vectors of ker(Hc) forming a basis of ker(Hc) modulo rowspace(Hs)."""
    piv = {}
    for r in Hs:
        _insert(r, piv)
    out = []
    for v in _kernel(Hc, n):
        r = _reduce(v, piv)
        if r:
            piv[r.bit_length() - 1] = r
            out.append(v)
    return out


def _lighten(L, S):
    """Greedy weight reduction: L[i] ^= s for s in S or another L[j].
    Preserves span(L) + span(S) and the cosets of L modulo span(S)."""
    L = list(L)
    for _ in range(60):
        changed = False
        for i in range(len(L)):
            cur = L[i]
            wc = _wt(cur)
            for s in S + L[:i] + L[i + 1:]:
                t = cur ^ s
                wt_t = _wt(t)
                if wt_t < wc:
                    cur, wc, changed = t, wt_t, True
            L[i] = cur
        if not changed:
            break
    return L


def _rows(H):
    H = list(dict.fromkeys(r for r in H if r))
    return list(dict.fromkeys(r for r in _lighten(H, []) if r))


def _stabs(S):
    """Low-weight nonzero elements of rowspace(S) used for symmetry breaking."""
    cand = {}
    for s in S:
        if _wt(s) <= 10:
            cand[s] = 1
    if len(S) <= 1500:
        for a, b in combinations(S, 2):
            if a & b:
                t = a ^ b
                if t and _wt(t) <= 8:
                    cand[t] = 1
    return sorted(cand, key=lambda s: (_wt(s), s))


def encode(instance):
    n = int(instance.get("n", 0) or 0)
    W = int(instance.get("max_weight", 0) or 0)
    meta = {"n": n, "qx": [], "qz": []}
    triv = (1, [[1], [-1]], meta)
    if n <= 0 or W < 1:
        return triv
    HX = _masks(instance.get("HX") or [], n)
    HZ = _masks(instance.get("HZ") or [], n)
    DZ = _logicals(HX, HZ, n)  # Z-type logical reps, detect X logicals
    DX = _logicals(HZ, HX, n)  # X-type logical reps, detect Z logicals
    if not DZ and not DX:      # k == 0: no nontrivial logical exists
        return triv
    W = min(W, n)
    HXl, HZl = _rows(HX), _rows(HZ)
    cl = []
    nv = [2 * n]

    def new():
        nv[0] += 1
        return nv[0]

    def xor_direct(vs):  # XOR(vs) == 0: forbid every odd assignment
        k = len(vs)
        for bits in range(1 << k):
            if _wt(bits) & 1:
                cl.append([-v if (bits >> j) & 1 else v
                           for j, v in enumerate(vs)])

    def xor(vs):  # XOR(vs) == 0 with chain splitting
        vs = list(vs)
        while len(vs) > 5:
            t = new()
            xor_direct(vs[:3] + [t])
            vs = [t] + vs[3:]
        xor_direct(vs)

    def tot(vs, lo, hi, top):  # one-directional totalizer, at most W
        if hi - lo == 1:
            return [vs[lo]]
        mid = (lo + hi) // 2
        a = tot(vs, lo, mid, False)
        b = tot(vs, mid, hi, False)
        r = [] if top else [new() for _ in range(min(len(a) + len(b), W))]
        for i in range(len(a) + 1):
            for j in range(len(b) + 1):
                s = i + j
                if s < 1 or s > W + 1 or (top and s <= W):
                    continue
                c = [-a[i - 1]] if i else []
                if j:
                    c.append(-b[j - 1])
                if s <= W:
                    c.append(r[s - 1])
                cl.append(c)
        return r

    def sym(var, stabs):  # coset-minimality + lexicographic tie-break
        cnt = 0
        for s in stabs:
            if cnt > 20000:
                break
            lits = [-var[i] for i in _bits(s)]
            m, odd = divmod(len(lits), 2)
            add = []
            if odd:
                if m + 1 <= W:
                    add = [list(c) for c in combinations(lits, m + 1)]
            else:
                if m <= W:
                    add = [[lits[0]] + list(c)
                           for c in combinations(lits[1:], m - 1)]
                if m + 1 <= W:
                    add += [list(c) for c in combinations(lits[1:], m + 1)]
            cl.extend(add)
            cnt += len(add)

    def side(off, checks, stab_rows, dets):
        var = [off + i + 1 for i in range(n)]
        for r in checks:
            xor([var[i] for i in _bits(r)])
        qs = []
        for L in dets:
            q = new()
            xor([var[i] for i in _bits(L)] + [q])
            qs.append(q)
        if W < n:
            tot(var, 0, n, True)
        sym(var, _stabs(stab_rows))
        return qs

    qx = side(0, HZl, HXl, _lighten(DZ, HZl))
    qz = side(n, HXl, HZl, _lighten(DX, HXl))
    cl.append(qx + qz)
    meta["qx"], meta["qz"] = qx, qz
    return nv[0], cl, meta


def decode(model_lits, instance, meta):
    n = int(instance.get("n", 0) or 0)
    W = int(instance.get("max_weight", 0) or 0)
    pos = set(l for l in model_lits if l > 0)
    HX = _masks(instance.get("HX") or [], n)
    HZ = _masks(instance.get("HZ") or [], n)
    vecs = []
    for typ, off, com, stab in (("X", 0, HZ, HX), ("Z", n, HX, HZ)):
        v = 0
        for i in range(n):
            if off + i + 1 in pos:
                v |= 1 << i
        vecs.append(v)
        if v and _wt(v) <= W and all(_wt(v & r) % 2 == 0 for r in com):
            piv = {}
            for r in stab:
                _insert(r, piv)
            if _reduce(v, piv):  # not in the stabilizer row space
                return {"type": typ, "support": _bits(v)}
    t = 0 if any(q in pos for q in (meta or {}).get("qx", [])) else 1
    return {"type": "XZ"[t], "support": _bits(vecs[t])}
