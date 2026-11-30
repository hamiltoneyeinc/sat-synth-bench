"""SAT encoder for synth_css_dist (CSS code minimum distance <= max_weight).

Each side (X, plus Z unless rowspace(HX) == rowspace(HZ)) has its own qubit variables v:
  * parity: v is orthogonal to every (weight-reduced) opposite-type check;
  * weight: at most W ones (truncated totalizer; v != 0 follows from nontriviality);
  * nontrivial: p_i = <v, L_i> for a basis L_i of opposite-type logicals; given the
    parity constraints, v lies outside the same-type rowspace iff some p_i is true;
  * a gate variable selects the side and forces the other side to all-zero.
Sound symmetry breaking: among the nontrivial same-type logicals of minimum weight take
the one with the smallest integer mask.  For every same-type stabilizer h, v^h is again a
nontrivial logical, hence |v&h| <= |h|/2, and on equality v is 0 at the top bit of h.
Only negative clauses are added for this, so the all-zero unused side is never blocked.
"""
from itertools import combinations

_pc = int.bit_count if hasattr(int, "bit_count") else (lambda v: bin(v).count("1"))


def _key(t):
    return _pc(t), t


def _bits(m):
    out = []
    while m:
        b = m & -m
        out.append(b.bit_length() - 1)
        m ^= b
    return out


def _mask(qs, n):
    m = 0
    for q in qs:
        if 0 <= int(q) < n:
            m ^= 1 << int(q)
    return m


def _rows(instance, key, n):
    return [m for m in dict.fromkeys(_mask(r, n) for r in (instance.get(key) or [])) if m]


def _insert(basis, r):
    """Insert r into a fully reduced GF(2) basis; return the reduced remainder."""
    for e in basis:
        if r >> e[0] & 1:
            r ^= e[1]
    if r:
        pb = r.bit_length() - 1
        for e in basis:
            if e[1] >> pb & 1:
                e[1] ^= r
        basis.append([pb, r])
    return r


def _basis(rows):
    basis = []
    for r in rows:
        _insert(basis, r)
    return basis


def _logicals(HA, HB, n):
    """Basis of ker(HA) modulo rowspace(HB)."""
    a, b = _basis(HA), _basis(HB)
    piv, out = set(e[0] for e in a), []
    for f in range(n):
        if f not in piv:
            v = 1 << f
            for pb, br in a:
                if br >> f & 1:
                    v |= 1 << pb
            if _insert(b, v):
                out.append(v)
    return out


def _shrink(vecs, extra=()):
    """Greedy weight reduction by elementary row operations (span mod extra is kept)."""
    vecs, extra = [v for v in vecs if v], list(extra)
    m, tot = len(vecs), len(vecs) + len(extra)
    for _ in range(6 if m * tot <= 1500000 else 0):
        changed = False
        for i in range(m):
            w = _pc(vecs[i])
            for j in range(tot):
                if j != i:
                    t = vecs[i] ^ (vecs[j] if j < m else extra[j - m])
                    if _pc(t) < w:
                        vecs[i], w, changed = t, _pc(t), True
        if not changed:
            break
    return [v for v in dict.fromkeys(vecs) if v]


def _stabs(rows):
    """Low-weight rowspace elements: the generators plus overlapping pair products."""
    base = sorted(dict.fromkeys(rows), key=_key)
    seen, ext = set(base), []
    small = [h for h in base if _pc(h) <= 8][:400]
    for i, a in enumerate(small):
        for j in range(i):
            t = a ^ small[j]
            if a & small[j] and _pc(t) <= 8 and t not in seen:
                seen.add(t)
                ext.append(t)
    return sorted(base + sorted(ext, key=_key)[:6 * len(base) + 50], key=_key)


def _order(n, rows):
    """Breadth-first qubit order over the check hypergraph (locality for aux circuits)."""
    adj = [0] * n
    for r in rows:
        for q in _bits(r):
            adj[q] |= r
    seen, order = 0, []
    for s in range(n):
        if not seen >> s & 1:
            seen |= 1 << s
            queue = [s]
            for u in queue:
                fresh = adj[u] & ~seen
                seen |= fresh
                queue.extend(_bits(fresh))
            order += queue
    return order


def encode(instance):
    n = int(instance.get("n", 0))
    W = int(instance.get("max_weight", 0))
    bad = (1, [[1], [-1]], {"n": max(n, 0), "sides": []})
    if n <= 0 or W < 1:
        return bad
    HX, HZ = _rows(instance, "HX", n), _rows(instance, "HZ", n)
    SX, SZ = _shrink(HX), _shrink(HZ)
    TX, TZ = _stabs(HX + SX), _stabs(HZ + SZ)
    LZ = _shrink(_logicals(HX, HZ, n), TZ)  # Z-type logicals witness nontrivial X operators
    LX = _shrink(_logicals(HZ, HX, n), TX)  # X-type logicals witness nontrivial Z operators
    if not LZ and not LX:
        return bad
    same = sorted(e[1] for e in _basis(HX)) == sorted(e[1] for e in _basis(HZ))
    order = _order(n, SX + SZ)
    full = (1 << n) - 1
    X, Z = [0] * n, [0] * n
    for i, q in enumerate(order):
        X[q], Z[q] = 2 + i, 2 + n + i
    cnt = [n + 1 if same else 2 * n + 1]  # variable 1 is the side-selecting gate
    cls, cache = [], {}
    add = cls.append

    def new():
        cnt[0] += 1
        return cnt[0]

    def pair(a, b):  # cached Tseitin variable t <-> a xor b
        key = (a, b) if a < b else (b, a)
        t = cache.get(key)
        if t is None:
            t = cache[key] = new()
            add([-a, -b, -t])
            add([a, b, -t])
            add([a, -b, t])
            add([-a, b, t])
        return t

    def xor(lits, out=False):
        """out=False: enforce XOR(lits) == 0.  out=True: return a literal equal to XOR(lits)."""
        lits, lim = list(lits), 1 if out else 4
        while len(lits) > lim:
            e = 2 * min(len(lits) // 2, len(lits) - lim)
            lits = [pair(lits[i], lits[i + 1]) for i in range(0, e, 2)] + lits[e:]
        if out:
            return lits[0]
        for b in range(1 << len(lits)):
            if _pc(b) & 1:
                add([-v if b >> i & 1 else v for i, v in enumerate(lits)])

    def total(arr, root):
        """Totalizer, outputs truncated at W; forbids more than W true literals in arr."""
        if len(arr) == 1:
            return arr
        mid = len(arr) // 2
        L, R = total(arr[:mid], False), total(arr[mid:], False)
        out = [] if root else [new() for _ in range(min(len(L) + len(R), W))]
        for i in range(len(L) + 1):
            for j in range(0 if i else 1, min(len(R), W + 1 - i) + 1):
                if root and i + j <= W:
                    continue
                c = [-L[i - 1]] * (i > 0) + [-R[j - 1]] * (j > 0)
                if i + j <= W:
                    c.append(out[i + j - 1])
                add(c)
        return out

    def side(V, checks, stabs, logs, gate):
        fixed = 0  # qubits that are 0 in the canonical representative
        for r in checks:
            if _pc(r) == 1:
                fixed |= r
        for h in stabs:
            if _pc(h) <= 2:
                fixed |= 1 << (h.bit_length() - 1)
        live = full & ~fixed

        def lits(r):
            return [V[q] for q in order if r >> q & 1]

        for q in order:
            if fixed >> q & 1:
                add([-V[q]])
            elif gate:
                add([-V[q], gate])
        for r in dict.fromkeys(c & live for c in checks):
            xor(lits(r))
        if W < _pc(live):
            total(lits(live), True)
        cap = len(cls) + 80 * n + 2000
        for h in stabs:  # sorted by weight
            s = _pc(h)
            if s > 10 or len(cls) > cap:
                break
            m, top = s // 2, h.bit_length() - 1
            a = 0 if (s & 1 or not live >> top & 1) else V[top]
            rest = [V[q] for q in _bits((h if s & 1 else h ^ (1 << top)) & live)]
            if a and m <= W:  # |v&h| == |h|/2 implies v[top] == 0
                for c in combinations(rest, m - 1):
                    add([-a] + [-v for v in c])
            if m + 1 <= W:  # |v&h| <= floor(|h|/2)
                for c in combinations(rest, m + 1):
                    add([-v for v in c])
        outs = [xor(lits(l), True) for l in dict.fromkeys(l & live for l in logs) if l]
        goal = ([-gate] if gate else []) + list(dict.fromkeys(outs))
        if goal:
            add(goal)
        else:
            add([V[0]])
            add([-V[0]])

    side(X, SZ + [t for t in TZ if _pc(t) <= 4][:4 * n], TX, LZ, 0 if same else 1)
    if not same:
        side(Z, SX + [t for t in TX if _pc(t) <= 4][:4 * n], TZ, LX, -1)

    # Reverse the numbering so the gate and qubit variables get the highest indices.
    nv = cnt[0]
    cls = [[nv + 1 - l if l > 0 else -(nv + 1 + l) for l in c] for c in cls]
    sides = [["X", [nv + 1 - v for v in X]]]
    if not same:
        sides.append(["Z", [nv + 1 - v for v in Z]])
    return nv, cls, {"n": n, "sides": sides}


def decode(model_lits, instance, meta):
    n = int(instance.get("n", meta.get("n", 0)))
    W = int(instance.get("max_weight", n))
    pos = set(l for l in model_lits if l > 0)
    H = {"X": _rows(instance, "HX", n), "Z": _rows(instance, "HZ", n)}
    best = {"type": "X", "support": []}
    for typ, V in meta.get("sides", []):
        sup = [q for q in range(n) if V[q] in pos]
        if not sup:
            continue
        if not best["support"]:
            best = {"type": typ, "support": sup}
        v = _mask(sup, n)
        if len(sup) > W or any(_pc(v & r) & 1 for r in H["Z" if typ == "X" else "X"]):
            continue
        if _insert(_basis(H[typ]), v):
            return {"type": typ, "support": sup}
    return best
