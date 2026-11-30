"""SAT encoder for synth_css_dist (CSS code minimum distance decision), stdlib only.

Each operator type gets its own copy of the n qubit variables:
  * commutation: one XOR constraint per (weight-reduced) check row,
  * nontriviality: v is outside rowspace(S) iff L_j.v = 1 for some j, where the
    L_j are a basis of ker(S) modulo rowspace(C) (GF(2) elimination, poly-time),
  * weight: bidirectional truncated totalizer for sum(v) <= W,
  * sound symmetry breaking: the (weight, lex)-minimum nontrivial logical v
    satisfies |v & h| <= |h|/2 for every stabilizer h, and v[min h] = 0 on ties
    (otherwise v+h would be a smaller nontrivial logical). The zero vector also
    satisfies these clauses, so the unused copy can always be set to zero.
A selector picks the type and zeroes the other copy. If rowspace(HX) equals
rowspace(HZ), the X and Z problems coincide and only one copy is encoded.
"""
from itertools import chain, combinations


def _pc(x):
    return bin(x).count("1")


def _bits(m):
    return [i for i in range(m.bit_length()) if m >> i & 1]


def _mask(row, n):
    m = 0
    for i in row:
        if 0 <= i < n:
            m ^= 1 << i
    return m


def _add(piv, r):
    """Insert r into a fully reduced GF(2) basis {leading bit: row}; return reduced r."""
    for p, b in piv.items():
        if r >> p & 1:
            r ^= b
    if r:
        p = r.bit_length() - 1
        for q in piv:
            if piv[q] >> p & 1:
                piv[q] ^= r
        piv[p] = r
    return r


def _rref(rows):
    piv = {}
    for r in rows:
        _add(piv, r)
    return piv


def _logicals(HA, HB, n):
    """Basis (bitmasks) of ker(HA) modulo rowspace(HB)."""
    piv = _rref(HA)
    ker = []
    for f in range(n):
        if f not in piv:
            v = 1 << f
            for p, b in piv.items():
                if b >> f & 1:
                    v |= 1 << p
            ker.append(v)
    span = _rref(HB)
    return [r for r in (_add(span, v) for v in ker) if r]


def _shrink(L, H):
    """Greedy weight reduction of L by rows of H and other rows of L (span-preserving)."""
    L = list(L)
    for _ in range(30 if len(L) * (len(L) + len(H)) <= 100000 else 2):
        ch = False
        for j in range(len(L)):
            w = _pc(L[j])
            for h in H + L[:j] + L[j + 1:]:
                t = L[j] ^ h
                u = _pc(t)
                if u < w:
                    L[j], w, ch = t, u, True
        if not ch:
            break
    return [r for r in dict.fromkeys(L) if r]


def _order(n, rows):
    """BFS qubit order over the check hypergraph (locality for the totalizer)."""
    rows = [_bits(r) for r in rows]
    adj = [[] for _ in range(n)]
    for j, r in enumerate(rows):
        for i in r:
            adj[i].append(j)
    seen, used, out = [False] * n, [False] * len(rows), []
    for s in range(n):
        if seen[s]:
            continue
        seen[s] = True
        q = [s]
        for u in q:
            out.append(u)
            for j in adj[u]:
                if not used[j]:
                    used[j] = True
                    for w in rows[j]:
                        if not seen[w]:
                            seen[w] = True
                            q.append(w)
    return out


def _minimal(S, budget):
    """Qubit subsets that cannot all be set in the (weight, lex)-minimum logical."""
    rows, cand = set(S), set(S)
    for a, b in combinations(S, 2):
        if a & b and _pc(a ^ b) <= 8:
            cand.add(a ^ b)
    out = []
    for h in sorted(cand, key=lambda t: (t not in rows, _pc(t), t)):
        b = _bits(h)
        m = len(b)
        if m > 10 or len(out) >= budget:
            continue
        if m % 2:
            subs = combinations(b, m // 2 + 1)
        else:
            subs = chain(((b[0],) + c for c in combinations(b[1:], m // 2 - 1)),
                         combinations(b[1:], m // 2 + 1))
        out.extend(subs)
    return out


def encode(instance):
    n = int(instance.get("n", 0) or 0)
    W = int(instance.get("max_weight", 0) or 0)
    meta = {"parts": []}
    triv = (1, [[1], [-1]], meta)
    if n <= 0 or W < 1:
        return triv
    HX = _shrink([_mask(r, n) for r in instance.get("HX") or []], [])
    HZ = _shrink([_mask(r, n) for r in instance.get("HZ") or []], [])
    # (type, commutation checks C, stabilizers S, tests L = ker(S) / rowspace(C))
    parts = [("X", HZ, HX, _shrink(_logicals(HX, HZ, n), HZ)),
             ("Z", HX, HZ, _shrink(_logicals(HZ, HX, n), HX))]
    if sorted(_rref(HX).values()) == sorted(_rref(HZ).values()):
        parts = parts[:1]  # identical rowspaces: X and Z problems coincide
    parts = [p for p in parts if p[3]]
    if not parts:
        return triv  # k == 0: no nontrivial logical operators at all
    cl, cnt = [], [0]

    def new():
        cnt[0] += 1
        return cnt[0]

    def emit(vs):  # XOR(vs) == 0, direct encoding
        for a in range(1 << len(vs)):
            if _pc(a) & 1:
                cl.append([-v if a >> i & 1 else v for i, v in enumerate(vs)])

    def par(ls, keep):  # fold a XOR with Tseitin variables until <= keep literals
        while len(ls) > keep:
            t = new()
            emit(ls[:3] + [t])
            ls = ls[3:] + [t]
        return ls

    def tot(ls, top=False):  # bidirectional totalizer truncated at W, enforces <= W
        if len(ls) == 1:
            return ls
        h = len(ls) // 2
        A, B = tot(ls[:h]), tot(ls[h:])
        p, q = len(A), len(B)
        m = 0 if top else min(p + q, W)
        O = [new() for _ in range(m)]
        for a in range(p + 1):
            for b in range(q + 1):
                c = a + b
                f = ([-A[a - 1]] if a else []) + ([-B[b - 1]] if b else [])
                if 1 <= c <= m:
                    cl.append(f + [O[c - 1]])
                elif c == W + 1:
                    cl.append(f)
                if c < m:
                    cl.append(([A[a]] if a < p else []) + ([B[b]] if b < q else [])
                              + [-O[c]])
        return O

    order = _order(n, HX + HZ)
    xvars = [[new() for _ in range(n)] for _ in parts]
    sel = new() if len(parts) == 2 else 0
    for (typ, C, S, L), xs, sg in zip(parts, xvars, (1, -1)):
        for r in C:
            emit(par([xs[i] for i in order if r >> i & 1], 5))
        ps = [par([xs[i] for i in order if r >> i & 1], 1)[0] for r in L]
        for c in _minimal(S, 30 * n + 1000):
            cl.append([-xs[i] for i in c])
        if W < n:
            tot([xs[i] for i in order], True)
        if sel:
            cl.append([-sg * sel] + ps)
            cl.extend([sg * sel, -v] for v in xs)
        else:
            cl.append(ps)
        meta["parts"].append([typ, xs, [_bits(r) for r in L]])
    return cnt[0], cl, meta


def decode(model_lits, instance, meta):
    pos = set(l for l in model_lits if l > 0)
    fallback = None
    for typ, xs, Ls in meta["parts"]:
        sup = [i for i, v in enumerate(xs) if v in pos]
        ss = set(sup)
        if sup and any(len(ss.intersection(L)) & 1 for L in Ls):
            return {"type": typ, "support": sup}
        if sup and fallback is None:
            fallback = {"type": typ, "support": sup}
    return fallback or {"type": "X", "support": []}
