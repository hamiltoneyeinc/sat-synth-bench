"""SAT encoder for clifford_cnot_synth (CNOT exact synthesis over GF(2)).

Base model: T = min(budget, n^2) time steps (Gauss-Jordan needs < n^2 row additions, so the cap
is sound).  Each step is a no-op or one CNOT with one-hot control C[t] and target G[t]; no-ops
are pushed to the end.  Two channelled state views are kept, both fixed at both ends:
  view 0: M_t        (row[targ] ^= row[ctrl]),            M_0 = I, M_T = target
  view 1: (M_t^-1)^T (row[ctrl] ^= row[targ], dual view), I -> (target^-1)^T
Redundant clauses true in every solution: no zero row/column, and since each step changes one
row per view, #rows differing from I at time t <= t and #rows differing from the goal <= T - t.
Symmetry breaking keeps the shortest solution that is lexicographically least among shortest
ones, with gate key (ctrl, targ).  That word satisfies:
  F1 trace normal form: if gate t commutes with gates s..t-1 then key(s) < key(t)
  F2 X,Y,X needs Y = reverse(X) and ctrl(X) < targ(X) (otherwise shorter or lex-smaller)
  F3 a contiguous triple {[a,b],[b,c],[a,c]} in any order equals two gates, so it is forbidden
  F5 while a gate is still applied the state is not the target, and afterwards it is not I
"""

WINDOW = 14  # look-back distance of the trace normal form (any value >= 2 is sound)


def _inv_transpose(m, n):
    """Transpose of the GF(2) inverse of m, or None if m is singular (result is verified)."""
    a = [sum(m[r][j] << j for j in range(n)) | (1 << (n + r)) for r in range(n)]
    for col in range(n):
        p = -1
        for r in range(col, n):
            if (a[r] >> col) & 1:
                p = r
                break
        if p < 0:
            return None
        a[col], a[p] = a[p], a[col]
        for r in range(n):
            if r != col and (a[r] >> col) & 1:
                a[r] ^= a[col]
    inv = [x >> n for x in a]
    for r in range(n):
        acc = 0
        for k in range(n):
            if m[r][k]:
                acc ^= inv[k]
        if acc != (1 << r):
            return None
    return [[(inv[j] >> r) & 1 for j in range(n)] for r in range(n)]


def encode(instance):
    n = int(instance.get("n_qubits", len(instance.get("target") or [])) or 0)
    b = instance.get("budget")
    budget = -1 if b is None else int(b)
    meta = {"n": max(n, 0), "T": 0, "c0": 0, "g0": 0}
    if budget < 0:
        return 1, [[1], [-1]], meta
    if n <= 0:
        return 1, [[1]], meta
    tm = instance["target"]
    tg = [[int(tm[r][j]) & 1 for j in range(n)] for r in range(n)]
    ident = [[int(r == j) for j in range(n)] for r in range(n)]
    T = min(budget, n * n)
    W = max(2, WINDOW)
    cnt = [0]
    cl = []

    def block(k):
        a = cnt[0] + 1
        cnt[0] += k
        return list(range(a, a + k))

    def amk(xs, k):  # Sinz sequential counter: at most k of xs
        if k >= len(xs):
            return
        prev = None
        for i, x in enumerate(xs):
            if prev is not None:
                cl.append([-x, -prev[k - 1]])
            if i == len(xs) - 1:
                break
            cur = block(k)
            cl.append([-x, cur[0]])
            if prev is not None:
                for j in range(k):
                    cl.append([-prev[j], cur[j]])
                    if j:
                        cl.append([-x, -prev[j - 1], cur[j]])
            prev = cur

    def diff_bound(Xt, ref, k):  # at most k rows of Xt differ from ref
        ds = block(n)
        for r in range(n):
            for j in range(n):
                cl.append([ds[r], Xt[r][j] if ref[r][j] else -Xt[r][j]])
        amk(ds, k)

    Z = block(T)  # Z[t]: step t is a no-op
    refs = [tg]
    nt = _inv_transpose(tg, n)
    if nt is not None:
        refs.append(nt)
    views = []
    for ref in refs:
        X = [[block(n) for _ in range(n)] for _ in range(T + 1)]
        S = [block(n) for _ in range(T)]
        views.append((X, S))
        for r in range(n):
            for j in range(n):
                cl.append([X[0][r][j] if r == j else -X[0][r][j]])
                cl.append([X[T][r][j] if ref[r][j] else -X[T][r][j]])
        for t in range(1, T):  # invertibility: no zero row / column
            for i in range(n):
                cl.append([X[t][i][j] for j in range(n)])
                cl.append([X[t][j][i] for j in range(n)])
        for t in range(T):  # F5
            cl.append([Z[t]] + [(-X[t][r][j] if ref[r][j] else X[t][r][j])
                                for r in range(n) for j in range(n)])
            cl.append([Z[t]] + [(-X[t + 1][r][j] if r == j else X[t + 1][r][j])
                                for r in range(n) for j in range(n)])
        for t in range(1, min(T, n - 1) + 1):
            diff_bound(X[t], ident, t)
        for t in range(max(0, T - n + 1), T):
            diff_bound(X[t], ref, T - t)

    P = [block(n) for _ in range(T)]  # P[t][a]: ctrl_t > a
    Q = [block(n) for _ in range(T)]  # Q[t][b]: targ_t >= b
    E = {}
    for t in range(T):
        for s in range(max(0, t - W), t):
            E[s, t] = block(5)  # cc, tt, tc, ct, blocked
    C = [block(n) for _ in range(T)]
    G = [block(n) for _ in range(T)]
    meta = {"n": n, "T": T, "c0": C[0][0] if T else 0, "g0": G[0][0] if T else 0}

    for t in range(T):
        c, g, z = C[t], G[t], Z[t]
        for grp in (c + [z], g + [z]):  # exactly one of (choices, no-op)
            cl.append(grp)
            for i in range(n + 1):
                for k in range(i):
                    cl.append([-grp[k], -grp[i]])
        if t + 1 < T:
            cl.append([-z, Z[t + 1]])
        for q in range(n):
            cl.append([-c[q], -g[q]])
            cl.append([-g[q], Q[t][q]])
            if q:
                cl.append([-c[q], P[t][q - 1]])
                cl.append([-P[t][q], P[t][q - 1]])
                cl.append([-Q[t][q], Q[t][q - 1]])
        for vi, (X, S) in enumerate(views):
            src, dst = (c, g) if vi == 0 else (g, c)
            A, B, s = X[t], X[t + 1], S[t]
            for q in range(n):
                cl.append([-z, -s[q]])
                for j in range(n):
                    a, bb = A[q][j], B[q][j]
                    cl.append([-src[q], -s[j], a])  # s = source row
                    cl.append([-src[q], s[j], -a])
                    cl.append([dst[q], -a, bb])  # (a xor bb) <-> dst[q] & s[j]
                    cl.append([dst[q], a, -bb])
                    cl.append([s[j], -a, bb])
                    cl.append([s[j], a, -bb])
                    cl.append([-dst[q], -s[j], a, bb])
                    cl.append([-dst[q], -s[j], -a, -bb])

    for t in range(T):  # F1: lexicographic trace normal form
        prev = 0
        for s in range(t - 1, max(0, t - W) - 1, -1):
            cc, tt, tc, ct, bl = E[s, t]
            for q in range(n):
                cl.append([-C[s][q], -C[t][q], cc])
                if t - s <= 2:
                    cl.append([-G[s][q], -G[t][q], tt])
                cl.append([-G[s][q], -C[t][q], tc])
                cl.append([-tc, -G[s][q], C[t][q]])
                cl.append([-C[s][q], -G[t][q], ct])
                cl.append([-ct, -C[s][q], G[t][q]])
                cl.append([bl, -cc, -Q[s][q], -G[t][q]])
                if q < n - 1:
                    cl.append([bl, -P[s][q], -C[t][q]])
            cl.append([-bl, tc, ct] + ([prev] if prev else []))
            prev = bl

    for s in range(T - 2):  # F2 and F3 on three consecutive steps
        a1, b1, c1, d1, _ = E[s, s + 1]
        a2, b2, c2, d2, _ = E[s, s + 2]
        a3, b3, c3, d3, _ = E[s + 1, s + 2]
        cl.append([-c1, -a2, -b3])
        cl.append([-a1, -c2, -b3])
        cl.append([-d1, -b2, -a3])
        cl.append([-b1, -d2, -a3])
        cl.append([-a1, -b2, -c3])
        cl.append([-b1, -a2, -d3])
        cl.append([-a2, -b2, c1])
        cl.append([-a2, -b2, d1])
        for q in range(n - 1):
            cl.append([-a2, -b2, -P[s][q], -G[s][q]])

    return cnt[0], cl, meta


def decode(model_lits, instance, meta):
    n = int(meta.get("n", 0))
    T = int(meta.get("T", 0))
    c0 = int(meta.get("c0", 0))
    g0 = int(meta.get("g0", 0))
    pos = set(l for l in model_lits if l > 0)
    gates = []
    for t in range(T):
        cq = next((q for q in range(n) if c0 + t * n + q in pos), -1)
        gq = next((q for q in range(n) if g0 + t * n + q in pos), -1)
        if cq >= 0 and gq >= 0 and cq != gq:
            gates.append([cq, gq])
    return {"gates": gates}
