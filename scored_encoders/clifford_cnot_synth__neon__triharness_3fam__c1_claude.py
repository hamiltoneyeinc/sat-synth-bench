"""SAT encoder for Reversible Clifford CNOT Exact Synthesis (clifford_cnot_synth).

Layered encoding: state matrices M_t (t = 0..T), one-hot control/target/gate
selectors per step plus an explicit no-op (no-ops pushed to the end).

Symmetry breaking is justified by one well-ordering argument: among all valid
length-T words (no-op = largest letter) take the one minimising
(number of real gates, lexicographic order).  Every forbidden pattern below can
be rewritten into an equivalent word that is strictly smaller in that order, so
the minimal word violates none of them (aux vars set to their least fixpoint):
  * no-op followed by a gate                               (swap -> lex smaller)
  * b u a, b >= a, a commutes with b and with all of u     (D: cancel / lex)
  * a u h v a, u,v commute with a, h not commuting, h != rev(a)   (F: 3 -> 2)
  * any ordering of {(a,b),(b,c),(a,c)}, last one after a commuting gap (F)
  * g rev(g) g with g > rev(g)                 (same SWAP, lex smaller variant)
Implied constraints (true for every valid word): nonzero rows/columns, and
"#rows differing from target <= steps left" / "#rows differing from I <= steps
done" (each CNOT changes exactly one row), via sequential counters.
"""


def encode(instance):
    tgt = instance.get("target") or []
    n = int(instance.get("n_qubits", len(tgt)) or 0)
    budget = int(instance.get("budget", 0) or 0)
    meta = {"n": n, "T": 0, "cb": [], "gb": []}
    if budget < 0:
        return 1, [[1], [-1]], meta
    if n <= 0:
        return 1, [[1]], meta
    # Gauss-Jordan needs at most n*n row additions for any invertible matrix,
    # so a larger budget never changes the answer.
    T = min(budget, n * n)
    meta["T"] = T
    tb = [[int(tgt[r][j]) & 1 for j in range(n)] for r in range(n)]
    idm = [[1 if r == j else 0 for j in range(n)] for r in range(n)]

    cl = []
    add = cl.append
    cnt = [(T + 1) * n * n]

    def new(k):
        b = cnt[0]
        cnt[0] += k
        return list(range(b + 1, b + k + 1))

    def M(t, r, j):
        return 1 + (t * n + r) * n + j

    def amk(E, k):
        # Sinz sequential counter: sum(E) <= k, with 1 <= k < len(E)
        prev = None
        for e in E[:-1]:
            cur = new(k)
            add([-e, cur[0]])
            if prev is not None:
                for j in range(k):
                    add([-prev[j], cur[j]])
                    if j:
                        add([-e, -prev[j - 1], cur[j]])
                add([-e, -prev[k - 1]])
            prev = cur
        add([-E[-1], -prev[k - 1]])

    gates = [(a, b) for a in range(n) for b in range(n) if a != b]
    m = len(gates)
    gid = {g: i for i, g in enumerate(gates)}

    def com(p, q):
        # row[p1] ^= row[p0] commutes with row[q1] ^= row[q0]
        return p[1] != q[0] and q[1] != p[0]

    # up[a]: gates h >= a (incl. a itself) commuting with a
    up = [[h for h in range(a, m) if com(gates[a], gates[h])] for a in range(m)]
    rev = [gid[(b, a)] for (a, b) in gates]
    # (p, q, r): gates p,q adjacent make a following r length-reducible
    tri = []
    for a in range(n):
        for b in range(n):
            for c in range(n):
                if a != b and b != c and a != c:
                    trio = [gid[(a, b)], gid[(b, c)], gid[(a, c)]]
                    for i in range(3):
                        for j in range(3):
                            if i == j:
                                continue
                            p, q = trio[i], trio[j]
                            if p > q and com(gates[p], gates[q]):
                                continue  # already excluded by the D rule
                            tri.append((p, q, trio[3 - i - j]))

    Xs, Gs = [], []
    Dp = Sp = Fp = None
    nopp = 0
    cb, gb = [], []
    for t in range(T):
        C, G, SEL, X = new(n), new(n), new(n), new(m)
        nop = new(1)[0]
        cb.append(C[0])
        gb.append(G[0])
        # --- gate selection -------------------------------------------------
        add([nop] + C)
        add([nop] + G)
        add([nop] + X)
        add([nop] + SEL)  # selected control row is nonzero
        if nopp:
            add([-nopp, nop])  # no-ops only at the end
        for a in range(n):
            add([-nop, -C[a]])
            add([-nop, -G[a]])
            add([-C[a], -G[a]])
            add([-nop, -SEL[a]])
            for b in range(a + 1, n):
                add([-C[a], -C[b]])
                add([-G[a], -G[b]])
        for i, (a, b) in enumerate(gates):
            add([-X[i], C[a]])
            add([-X[i], G[b]])
            add([-C[a], -G[b], X[i]])
        # --- transition M_t -> M_{t+1} --------------------------------------
        for j in range(n):
            s = SEL[j]  # bit j of the selected control row
            for r in range(n):
                p, q = M(t, r, j), M(t + 1, r, j)
                add([-C[r], -p, s])
                add([-C[r], p, -s])
                add([G[r], -p, q])
                add([G[r], p, -q])
                add([s, -p, q])
                add([s, p, -q])
                add([-G[r], -s, p, q])
                add([-G[r], -s, -p, -q])
        # --- symmetry breaking ----------------------------------------------
        if t >= 1:
            for a in range(m):
                add([-Dp[a], -X[a]])
                add([-Fp[a], -X[a]])
        if t >= 2:
            X2, X1 = Xs[t - 2], Xs[t - 1]
            for a in range(m):
                if a > rev[a]:
                    add([-X2[a], -X1[rev[a]], -X[a]])
        if t < T - 1:
            D, S, F = new(m), new(m), new(m)
            for a, (ca, ta) in enumerate(gates):
                for h in up[a]:
                    add([-X[h], D[a]])
                add([-X[a], S[a]])
                if t >= 1:
                    nc = [G[ca], C[ta]]  # "gate at t does not commute with a"
                    add([-Dp[a], D[a]] + nc)
                    add([-Sp[a], S[a]] + nc)
                    add([-Fp[a], F[a]] + nc)
                    add([-Sp[a], -G[ca], X[rev[a]], F[a]])
                    add([-Sp[a], -C[ta], X[rev[a]], F[a]])
            if t >= 1:
                X1 = Xs[t - 1]
                for p, q, r in tri:
                    add([-X1[p], -X[q], F[r]])
            Dp, Sp, Fp = D, S, F
        Xs.append(X)
        Gs.append(G)
        nopp = nop

    # --- boundary conditions ------------------------------------------------
    for r in range(n):
        for j in range(n):
            v = M(0, r, j)
            add([v if r == j else -v])
            v = M(T, r, j)
            add([v if tb[r][j] else -v])

    # --- implied constraints on intermediate states ---------------------------
    for t in range(1, T):
        for i in range(n):
            add([M(t, i, j) for j in range(n)])
            add([M(t, j, i) for j in range(n)])
        for k, ref, steps in ((T - t, tb, range(t, T)), (t, idm, range(t))):
            if 1 <= k < n:
                E = new(n)
                for r in range(n):
                    for j in range(n):
                        v = M(t, r, j)
                        add([v if ref[r][j] else -v, E[r]])
                    add([-E[r]] + [Gs[s][r] for s in steps])
                amk(E, k)

    meta["cb"] = cb
    meta["gb"] = gb
    return cnt[0], cl, meta


def decode(model_lits, instance, meta):
    pos = set(l for l in model_lits if l > 0)
    n = int(meta.get("n", 0))
    out = []
    for cb, gb in zip(meta.get("cb", []), meta.get("gb", [])):
        c = [a for a in range(n) if cb + a in pos]
        g = [a for a in range(n) if gb + a in pos]
        if c and g and c[0] != g[0]:
            out.append([c[0], g[0]])
    return {"gates": out}
