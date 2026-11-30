"""Pure CNF encoder for clifford_cnot_synth (exact CNOT synthesis over GF(2)).

Model: T = min(budget, n^2) steps (Gauss-Jordan never needs more than n^2 CNOTs,
so the cap is equisatisfiable).  Step t has a one-hot target p[t], a one-hot
control q[t], an "active" flag (no-ops only at the end) and s[t][j] = bit j of
the control row.  M[t+1][i][j] = M[t][i][j] xor (p[t][i] & s[t][j]), M[0] = I,
M[T] = target.

Pruning.  Every extra clause is satisfied by the lexicographically least
minimum-length solution (gates ordered by key (target, control)):
  * trace normal form: a gate b may not appear after an earlier gate a >= b if
    b commutes with a and with everything in between (F variables);
  * x ? x windows: reducible to 2 gates unless ? = reverse(x); the SWAP identity
    x y x = y x y keeps only the lexicographically smaller word;
  * implied facts: invertibility (non-zero rows/columns), lower bounds from
    non-identity rows/columns, and "at most r distinct targets/controls in r
    steps" counters at both ends of the circuit.
"""


def _at_most(xs, r, new, add):
    """Sinz sequential counter: at most r (>= 1) of the literals xs are true."""
    if r >= len(xs):
        return
    prev = None
    last = len(xs) - 1
    for i, x in enumerate(xs):
        if prev is not None:
            add([-x, -prev[r - 1]])
        if i == last:
            break
        cur = [new() for _ in range(r)]
        add([-x, cur[0]])
        if prev is not None:
            for k in range(r):
                add([-prev[k], cur[k]])
                if k:
                    add([-x, -prev[k - 1], cur[k]])
        prev = cur


def encode(instance):
    n = int(instance.get("n_qubits") or 0)
    B = int(instance.get("budget", 0))
    if B < 0:
        return 1, [[1], [-1]], {"n": n, "T": 0}
    if n <= 0:
        return 1, [[1]], {"n": 0, "T": 0}
    tgt = instance["target"]
    tb = [[int(tgt[i][j]) & 1 for j in range(n)] for i in range(n)]
    T = min(B, n * n)
    R = range(n)
    nn = n * n
    base = (T + 1) * nn            # M[t][i][j] occupy 1..base
    W = 1 + 3 * n                  # per step: active, targ[n], ctrl[n], srow[n]
    fbase = base + T * W
    use_nf = T * n ** 3 <= 3000000
    nv = [fbase + (max(T - 1, 0) * nn if use_nf else 0)]
    cl = []
    add = cl.append

    def new():
        nv[0] += 1
        return nv[0]

    def M(t, i, j):
        return 1 + t * nn + i * n + j

    def A(t):
        return base + t * W + 1

    def P(t, i):                   # qubit i is the target at step t
        return base + t * W + 2 + i

    def Q(t, i):                   # qubit i is the control at step t
        return base + t * W + 2 + n + i

    def F(t, c, g):                # gate (c, g) is forbidden at step t
        return fbase + (t - 1) * nn + c * n + g + 1

    # ---- boundary conditions ------------------------------------------------
    for i in R:
        for j in R:
            add([M(0, i, j) if i == j else -M(0, i, j)])
            add([M(T, i, j) if tb[i][j] else -M(T, i, j)])

    # ---- transition relation ------------------------------------------------
    for t in range(T):
        a = A(t)
        ps = [P(t, i) for i in R]
        qs = [Q(t, i) for i in R]
        ss = [base + t * W + 2 + 2 * n + j for j in R]
        add([-a] + ps)
        add([-a] + qs)
        add([-a] + ss)             # control row is non-zero (invertibility)
        if t + 1 < T:
            add([-A(t + 1), a])    # no-ops only at the end
        for i in R:
            add([-ps[i], a])
            add([-qs[i], a])
            add([-ss[i], a])
            add([-ps[i], -qs[i]])
            for k in range(i + 1, n):
                add([-ps[i], -ps[k]])
                add([-qs[i], -qs[k]])
        for k in R:
            p, q = ps[k], qs[k]
            for j in R:
                s, m, m2 = ss[j], M(t, k, j), M(t + 1, k, j)
                add([-q, -s, m])
                add([-q, s, -m])
                add([p, -m2, m])
                add([p, m2, -m])
                add([s, -m2, m])
                add([s, m2, -m])
                add([-p, -s, -m2, -m])
                add([-p, -s, m2, m])
        if t >= 1:                 # intermediate matrices are invertible
            for i in R:
                add([M(t, i, j) for j in R])
                add([M(t, j, i) for j in R])

    # ---- lexicographic trace normal form ------------------------------------
    if use_nf:
        for t in range(T - 1):
            for g2 in R:
                for c2 in R:
                    if c2 == g2:
                        continue
                    f1 = F(t + 1, c2, g2)
                    for g1 in range(g2 + 1, n):
                        if g1 != c2:
                            add([-P(t, g1), Q(t, g2), f1])
                    for c1 in range(c2, n):
                        if c1 != g2:
                            add([-P(t, g2), -Q(t, c1), f1])
                    if t >= 1:
                        add([-F(t, c2, g2), Q(t, g2), P(t, c2), f1])
                    add([-f1, -P(t + 1, g2), -Q(t + 1, c2)])

    # ---- x ? x windows --------------------------------------------------------
    for t in range(T - 2):
        for c in R:
            for g in R:
                if c == g:
                    continue
                w = [-P(t, g), -Q(t, c), -P(t + 2, g), -Q(t + 2, c)]
                if g > c:
                    add(w)
                else:
                    add(w + [P(t + 1, c)])
                    add(w + [Q(t + 1, g)])

    # ---- lower bounds from non-identity rows / columns ----------------------
    rows = [i for i in R if any(tb[i][j] != (1 if i == j else 0) for j in R)]
    cols = [j for j in R if any(tb[i][j] != (1 if i == j else 0) for i in R)]
    for t in range(min(T, max(len(rows), len(cols)))):
        add([A(t)])
    if T > 0:
        for i in rows:
            add([P(t, i) for t in range(T)])
        for j in cols:
            add([Q(t, j) for t in range(T)])

    # ---- suffix: rows still to be fixed <= remaining steps ------------------
    prev = None
    for t in range(T - 1, max(0, T - n), -1):
        U = [new() for _ in R]     # U[i]: row i is targeted at some step >= t
        for i in R:
            add([-P(t, i), U[i]])
            if prev:
                add([-prev[i], U[i]])
            for j in R:
                m = M(t, i, j)
                add([m if tb[i][j] else -m, U[i]])
        _at_most(U, T - t, new, add)
        prev = U

    # ---- prefix: non-identity rows / columns <= elapsed steps ---------------
    pv = pc = None
    for t in range(1, min(n, T)):
        V = [new() for _ in R]     # V[i]: row i targeted at some step < t
        C = [new() for _ in R]     # C[j]: qubit j used as control at a step < t
        for i in R:
            add([-P(t - 1, i), V[i]])
            add([-Q(t - 1, i), C[i]])
            if pv:
                add([-pv[i], V[i]])
                add([-pc[i], C[i]])
        for i in R:
            for j in R:
                d = M(t, i, j) if i != j else -M(t, i, j)
                add([-d, V[i]])
                add([-d, C[j]])
        _at_most(V, t, new, add)
        _at_most(C, t, new, add)
        pv, pc = V, C

    return nv[0], cl, {"n": n, "T": T}


def decode(model_lits, instance, meta):
    n = int(meta.get("n", 0))
    T = int(meta.get("T", 0))
    pos = set(l for l in model_lits if l > 0)
    base = (T + 1) * n * n
    W = 1 + 3 * n
    gates = []
    for t in range(T):
        o = base + t * W + 2
        g = [i for i in range(n) if (o + i) in pos]
        c = [i for i in range(n) if (o + n + i) in pos]
        if g and c and c[0] != g[0]:
            gates.append([c[0], g[0]])
    return {"gates": gates}
