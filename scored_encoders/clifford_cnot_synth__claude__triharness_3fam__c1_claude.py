"""SAT encoder for clifford_cnot_synth (exact CNOT synthesis over GF(2)).

Encoding (T = min(budget, n^2); Gauss-Jordan never needs more than n^2 row additions):
  * one-hot control / target per step via ladder (order) variables, no-ops only at the end
  * state M[s] (n x n bits), M[0] = I, M[T] = target, r[s][j] = bit j of the control row
    M[s+1][i][j] = M[s][i][j] xor (targ[s][i] and r[s][j])   (all prime implicates)
Sound redundant constraints; all hold for the lexicographically smallest (gate key =
(targ, ctrl)) solution among the shortest ones:
  * lexicographic normal form of the commutation trace (window W): if gate j commutes with
    gates i..j-1 then key(j) > key(i)  (else swap -> lex smaller, or cancel -> shorter)
  * no 3-window {(a,b),(b,c),(a,c)} (equals a 2-gate circuit), SWAP triple canonical form
  * invertibility: no zero row / column, control row non-zero
  * admissible counting bounds: rows differing from the target need distinct future
    targets; rows / columns differing from identity need distinct past targets / controls.
"""
from itertools import permutations

W = 3  # look-back window of the normal-form symmetry breaking


def encode(instance):
    n = int(instance.get("n_qubits", 0))
    budget = int(instance.get("budget", 0))
    meta = {"n": n, "T": 0}
    if budget < 0:
        return 1, [[1], [-1]], meta
    if n <= 0:
        return 1, [[1]], meta
    A = [[int(x) & 1 for x in row] for row in instance.get("target", [])]
    if len(A) != n or any(len(row) != n for row in A):
        return 1, [[1], [-1]], meta
    T = min(budget, n * n)
    meta["T"] = T
    rng = range(n)
    nv = [2 * n * T]
    cls = []
    add = cls.append

    def new():
        nv[0] += 1
        return nv[0]

    C = [[s * 2 * n + q + 1 for q in rng] for s in range(T)]      # control one-hot
    G = [[s * 2 * n + n + q + 1 for q in rng] for s in range(T)]  # target one-hot
    act = [new() for _ in range(T)]
    M = [[[new() for _ in rng] for _ in rng] for _ in range(T + 1)]
    R = [[new() for _ in rng] for _ in range(T)]

    def ladder(X, top):
        # L[q] <-> OR(X[0..q]), L[-1] is `top`; also gives at-most-one over X
        L = [X[0]]
        if len(X) == 1:
            add([-X[0], top])
            add([-top, X[0]])
        for q in range(1, len(X)):
            v = top if q == len(X) - 1 else new()
            add([-X[q], v])
            add([-L[q - 1], v])
            add([-v, L[q - 1], X[q]])
            add([-X[q], -L[q - 1]])
            L.append(v)
        return L

    def orl(P, X):
        out = []
        for p, x in zip(P, X):
            v = new()
            add([-p, v])
            add([-x, v])
            add([-v, p, x])
            out.append(v)
        return out

    def amk(xs, k):
        # at most k of xs (sequential counter)
        if k >= len(xs):
            return
        if k <= 0:
            for x in xs:
                add([-x])
            return
        prev = []
        for idx, x in enumerate(xs):
            if len(prev) == k:
                add([-x, -prev[k - 1]])
            if idx == len(xs) - 1:
                break
            cur = []
            for j in range(min(k, idx + 1)):
                v = new()
                if j < len(prev):
                    add([-prev[j], v])
                if j == 0:
                    add([-x, v])
                else:
                    add([-x, -prev[j - 1], v])
                cur.append(v)
            prev = cur

    # boundary conditions
    for i in rng:
        for j in rng:
            add([M[0][i][j] if i == j else -M[0][i][j]])
            add([M[T][i][j] if A[i][j] else -M[T][i][j]])

    # steps
    LC, LT = [], []
    for s in range(T):
        a = act[s]
        if s + 1 < T:
            add([-act[s + 1], a])
        LC.append(ladder(C[s], a))
        LT.append(ladder(G[s], a))
        add([-a] + R[s])
        for q in rng:
            add([-C[s][q], -G[s][q]])
            add([a, -R[s][q]])
        for i in rng:
            ti, ci = G[s][i], C[s][i]
            for j in rng:
                x, y, r = M[s][i][j], M[s + 1][i][j], R[s][j]
                add([ti, y, -x])
                add([ti, -y, x])
                add([r, y, -x])
                add([r, -y, x])
                add([-ti, -r, y, x])
                add([-ti, -r, -y, -x])
                add([-ci, -r, x])
                add([-ci, r, -x])
        if s >= 1:
            for i in rng:
                add([M[s][i][j] for j in rng])
                add([M[s][j][i] for j in rng])

    # lexicographic normal form of the commutation trace
    for j in range(1, T):
        fprev = 0
        for i in range(j - 1, max(-1, j - W - 1), -1):
            e1, e2, F, FS = new(), new(), new(), new()
            for q in rng:
                add([-e1, -G[j][q], C[i][q]])        # e1 only if ctrl_i == targ_j
                add([-e2, -C[j][q], G[i][q]])        # e2 only if targ_i == ctrl_j
                add([-F, -G[i][q], -G[j][q], FS])    # same target
                add([-FS, -C[i][q], -LC[j][q]])      # then need ctrl_j > ctrl_i
                if q:
                    add([-F, -G[i][q], -LT[j][q - 1]])  # need targ_j >= targ_i
            cl = [F, e1, e2, -act[j]]
            if fprev:
                cl.append(-fprev)
            add(cl)
            fprev = F

    # three-gate windows: reducible triples and SWAP canonical form
    def key(g):
        return (g[1], g[0])

    def com(g, h):
        return g[1] != h[0] and h[1] != g[0]

    def needed(p):
        g1, g2, g3 = p
        if com(g1, g2) and key(g1) >= key(g2):
            return False
        if com(g2, g3) and key(g2) >= key(g3):
            return False
        if W >= 2 and com(g3, g2) and com(g3, g1) and key(g3) <= key(g1):
            return False
        return True

    if T >= 3:
        pats = []
        if n * (n - 1) * (n - 2) * 6 * (T - 2) <= 400000:
            for a in rng:
                for b in rng:
                    for c in rng:
                        if a != b and b != c and a != c:
                            for p in permutations(((a, b), (b, c), (a, c))):
                                if needed(p):
                                    pats.append(p)
        for a in rng:
            for b in range(a + 1, n):
                pats.append(((a, b), (b, a), (a, b)))
        for s in range(T - 2):
            for g1, g2, g3 in pats:
                add([-C[s][g1[0]], -G[s][g1[1]], -C[s + 1][g2[0]], -G[s + 1][g2[1]],
                     -C[s + 2][g3[0]], -G[s + 2][g3[1]]])

    if T:
        # rows / columns of the target that differ from identity must be touched
        for i in rng:
            if any(A[i][j] != (i == j) for j in rng):
                add([G[s][i] for s in range(T)])
            if any(A[j][i] != (i == j) for j in rng):
                add([C[s][i] for s in range(T)])
        # past bounds: #rows != identity <= s, #cols != identity <= s
        pt, pc = G[0], C[0]
        for s in range(2, min(T, n - 1) + 1):
            pt = orl(pt, G[s - 1])
            pc = orl(pc, C[s - 1])
            for i in rng:
                for j in rng:
                    lit = M[s][i][j] if i == j else -M[s][i][j]
                    add([lit, pt[i]])
                    add([lit, pc[j]])
            amk(pt, s)
            amk(pc, s)
        # future bound: #rows != target rows <= remaining steps
        ft = G[T - 1]
        for s in range(T - 2, max(0, T - n + 1) - 1, -1):
            ft = orl(ft, G[s])
            for i in rng:
                for j in rng:
                    add([M[s][i][j] if A[i][j] else -M[s][i][j], ft[i]])
            amk(ft, T - s)

    return nv[0], cls, meta


def decode(model_lits, instance, meta):
    n = int(meta.get("n", 0))
    T = int(meta.get("T", 0))
    pos = set(l for l in model_lits if l > 0)
    gates = []
    for s in range(T):
        base = s * 2 * n
        c = [q for q in range(n) if base + q + 1 in pos]
        t = [q for q in range(n) if base + n + q + 1 in pos]
        if c and t:
            gates.append([c[0], t[0]])
    return {"gates": gates}
