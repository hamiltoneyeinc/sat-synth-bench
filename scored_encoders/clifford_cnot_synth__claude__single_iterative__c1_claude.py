"""SAT encoder for reversible Clifford CNOT exact synthesis (clifford_cnot_synth).

Time-expanded encoding: M[t] is the matrix after t steps, M[0]=I, M[T]=target.
Each step holds a one-hot control C[t], one-hot target G[t] and an activity flag;
V[t][j] is the control row, so M[t+1][i][j] = M[t][i][j] xor (G[t][i] and V[t][j]).
T is clamped to n*n (Gauss-Jordan realises any invertible matrix in <= n*n CNOTs).

Symmetry breaking keeps the witness that has minimum length and, among those, the
lexicographically smallest key sequence (key = (target, control)); no-ops go last:
  * commutation normal form: a later gate with key <= an earlier gate's key must be
    blocked by a non-commuting gate in between (equal keys would cancel);
  * g,h,g is forbidden unless it is the lex-smallest SWAP (otherwise 3 gates -> <=2).
Implied constraints (true for every valid circuit): rows/columns never zero; rows
that differ from I (or from target) must have been (must still be) targeted and
columns of M[t] (of M[t]*target^-1) that differ from I need a past (future) control,
with matching cardinality bounds near both ends of the circuit.
"""
from itertools import product

W = 12  # look-back window of the commutation normal form


def _inverse(n, tgt):
    rows = [sum(tgt[i][j] << j for j in range(n)) | (1 << (n + i)) for i in range(n)]
    for col in range(n):
        p = next((r for r in range(col, n) if (rows[r] >> col) & 1), None)
        if p is None:
            return None
        rows[col], rows[p] = rows[p], rows[col]
        for r in range(n):
            if r != col and (rows[r] >> col) & 1:
                rows[r] ^= rows[col]
    return [[(rows[i] >> (n + j)) & 1 for j in range(n)] for i in range(n)]


def encode(instance):
    raw = instance.get("target") or []
    n = int(instance.get("n_qubits", len(raw)))
    budget = int(instance.get("budget", 0))
    meta = {"n": max(n, 0), "T": 0}
    if budget < 0 or (n > 0 and (len(raw) != n or any(len(r) != n for r in raw))):
        return 1, [[1], [-1]], meta
    if n <= 0:
        return 1, [[1]], meta
    tgt = [[int(x) & 1 for x in r] for r in raw]
    T = min(budget, n * n)
    meta["T"] = T
    R = range(n)
    cnt = [0]

    def nw():
        cnt[0] += 1
        return cnt[0]

    C = [[nw() for _ in R] for _ in range(T)]
    G = [[nw() for _ in R] for _ in range(T)]
    ACT = [nw() for _ in range(T)]
    V = [[nw() for _ in R] for _ in range(T)]
    M = [[[nw() for _ in R] for _ in R] for _ in range(T + 1)]
    cl = []
    add = cl.append

    def differs(lits):  # d <-> OR(lits)
        d = nw()
        for l in lits:
            add([-l, d])
        add([-d] + lits)
        return d

    def amk(xs, k):  # at most k of xs (sequential counter)
        if k >= len(xs):
            return
        if k <= 0:
            for x in xs:
                add([-x])
            return
        prev = None
        for idx, x in enumerate(xs):
            if idx == len(xs) - 1:
                add([-x, -prev[k - 1]])
                break
            cur = [nw() for _ in range(k)]
            add([-x, cur[0]])
            if prev:
                for j in range(k):
                    add([-prev[j], cur[j]])
                    if j:
                        add([-x, -prev[j - 1], cur[j]])
                add([-x, -prev[k - 1]])
            prev = cur

    # boundary conditions
    for i in R:
        for j in R:
            add([M[0][i][j] if i == j else -M[0][i][j]])
            add([M[T][i][j] if tgt[i][j] else -M[T][i][j]])

    # gate selection and transition
    for t in range(T):
        c, g, a, v, X0, X1 = C[t], G[t], ACT[t], V[t], M[t], M[t + 1]
        add([-a] + c)
        add([-a] + g)
        add([-a] + v)
        if t + 1 < T:
            add([-ACT[t + 1], a])
        for i in R:
            add([-c[i], a])
            add([-g[i], a])
            add([-c[i], -g[i]])
            for k in range(i + 1, n):
                add([-c[i], -c[k]])
                add([-g[i], -g[k]])
        for j in R:
            add([a, -v[j]])
            for i in R:
                x, y = X0[i][j], X1[i][j]
                add([-c[i], -x, v[j]])
                add([-c[i], x, -v[j]])
                add([g[i], -x, y])
                add([g[i], x, -y])
                add([v[j], -x, y])
                add([v[j], x, -y])
                add([-g[i], -v[j], x, y])
                add([-g[i], -v[j], -x, -y])

    # invertibility consequences: no zero row / column
    for t in range(1, T):
        for i in R:
            add(list(M[t][i]))
            add([M[t][k][i] for k in R])

    # every non-identity row is targeted, every non-identity column is a control
    if T > 0:
        for i in R:
            if any(tgt[i][j] != (i == j) for j in R):
                add([G[t][i] for t in range(T)])
            if any(tgt[j][i] != (j == i) for j in R):
                add([C[t][i] for t in range(T)])

    # commutation (lexicographic trace) normal form
    for s in range(1, T):
        qn = 0
        for t in range(s - 1, max(-1, s - 1 - W), -1):
            na, nb, q, e = nw(), nw(), nw(), nw()
            add([-na, ACT[s]])
            add([-nb, ACT[s]])
            for x in R:
                # na <-> target(t) == control(s) ; nb <-> control(t) == target(s)
                add([-G[t][x], -C[s][x], na])
                add([-na, -G[t][x], C[s][x]])
                add([-na, -C[s][x], G[t][x]])
                add([-C[t][x], -G[s][x], nb])
                add([-nb, -C[t][x], G[s][x]])
                add([-nb, -G[s][x], C[t][x]])
                add([-G[t][x], -G[s][x], e])  # same target
                for y in range(x):  # target(t) > target(s) needs a blocker
                    add([-G[t][x], -G[s][y], q])
                for y in range(x + 1):  # same target, control(t) >= control(s)
                    add([-e, -C[t][x], -C[s][y], q])
            add([-q, na, nb] + ([qn] if qn else []))
            add([-na, q])
            add([-nb, q])
            if qn:
                add([-qn, q])
            qn = q

    # g,h,g: only allowed as the lex-smallest SWAP decomposition
    for t in range(T - 2):
        for a in R:
            for b in R:
                if a == b:
                    continue
                base = [-C[t][a], -G[t][b], -C[t + 2][a], -G[t + 2][b]]
                if a < b:
                    add(base)
                else:
                    add(base + [C[t + 1][b]])
                    add(base + [G[t + 1][a]])

    # end side: rows of M[t] vs target, columns of M[t]*target^-1 vs identity
    inv = _inverse(n, tgt)
    lo = max(0, T - n + 1)
    RE, CE = {}, {}
    for t in range(T - 1, lo - 1, -1):
        RE[t] = [differs([-M[t][i][j] if tgt[i][j] else M[t][i][j] for j in R]) for i in R]
        CE[t] = [nw() for _ in R]
        for j in R:
            add([-RE[t][j], G[t][j]] + ([RE[t + 1][j]] if t + 1 < T else []))
            add([-CE[t][j], C[t][j]] + ([CE[t + 1][j]] if t + 1 < T else []))
            if inv is None:
                continue
            sup = [k for k in R if inv[k][j]]
            if len(sup) > 7:
                continue
            for i in R:
                want = 1 if i == j else 0
                for bits in product((0, 1), repeat=len(sup)):
                    if sum(bits) % 2 != want:
                        add([CE[t][j]] + [-M[t][i][k] if b else M[t][i][k]
                                          for k, b in zip(sup, bits)])
        amk(RE[t], T - t)
        amk(CE[t], T - t)

    # start side: rows / columns of M[t] vs identity
    RS, CS = {}, {}
    for t in range(1, min(T, n - 1) + 1):
        RS[t] = [differs([-M[t][i][j] if i == j else M[t][i][j] for j in R]) for i in R]
        CS[t] = [differs([-M[t][i][j] if i == j else M[t][i][j] for i in R]) for j in R]
        for i in R:
            add([-RS[t][i], G[t - 1][i]] + ([RS[t - 1][i]] if t > 1 else []))
            add([-CS[t][i], C[t - 1][i]] + ([CS[t - 1][i]] if t > 1 else []))
        amk(RS[t], t)
        amk(CS[t], t)

    return cnt[0], cl, meta


def decode(model_lits, instance, meta):
    n = int(meta.get("n", 0))
    T = int(meta.get("T", 0))
    pos = set(l for l in model_lits if l > 0)
    gates = []
    for t in range(T):
        cs = [i for i in range(n) if (t * n + i + 1) in pos]
        gs = [i for i in range(n) if (T * n + t * n + i + 1) in pos]
        if cs and gs:
            gates.append([cs[0], gs[0]])
    return {"gates": gates}
