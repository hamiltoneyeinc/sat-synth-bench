"""SAT encoder for reversible Clifford CNOT exact synthesis (clifford_cnot_synth).

Time-expanded encoding: M[t] is the matrix after t steps, M[0]=I, M[T]=target.
Each step has a one-hot control C[t], a one-hot target G[t], an activity flag and
channelled pair variables P[t][ctrl][targ]; V[t][j] is the control row, so
M[t+1][i][j] = M[t][i][j] xor (G[t][i] and V[t][j]).  T is clamped to the length of
a simulated-and-verified Gauss-Jordan circuit (for target or, reversed, for its
inverse; always <= n*n), which is a valid upper bound on the optimum.  A singular
target is unreachable, so it gets T = 0 (M[0]=I then contradicts M[0]=target).

Symmetry breaking keeps the witness of minimum length and, among those, the
lexicographically smallest key sequence (key = (target, control)); no-ops go last.
Necessary properties of that single witness which are asserted:
  * commutation normal form: a later gate with key <= an earlier gate's key must be
    blocked by a non-commuting gate in between (equal keys would cancel);
  * two equal gates g..g need >= 2 non-commuting gates in between or g reversed
    (g,h,g with a single blocker h that is not g reversed equals two gates);
  * g,h,g with h = g reversed is a SWAP: only its lex-smaller decomposition is kept;
  * no three consecutive gates {a->b, b->c, a->c} (in any order they equal 2 gates);
  * no non-empty prefix equals identity and no proper prefix reaches the target.
Implied constraints (true for every valid circuit): rows/columns never zero; rows
that differ from I (or from target) must have been (must still be) targeted and
columns of M[t] (of M[t]*target^-1) that differ from I need a past (future) control,
with matching cardinality bounds near both ends; the first max(#non-identity rows,
#non-identity columns) steps are active.
"""
from itertools import permutations, product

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


def _upper_bound(n, tgt):
    """Length of a Gauss-Jordan CNOT circuit for tgt, verified by simulation."""
    A = [sum(tgt[i][j] << j for j in range(n)) for i in range(n)]
    ops = []
    for col in range(n):
        if not (A[col] >> col) & 1:
            p = next((r for r in range(col + 1, n) if (A[r] >> col) & 1), None)
            if p is None:
                return None
            A[col] ^= A[p]
            ops.append((p, col))
        for r in range(n):
            if r != col and (A[r] >> col) & 1:
                A[r] ^= A[col]
                ops.append((col, r))
    B = [1 << i for i in range(n)]
    for ctrl, targ in reversed(ops):
        B[targ] ^= B[ctrl]
    ok = all(((B[i] >> j) & 1) == tgt[i][j] for i in range(n) for j in range(n))
    return len(ops) if ok else None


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
    inv = _inverse(n, tgt)
    ub = _upper_bound(n, tgt)
    if inv is None and ub is None:
        T = 0  # singular target: the boundary units below are contradictory
    else:
        ubs = [ub, _upper_bound(n, inv) if inv is not None else None]
        T = min([budget, n * n] + [u for u in ubs if u is not None])
    meta["T"] = T
    R = range(n)
    cnt = [0]

    def nw():
        cnt[0] += 1
        return cnt[0]

    C = [[nw() for _ in R] for _ in range(T)]  # decode relies on C, G coming first
    G = [[nw() for _ in R] for _ in range(T)]
    ACT = [nw() for _ in range(T)]
    V = [[nw() for _ in R] for _ in range(T)]
    M = [[[nw() for _ in R] for _ in R] for _ in range(T + 1)]
    P = [[[nw() if i != k else 0 for k in R] for i in R] for _ in range(T)]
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

    # gate selection, pair channelling and transition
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
            add([-c[i]] + [P[t][i][k] for k in R if k != i])
            add([-g[i]] + [P[t][k][i] for k in R if k != i])
            for k in range(i + 1, n):
                add([-c[i], -c[k]])
                add([-g[i], -g[k]])
            for k in R:
                if k != i:
                    add([-P[t][i][k], c[i]])
                    add([-P[t][i][k], g[k]])
                    add([-c[i], -g[k], P[t][i][k]])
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

    # every non-identity row is targeted, every non-identity column is a control;
    # distinct rows / columns need distinct steps, so that many steps are active
    if T > 0:
        nr = nc = 0
        for i in R:
            if any(tgt[i][j] != (i == j) for j in R):
                add([G[t][i] for t in range(T)])
                nr += 1
            if any(tgt[j][i] != (j == i) for j in R):
                add([C[t][i] for t in range(T)])
                nc += 1
        for t in range(min(T, max(nr, nc))):
            add([ACT[t]])

    # commutation (lexicographic trace) normal form and repeated-gate rule
    for s in range(1, T):
        qn = q2n = swn = 0  # (>=1 blocker), (>=2 blockers), (reversed gate) in [t+1, s-1]
        for t in range(s - 1, max(-1, s - 1 - W), -1):
            na, nb, q, e, sw = nw(), nw(), nw(), nw(), nw()
            rep = [l for l in (q2n, swn) if l]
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
                add([-e, -C[t][x], -C[s][x]] + rep)  # equal gates at t and s
                for y in range(x):  # target(t) > target(s) needs a blocker
                    add([-G[t][x], -G[s][y], q])
                for y in range(x + 1):  # same target, control(t) >= control(s)
                    add([-e, -C[t][x], -C[s][y], q])
            add([-q, na, nb] + ([qn] if qn else []))
            add([-na, q])
            add([-nb, q])
            add([-sw, na] + ([swn] if swn else []))
            add([-sw, nb] + ([swn] if swn else []))
            q2 = 0
            if qn:
                add([-qn, q])
                q2 = nw()
                add([-q2, qn])
                add([-q2, na, nb] + ([q2n] if q2n else []))
            qn, q2n, swn = q, q2, sw

    gates = [(i, k) for i in R for k in R if i != k]  # (control, target)
    if 6 * n ** 3 * T <= 600000:
        # adjacent commuting gates need strictly increasing keys (binary form)
        bad = [(p, r) for p in gates for r in gates
               if (p[1], p[0]) >= (r[1], r[0]) and p[1] != r[0] and p[0] != r[1]]
        for t in range(T - 1):
            for p, r in bad:
                add([-P[t][p[0]][p[1]], -P[t + 1][r[0]][r[1]]])
        # {x->y, y->z, x->z} on three consecutive steps reduces to two gates
        tri = [pm for x, y, z in permutations(R, 3)
               for pm in permutations(((x, y), (y, z), (x, z)))]
        for t in range(T - 2):
            for p, r, u in tri:
                add([-P[t][p[0]][p[1]], -P[t + 1][r[0]][r[1]], -P[t + 2][u[0]][u[1]]])

    # g,h,g: only allowed as the lex-smallest SWAP decomposition
    for t in range(T - 2):
        for i, k in gates:
            add([-P[t][i][k], -P[t + 2][i][k]] + ([P[t + 1][k][i]] if i > k else []))

    # end side: rows of M[t] vs target, columns of M[t]*target^-1 vs identity
    lo = max(0, T - n + 1)
    RE, CE = {}, {}
    for t in range(T - 1, lo - 1, -1):
        RE[t] = [differs([-M[t][i][j] if tgt[i][j] else M[t][i][j] for j in R]) for i in R]
        CE[t] = [nw() for _ in R]
        add([-ACT[t]] + RE[t])  # a proper prefix never equals the target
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
        add([-ACT[t - 1]] + RS[t])  # a non-empty prefix never equals identity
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
        if cs and gs and cs[0] != gs[0]:
            gates.append([cs[0], gs[0]])
    return {"gates": gates}
