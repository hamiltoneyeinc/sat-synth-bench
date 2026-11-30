"""SAT encoder for clifford_cnot_synth (exact CNOT synthesis over GF(2)).

T = min(budget, n^2) steps (Gauss-Jordan needs < n^2 row additions); no-ops only at the end.
Variable 1 is the constant TRUE; constants are folded away when clauses are added.
Core: order-encoded one-hot control / target per step, state M[s] (M[0]=I, M[T]=target),
  M[s+1][i][j] = M[s][i][j] xor (targ[s][i] and r[s][j]),  r[s] = control row (before = after).
Redundant constraints.  Valid for every solution: invertibility (no zero row / column, non-zero
control row), row i equals its identity (target) row unless targeted before (later), column j
is e_j unless j was a control before, counting bounds on distinct targets / controls, a row or
column equal to identity is used 0 or >= 2 times, lower bound on the number of gates.
Valid for the lexicographically smallest (gate key = (targ, ctrl)) shortest solution, hence
jointly sound: full commutation normal form (a gate may not follow a commuting suffix that
starts with a gate of key >= its own), no A?A window except the canonical SWAP form, no window
{(a,b),(b,c),(a,c)} (equals two gates), first gate minimal under target automorphisms.
"""
from itertools import permutations


def encode(instance):
    n = int(instance.get("n_qubits", 0))
    budget = int(instance.get("budget", 0))
    meta = {"ctrl": [], "targ": []}
    if budget < 0:
        return 1, [[1], [-1]], meta
    if n <= 0:
        return 1, [[1]], meta
    A = [[int(x) & 1 for x in row] for row in (instance.get("target") or [])]
    if len(A) != n or any(len(row) != n for row in A):
        return 1, [[1], [-1]], meta
    T = min(budget, n * n)
    rng = range(n)
    nv = [1]
    cls = [[1]]

    def new():
        nv[0] += 1
        return nv[0]

    def add(lits):
        out = []
        for l in lits:
            if l == 1 or -l in out:
                return
            if l != -1 and l not in out:
                out.append(l)
        cls.append(out or [-1])

    def both(a, b):
        if a == -1 or b == -1:
            return -1
        if a == 1:
            return b
        if b == 1:
            return a
        v = new()
        add([-v, a])
        add([-v, b])
        add([v, -a, -b])
        return v

    def pre(xs):
        # p[k] <-> OR(xs[:k])
        p = [-1]
        for x in xs:
            p.append(-both(-p[-1], -x))
        return p

    def amk(xs, k):
        # at most k of xs (sequential counter), k >= 1
        if k >= len(xs):
            return
        prev = []
        for i, x in enumerate(xs):
            if len(prev) == k:
                add([-x, -prev[k - 1]])
            if i == len(xs) - 1:
                break
            cur = [new() for _ in range(min(k, i + 1))]
            for j, v in enumerate(cur):
                if j < len(prev):
                    add([-prev[j], v])
                add([-x, -prev[j - 1], v] if j else [-x, v])
            prev = cur

    def choice(a):
        # ge[k] <-> chosen index >= k ; exactly one falling edge when a is true
        ge = [a] + [new() for _ in range(n - 1)] + [-1]
        sel = []
        for k in rng:
            add([ge[k], -ge[k + 1]])
            sel.append(both(ge[k], -ge[k + 1]))
        return sel, ge

    eye = [[1 if i == j else -1 for j in rng] for i in rng]
    fin = [[1 if A[i][j] else -1 for j in rng] for i in rng]
    if T == 0:
        for i in rng:
            for j in rng:
                add([eye[i][j] * fin[i][j]])
        return nv[0], cls, meta
    chr_ = [fin[i] != eye[i] for i in rng]
    chc = [any(fin[i][j] != eye[i][j] for i in rng) for j in rng]
    lower = max(sum(chr_), sum(chc))  # distinct targets / controls needed

    act, C, G, CG, TG = [], [], [], [], []
    for s in range(T):
        a = 1 if s < lower else new()
        if s:
            add([-a, act[-1]])
        act.append(a)
        c, cge = choice(a)
        g, tge = choice(a)
        for q in rng:
            add([-c[q], -g[q]])
        C.append(c)
        G.append(g)
        CG.append(cge)
        TG.append(tge)
    meta = {"ctrl": C, "targ": G}

    # states; the first gate never changes the diagonal
    M = [eye]
    for s in range(1, T):
        M.append([[1 if s == 1 and i == j else new() for j in rng] for i in rng])
    M.append(fin)
    for s in range(1, T):
        for i in rng:
            add(M[s][i])
            add([M[s][j][i] for j in rng])

    # transitions
    for s in range(T):
        a, X, Y = act[s], M[s], M[s + 1]
        R = C[s] if s == 0 else [new() for _ in rng]
        add([-a] + R)
        for j in rng:
            add([a, -R[j]])
        for i in rng:
            ti, ci = G[s][i], C[s][i]
            for j in rng:
                x, y, r = X[i][j], Y[i][j], R[j]
                for cl in ([ti, -x, y], [ti, x, -y], [r, -x, y], [r, x, -y],
                           [-ti, -r, x, y], [-ti, -r, -x, -y],
                           [-ci, -x, r], [-ci, x, -r], [-ci, -y, r], [-ci, y, -r]):
                    add(cl)

    # commutation normal form (blocked-gate flags) and A?A windows
    blk = {}
    for s in range(T):
        c, g, cge, tge = C[s], G[s], CG[s], TG[s]
        fol = {}
        for d in rng:
            for q in rng:
                if q == d:
                    continue
                if s:
                    add([-blk[q, d], -c[q], -g[d]])
                if s + 1 < T:
                    f = fol[q, d] = new()
                    add([-g[d], -cge[q], f])              # same target, ctrl >= q
                    add([-tge[d + 1], g[q], c[d], f])     # larger target, commutes
                    if s:
                        add([-blk[q, d], g[q], c[d], f])  # still blocked if commuting
                if s >= 2:
                    guard = [-C[s - 2][q], -G[s - 2][d], -c[q], -g[d]]
                    if d < q:   # only the canonical SWAP form survives
                        add(guard + [C[s - 1][d]])
                        add(guard + [G[s - 1][q]])
                    else:
                        add(guard)
        blk = fol

    # three-gate windows {(a,b),(b,e),(a,e)}: always equal to a two-gate circuit
    if T >= 3 and 6 * n * (n - 1) * (n - 2) * (T - 2) <= 400000:
        def key(h):
            return (h[1], h[0])

        def com(h1, h2):
            return h1[1] != h2[0] and h2[1] != h1[0]

        pats = []
        for a, b, e in permutations(rng, 3):
            for p in permutations(((a, b), (b, e), (a, e))):
                g1, g2, g3 = p
                if com(g1, g2) and key(g1) >= key(g2):
                    continue    # already excluded by the normal form
                if com(g2, g3) and key(g2) >= key(g3):
                    continue
                if com(g3, g2) and com(g3, g1) and key(g3) <= key(g1):
                    continue
                pats.append(p)
        for s in range(T - 2):
            for p in pats:
                add([-l for k, (q, d) in enumerate(p)
                     for l in (C[s + k][q], G[s + k][d])])

    # first gate minimal under automorphisms of the target (qubit relabelings)
    perms = [[n - 1 - q for q in rng]]
    for i in rng:
        for j in range(i + 1, n):
            p = list(rng)
            p[i], p[j] = j, i
            perms.append(p)
    perms += [[(q + k) % n for q in rng] for k in range(1, n)]
    for p in perms:
        if all(A[p[r]][p[q]] == A[r][q] for r in rng for q in rng):
            for t in rng:
                if p[t] < t:
                    add([-G[0][t]])
                elif p[t] == t:
                    for q in rng:
                        if p[q] < q:
                            add([-G[0][t], -C[0][q]])

    # touched-row / touched-column reasoning and counting bounds
    PT, FT, PC = [], [], []
    for i in rng:
        tg = [G[s][i] for s in range(T)]
        cg = [C[s][i] for s in range(T)]
        pt, ft, pc = pre(tg), pre(tg[::-1])[::-1], pre(cg)
        fc = None
        if chr_[i]:
            add([pt[T]])
            add([ft[0]])
        if chc[i]:
            add([pc[T]])
        else:
            fc = pre(cg[::-1])[::-1]
        for s in range(T):
            if chr_[i]:
                if s:
                    add([pt[s], ft[s]])
            else:       # a single targeting would change the row for good
                add([-tg[s], pt[s], ft[s + 1]])
            if fc is not None:  # a single control use changes the column for good
                add([-cg[s], pc[s], fc[s + 1]])
        for s in range(1, T):
            for j in rng:
                m = M[s][i][j]
                add([pt[s], m if i == j else -m])
                add([ft[s], m if A[i][j] else -m])
                m = M[s][j][i]
                add([pc[s], m if i == j else -m])
        PT.append(pt)
        FT.append(ft)
        PC.append(pc)
    for s in range(2, min(T, n - 1) + 1):
        if s < T:
            amk([p[s] for p in PT], s)
        amk([p[s] for p in PC], s)
    for s in range(max(0, T - n + 1), T - 1):
        amk([f[s] for f in FT], T - s)

    return nv[0], cls, meta


def decode(model_lits, instance, meta):
    pos = {l for l in model_lits if l > 0}
    pos.add(1)

    def tv(l):
        return l in pos if l > 0 else -l not in pos

    gates = []
    for cs, gs in zip(meta.get("ctrl", []), meta.get("targ", [])):
        c = [q for q, l in enumerate(cs) if tv(l)]
        t = [q for q, l in enumerate(gs) if tv(l)]
        if not c or not t:
            break
        gates.append([c[0], t[0]])
    return {"gates": gates}
