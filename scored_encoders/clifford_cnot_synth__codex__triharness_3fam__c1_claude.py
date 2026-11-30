"""SAT encoder for clifford_cnot_synth (exact CNOT synthesis over GF(2)).

Time-expanded encoding with T = min(budget, n^2) steps (Gauss-Jordan shows n^2
CNOTs always suffice for an invertible target).  Per step: one-hot control c,
one-hot target g, pair variables x[(ctrl, targ)] and an activity flag (no-op
steps are allowed and pushed to the end).

Rail M (complete encoding): M_0 = I, row[targ] ^= row[ctrl], M_T = target.
Rail V (implied, redundant): V_0 = target^T, row[ctrl] ^= row[targ], V_T = I.
  (CNOTs are involutions, so target * E_1 * ... * E_T = I; V is its transpose.)
Implied constraints: the selected source row is nonzero, every row/column of an
intermediate matrix is nonzero (invertibility), and admissible distance bounds:
rows of M_t still differing from the target must be future targets, rows of V_t
differing from I must be future controls, hence at most T - t of them (Sinz
counters); mirrored "past" bounds near t = 0.

Symmetry breaking (all satisfied by the lexicographically least circuit among
the shortest ones, gates ordered by (targ, ctrl)):
  * H[t][p]: gate p could be commuted leftwards in front of an earlier gate
    >= p (or cancel against an equal one); then p is forbidden at step t + 1.
    This is the lexicographic normal form of the commutation (trace) monoid.
  * p, y, p is reducible to <= 2 gates unless y = reverse(p); the two equal
    SWAP words p,rev,p / rev,p,rev are ordered lexicographically.
"""
from itertools import combinations


def encode(instance):
    n = int(instance["n_qubits"])
    T = int(instance["budget"])
    meta = {"c": [], "g": []}
    if T < 0:
        return 1, [[1], [-1]], meta
    if n <= 0:
        return 1, [[1]], meta
    A = [[int(v) & 1 for v in row] for row in instance["target"]]
    T = min(T, n * n) if n > 1 else 0
    R = range(n)
    I = [[int(i == j) for j in R] for i in R]
    AT = [[A[j][i] for j in R] for i in R]
    prs = [(a, b) for a in R for b in R if a != b]
    dual = n * n * T <= 200000
    sym = len(prs) * n * T <= 3000000
    small = n <= 9
    cls = []
    add = cls.append
    cnt = [0]

    def new(k):
        lo = cnt[0] + 1
        cnt[0] += k
        return list(range(lo, lo + k))

    def fix(X, C):
        for i in R:
            for j in R:
                add([X[i][j] if C[i][j] else -X[i][j]])

    def amk(lits, k):
        # Sinz sequential counter: at most k of lits are true.
        m = len(lits)
        if k >= m:
            return
        if k <= 0:
            for l in lits:
                add([-l])
            return
        prev = None
        for i in range(m - 1):
            s = new(k)
            add([-lits[i], s[0]])
            if prev:
                for j in range(k):
                    add([-prev[j], s[j]])
                for j in range(1, k):
                    add([-lits[i], -prev[j - 1], s[j]])
                add([-lits[i], -prev[k - 1]])
            prev = s
        add([-lits[m - 1], -prev[k - 1]])

    def trans(P, Q, sel, mod, act):
        # Q = P with row[mod] ^= row[sel]; S is the selected source row.
        S = new(n)
        add([-act] + S)
        for j in R:
            s = S[j]
            add([-s, act])
            for a in R:
                add([-sel[a], -P[a][j], s])
                add([-sel[a], P[a][j], -s])
            for i in R:
                m, p, q = mod[i], P[i][j], Q[i][j]
                add([m, -p, q])
                add([m, p, -q])
                add([s, -p, q])
                add([s, p, -q])
                add([-m, -s, p, q])
                add([-m, -s, -p, -q])

    def bounds(X, mods, X0, XT):
        # f[i]: row i is modified at some step > t  (rows not in f are final)
        nxt = None
        for t in range(T - 1, max(0, T - n + 1) - 1, -1):
            f = new(n)
            for i in R:
                m = mods[t + 1][i]
                add([-m, f[i]])
                if nxt:
                    add([-nxt[i], f[i]])
                add([-f[i], m] + ([nxt[i]] if nxt else []))
                for j in R:
                    add([f[i], X[t][i][j] if XT[i][j] else -X[t][i][j]])
            amk(f, T - t)
            nxt = f
        # q[i]: row i was modified at some step <= t (rows not in q are initial)
        prv = None
        for t in range(1, min(T - 1, n - 1) + 1):
            q = new(n)
            for i in R:
                m = mods[t][i]
                add([-m, q[i]])
                if prv:
                    add([-prv[i], q[i]])
                add([-q[i], m] + ([prv[i]] if prv else []))
                for j in R:
                    add([q[i], X[t][i][j] if X0[i][j] else -X[t][i][j]])
            amk(q, t)
            prv = q

    M = [[new(n) for _ in R] for _ in range(T + 1)]
    fix(M[0], I)
    fix(M[T], A)
    rails = [M]
    if dual:
        V = [[new(n) for _ in R] for _ in range(T + 1)]
        fix(V[0], AT)
        fix(V[T], I)
        rails.append(V)

    Cs, Gs, Xs, Act = [None], [None], [None], [None]
    for t in range(1, T + 1):
        c, g, act = new(n), new(n), new(1)[0]
        x = dict(zip(prs, new(len(prs))))
        Cs.append(c)
        Gs.append(g)
        Xs.append(x)
        Act.append(act)
        add([-act] + c)
        add([-act] + g)
        for a in R:
            add([-c[a], act])
            add([-g[a], act])
            add([-c[a], -g[a]])
        for a, b in combinations(R, 2):
            add([-c[a], -c[b]])
            add([-g[a], -g[b]])
        for (a, b), v in x.items():
            add([-v, c[a]])
            add([-v, g[b]])
            add([-c[a], -g[b], v])
        if t > 1:
            add([-act, Act[t - 1]])
        trans(M[t - 1], M[t], c, g, act)
        if dual:
            trans(V[t - 1], V[t], g, c, act)
        if t < T:
            for X in rails:
                for i in R:
                    add(list(X[t][i]))
                    add([X[t][k][i] for k in R])

    # Lexicographic normal form of the commutation monoid (+ cancellation).
    if sym:
        GE = None
        if small:
            GE = {p: [q for q in prs if (q[1], q[0]) >= (p[1], p[0])
                      and q[1] != p[0] and q[0] != p[1]] for p in prs}
        Hp = None
        for t in range(1, T + 1):
            c, g, x = Cs[t], Gs[t], Xs[t]
            if Hp:
                for p in prs:
                    add([-Hp[p], -x[p]])
            if t == T:
                break
            H = dict(zip(prs, new(len(prs))))
            for p in prs:
                c0, d0 = p
                h = H[p]
                if small:
                    just = [x[q] for q in GE[p]]
                    for v in just:
                        add([-v, h])
                else:
                    just = [g[b] for b in range(d0 + 1, n) if b != c0]
                    for v in just:
                        add([-v, c[d0], h])
                    eq = [x[(a, d0)] for a in range(c0, n) if a != d0]
                    for v in eq:
                        add([-v, h])
                    just = just + eq
                add([-h, -g[c0]])
                add([-h, -c[d0]])
                if Hp:
                    add([-Hp[p], g[c0], c[d0], h])
                    add([-h, Hp[p]] + just)
                else:
                    add([-h] + just)
            Hp = H

    # p, y, p only survives as the lexicographically smaller SWAP word.
    for t in range(1, T - 1):
        for a, b in prs:
            cl = [-Xs[t][(a, b)], -Xs[t + 2][(a, b)]]
            if b < a:
                cl.append(Xs[t + 1][(b, a)])
            add(cl)

    bounds(M, Gs, I, A)
    if dual:
        bounds(V, Cs, AT, I)

    meta["c"] = Cs[1:]
    meta["g"] = Gs[1:]
    return cnt[0], cls, meta


def decode(model_lits, instance, meta):
    pos = set(l for l in model_lits if l > 0)
    gates = []
    for cs, gs in zip(meta.get("c", []), meta.get("g", [])):
        a = [i for i, v in enumerate(cs) if v in pos]
        b = [i for i, v in enumerate(gs) if v in pos]
        if a and b and a[0] != b[0]:
            gates.append([a[0], b[0]])
    return {"gates": gates}
