"""SAT encoder for clifford_cnot_synth (exact CNOT synthesis over GF(2)).

Encoding (time-expanded, T = min(budget, n^2) steps; n^2 CNOTs always suffice
by Gauss-Jordan elimination, so the cap is sound):
  M[t][i][j]  state matrix after t steps (M[0] = I, M[T] = target)
  C[t][k]     step t uses control k        G[t][k]  step t uses target k
  A[t]        step t is a real gate (no-ops are pushed to the end)
  S[t][j]     bit j of the control row selected at step t
Transition:   M[t+1][i][j] = M[t][i][j] XOR (G[t][i] AND S[t][j]).

Symmetry breaking (all satisfied by the SHORTEST circuit that is additionally
lexicographically minimal w.r.t. the per-gate key (target, control)):
  * no-ops only at the end;
  * adjacent commuting gates must be strictly increasing in key (equal gates
    cancel -> shorter circuit; out-of-order -> swap gives lex-smaller circuit);
  * x,u,y consecutive with y < x and y commuting with both x and u is
    forbidden (y x u is the same operator and lex-smaller);
  * g,h,g is forbidden unless h is the reverse of g (otherwise it equals a
    circuit with at most 2 gates).
Redundant (implied) constraints that hold for every valid circuit:
  * rows / columns of every M[t] are non-zero (invertibility);
  * rows of M[t] differing from the target must be targeted later, and there
    are at most T-t of them; rows (columns) of M[t] differing from I must have
    been used as target (control) earlier and there are at most t of them.
"""
from itertools import combinations
from math import comb

_LIM = 4000  # max number of clauses for one naive at-most-k constraint


def encode(instance):
    n = int(instance.get("n_qubits") or 0)
    budget = int(instance.get("budget") or 0)
    meta = {"n": n, "T": 0, "c": [], "g": []}
    if budget < 0:
        return 1, [[1], [-1]], meta
    if n <= 0:
        return 1, [[1]], meta
    tgt = instance["target"]
    tg = [[int(tgt[i][j]) & 1 for j in range(n)] for i in range(n)]
    T = min(budget, n * n)
    nn = n * n
    M = [[[1 + t * nn + i * n + j for j in range(n)] for i in range(n)]
         for t in range(T + 1)]
    nv = [(T + 1) * nn]

    def new(k):
        r = list(range(nv[0] + 1, nv[0] + k + 1))
        nv[0] += k
        return r

    C = [new(n) for _ in range(T)]
    G = [new(n) for _ in range(T)]
    S = [new(n) for _ in range(T)]
    A = new(T)
    cl = []

    def amk(vs, k):
        # at most k of vs are true (naive encoding, skipped when too large;
        # only ever used for redundant constraints so skipping is sound)
        if k < len(vs) and comb(len(vs), k + 1) <= _LIM:
            for sub in combinations(vs, k + 1):
                cl.append([-v for v in sub])

    # boundary conditions
    for i in range(n):
        for j in range(n):
            cl.append([M[0][i][j] if i == j else -M[0][i][j]])
            cl.append([M[T][i][j] if tg[i][j] else -M[T][i][j]])

    for t in range(T):
        c, g, s, a = C[t], G[t], S[t], A[t]
        cur, nxt = M[t], M[t + 1]
        # gate structure: active <-> exactly one control and one target
        cl.append([-a] + c)
        cl.append([-a] + g)
        for k in range(n):
            cl.append([-c[k], a])
            cl.append([-g[k], a])
            cl.append([-c[k], -g[k]])
            for l in range(k + 1, n):
                cl.append([-c[k], -c[l]])
                cl.append([-g[k], -g[l]])
        # selected control row
        for k in range(n):
            for j in range(n):
                cl.append([-c[k], -cur[k][j], s[j]])
                cl.append([-c[k], cur[k][j], -s[j]])
        for j in range(n):
            cl.append([-s[j], a])
        cl.append([-a] + s)  # control row of an invertible matrix is non-zero
        # transition: nxt = cur XOR (g_i AND s_j)
        for i in range(n):
            for j in range(n):
                x, y = cur[i][j], nxt[i][j]
                cl.append([g[i], -x, y])
                cl.append([g[i], x, -y])
                cl.append([s[j], -x, y])
                cl.append([s[j], x, -y])
                cl.append([-g[i], -s[j], x, y])
                cl.append([-g[i], -s[j], -x, -y])
        if t + 1 >= T:
            continue
        c2, g2 = C[t + 1], G[t + 1]
        cl.append([-A[t + 1], a])  # no-ops only at the end
        # adjacent commuting gates: key (target, control) strictly increasing
        e = new(1)[0]  # e <- both steps have the same target
        for hi in range(n):
            cl.append([-g[hi], -g2[hi], e])
            for lo in range(hi):
                # targets hi > lo: must not commute
                cl.append([-g[hi], -g2[lo], c2[hi], c[lo]])
            for lo in range(hi + 1):
                # same target: controls strictly increasing
                cl.append([-e, -c[hi], -c2[lo]])
        if t + 2 >= T:
            continue
        c3, g3 = C[t + 2], G[t + 2]
        p, e2 = new(2)
        # p -> (control of step t+2 == target of step t+1)
        # e2 <- steps t and t+2 share target k and step t+1 control != k
        for k in range(n):
            cl.append([-p, -g2[k], c3[k]])
            cl.append([-g[k], -g3[k], c2[k], e2])
            for b in range(n):
                if b != k:
                    # g,h,g with g=(k,b): h must be (b,k)
                    base = [-c[k], -g[b], -c3[k], -g3[b]]
                    cl.append(base + [c2[b]])
                    cl.append(base + [g2[k]])
            for b in range(k):
                # x=(.,k) at t, y=(.,b) at t+2, b<k: y must not commute
                # with both x and the middle gate
                cl.append([-g[k], -g3[b], c[b], c3[k], c2[b], p])
                # same target, controls k > b at t / t+2
                cl.append([-e2, -c[k], -c3[b], p])

    # invertibility: non-zero rows and columns at intermediate times
    for t in range(1, T):
        for i in range(n):
            cl.append(list(M[t][i]))
            cl.append([M[t][k][i] for k in range(n)])

    # end side: rows differing from target need a later target; at most T-t
    for k in range(1, n):
        t = T - k
        if t < 0:
            break
        f = new(n)
        for i in range(n):
            for j in range(n):
                cl.append([f[i], M[t][i][j] if tg[i][j] else -M[t][i][j]])
            cl.append([-f[i]] + [G[u][i] for u in range(t, T)])
        amk(f, k)

    # start side: rows/cols differing from I were targets/controls before t
    for t in range(1, min(n - 1, T) + 1):
        f, h = new(n), new(n)
        for i in range(n):
            for j in range(n):
                lit = M[t][i][j] if i == j else -M[t][i][j]
                cl.append([f[i], lit])
                cl.append([h[j], lit])
            cl.append([-f[i]] + [G[u][i] for u in range(t)])
            cl.append([-h[i]] + [C[u][i] for u in range(t)])
        amk(f, t)
        amk(h, t)

    # global facts from the target: differing rows must be targeted,
    # differing columns must be controls; this lower-bounds the gate count
    rd = [i for i in range(n) if any(tg[i][j] != (i == j) for j in range(n))]
    cd = [j for j in range(n) if any(tg[i][j] != (i == j) for i in range(n))]
    if T > 0:
        for i in rd:
            cl.append([G[t][i] for t in range(T)])
        for j in cd:
            cl.append([C[t][j] for t in range(T)])
        for t in range(min(max(len(rd), len(cd)), T)):
            cl.append([A[t]])

    meta["T"] = T
    meta["c"] = C
    meta["g"] = G
    return nv[0], cl, meta


def decode(model_lits, instance, meta):
    pos = set(l for l in model_lits if l > 0)
    gates = []
    for cs, gs in zip(meta.get("c", []), meta.get("g", [])):
        ck = [k for k, v in enumerate(cs) if v in pos]
        gk = [k for k, v in enumerate(gs) if v in pos]
        if ck and gk:
            gates.append([ck[0], gk[0]])
    return {"gates": gates}
