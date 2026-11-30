"""SAT encoder for clifford_cnot_synth (exact CNOT synthesis over GF(2)).

Model: T = min(budget, n^2) steps (Gauss-Jordan needs at most n^2 row additions, so the cap
is sound).  Step t is a no-op (only at the end) or one CNOT with one-hot control C[t] and
target G[t]; Y[t][c][g] = C[t][c] & G[t][g].  Two channelled state views, fixed at both ends:
  primal M_t        (row[targ] ^= row[ctrl]),  I -> target
  dual   (M_t^-1)^T (row[ctrl] ^= row[targ]),  I -> (target^-1)^T
Implied clauses (true in every solution): non-zero rows/columns; rows (columns) differing
from I at time t were targets (controls) before t [roles swapped in the dual view] and at
most t qubits qualify; rows differing from the goal at time t are targeted (primal) / used as
control (dual) at some step >= t and at most T - t qubits qualify.
Symmetry breaking: every clause holds for the shortest circuit that is lexicographically
least among the shortest ones (gate key = (target, control)):
  N1 trace normal form: gate x may not follow a gate a >= x if x commutes with a and with
     everything in between (F[t][x] = "x is forbidden at step t");
  N2 x ? x is reducible unless ? = r = reverse(x); x r x = r x r keeps the smaller word and
     x r x r = r x is forbidden;
  N3 a contiguous triple {[a,b],[b,c],[a,c]} in any order equals two gates;
  N4 while a gate is still applied the state is not the target, and afterwards it is not I.
"""


def _inv_transpose(m, n):
    """Transpose of the GF(2) inverse of m, or None if m is singular (result is verified)."""
    a = [sum(m[r][j] << j for j in range(n)) | (1 << (n + r)) for r in range(n)]
    for col in range(n):
        p = next((r for r in range(col, n) if (a[r] >> col) & 1), -1)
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
    budget = 0 if b is None else int(b)
    meta = {"n": max(n, 0), "T": 0}
    if budget < 0:
        return 1, [[1], [-1]], meta
    if n <= 0:
        return 1, [[1]], meta
    R = range(n)
    tg = [[int(instance["target"][r][j]) & 1 for j in R] for r in R]
    ident = [[int(r == j) for j in R] for r in R]
    T = meta["T"] = min(budget, n * n)
    small = T * n ** 3 <= 1500000
    C = [[1 + 2 * t * n + q for q in R] for t in range(T)]
    G = [[1 + (2 * t + 1) * n + q for q in R] for t in range(T)]
    cnt = [2 * n * T]
    cl = []
    add = cl.append

    def block(k):
        a = cnt[0] + 1
        cnt[0] += k
        return list(range(a, a + k))

    def gate_vars():
        return [[0 if c == g else block(1)[0] for g in R] for c in R]

    def amk(xs, k):  # Sinz sequential counter: at most k (>= 1) of xs
        if k >= len(xs):
            return
        prev = None
        for i, x in enumerate(xs):
            if prev is not None:
                add([-x, -prev[k - 1]])
            if i == len(xs) - 1:
                break
            cur = block(k)
            add([-x, cur[0]])
            for j in range(k):
                if prev is None:
                    if j:
                        add([-cur[j]])
                else:
                    add([-prev[j], cur[j]])
                    if j:
                        add([-x, -prev[j - 1], cur[j]])
            prev = cur

    def window(step, prev, k):  # exact flags "qubit is a target / control inside the window"
        cur = (block(n), block(n))
        for w, lst in enumerate((G, C)):
            for i in R:
                old = [prev[w][i]] if prev else []
                add([-lst[step][i], cur[w][i]])
                for o in old:
                    add([-o, cur[w][i]])
                add([-cur[w][i], lst[step][i]] + old)
            amk(cur[w], k)
        return cur

    A = block(T)
    Y = [gate_vars() for _ in range(T)]
    for t in range(T):  # gate structure
        c, g, a = C[t], G[t], A[t]
        add([-a] + c)
        add([-a] + g)
        if t + 1 < T:
            add([-A[t + 1], a])  # no-ops only at the end
        for q in R:
            add([-c[q], a])
            add([-g[q], a])
            add([-c[q], -g[q]])
            for k in range(q):
                add([-c[k], -c[q]])
                add([-g[k], -g[q]])
            for k in R:
                if k != q:
                    y = Y[t][q][k]
                    add([-y, c[q]])
                    add([-y, g[k]])
                    add([-c[q], -g[k], y])

    pre, suf = {}, {}
    for t in range(1, min(T, n - 1) + 1):  # qubits used strictly before step t
        pre[t] = window(t - 1, pre.get(t - 1), t)
    for t in range(T - 1, max(0, T - n + 1) - 1, -1):  # qubits used at a step >= t
        suf[t] = window(t, suf.get(t + 1), T - t)

    views = [(tg, C, G)]
    nt = _inv_transpose(tg, n) if small else None
    if nt is not None:
        views.append((nt, G, C))
    lb = 0
    for v, (ref, src, dst) in enumerate(views):
        X = [[block(n) for _ in R] for _ in range(T + 1)]
        for r in R:
            for j in R:
                add([X[0][r][j] if r == j else -X[0][r][j]])
                add([X[T][r][j] if ref[r][j] else -X[T][r][j]])
        for t in range(T):
            a, s, cur, nxt = A[t], block(n), X[t], X[t + 1]
            add([-a] + s)  # the source row of an invertible matrix is non-zero
            for q in R:
                add([-s[q], a])
                sq, dq = src[t][q], dst[t][q]
                for j in R:
                    x, y = cur[q][j], nxt[q][j]
                    add([-sq, -s[j], x])  # s = source row
                    add([-sq, s[j], -x])
                    add([dq, -x, y])  # (x xor y) <-> dq & s[j]
                    add([dq, x, -y])
                    add([s[j], -x, y])
                    add([s[j], x, -y])
                    add([-dq, -s[j], x, y])
                    add([-dq, -s[j], -x, -y])
                if t:  # invertibility: no zero row / column
                    add(list(cur[q]))
                    add([cur[j][q] for j in R])
        for t, us in pre.items():  # entries differing from I need earlier gates
            for i in R:
                for j in R:
                    d = X[t][i][j] if i == j else -X[t][i][j]
                    add([d, us[v][i]])
                    add([d, us[1 - v][j]])
        for t, us in suf.items():  # rows differing from the goal need later gates
            for i in R:
                for j in R:
                    add([X[t][i][j] if ref[i][j] else -X[t][i][j], us[v][i]])
        rows = [i for i in R if ref[i] != ident[i]]
        cols = [j for j in R if any(ref[i][j] != ident[i][j] for i in R)]
        lb = max(lb, len(rows), len(cols))
        if T:
            for i in rows:
                add([dst[t][i] for t in range(T)])
            for j in cols:
                add([src[t][j] for t in range(T)])
        if v == 0:  # N4
            for t in range(T):
                add([-A[t]] + [(-X[t][r][j] if ref[r][j] else X[t][r][j])
                               for r in R for j in R])
                add([-A[t]] + [(-X[t + 1][r][j] if r == j else X[t + 1][r][j])
                               for r in R for j in R])
    for t in range(min(T, lb)):  # at least lb gates are needed
        add([A[t]])

    if small:  # N1: lexicographic trace normal form
        F = [None] + [gate_vars() for _ in range(T - 1)]
        for t in range(T - 1):
            c, g = C[t], G[t]
            for g2 in R:
                for c2 in R:
                    if c2 == g2:
                        continue
                    f1 = F[t + 1][c2][g2]
                    for g1 in range(g2 + 1, n):  # larger target, commuting
                        if g1 != c2:
                            add([-g[g1], c[g2], f1])
                    for c1 in range(c2, n):  # same target, control >= c2
                        if c1 != g2:
                            add([-Y[t][c1][g2], f1])
                    if t:  # still forbidden if step t commutes with (c2, g2)
                        add([-F[t][c2][g2], c[g2], g[c2], f1])
                    add([-f1, -Y[t + 1][c2][g2]])

    for t in range(T - 2):  # N2
        for c in R:
            for g in R:
                if c != g:
                    w = [-Y[t][c][g], -Y[t + 2][c][g]]
                    if g > c:
                        add(w)
                    else:
                        add(w + [Y[t + 1][g][c]])
                        if t + 3 < T:
                            add(w + [-Y[t + 3][g][c]])

    if T > 2:  # N3
        E = {}
        for s in range(T - 1):
            for t in range(s + 1, min(s + 3, T)):
                # e: same ctrl, same targ, targ_s == ctrl_t, ctrl_s == targ_t
                e = E[s, t] = block(4)
                for q in R:
                    add([-C[s][q], -C[t][q], e[0]])
                    add([-G[s][q], -G[t][q], e[1]])
                    add([-G[s][q], -C[t][q], e[2]])
                    add([-C[s][q], -G[t][q], e[3]])
        for s in range(T - 2):
            a1, b1, c1, d1 = E[s, s + 1]
            a2, b2, c2, d2 = E[s, s + 2]
            a3, b3, c3, d3 = E[s + 1, s + 2]
            for tri in ((c1, a2, b3), (a1, c2, b3), (d1, b2, a3),
                        (b1, d2, a3), (a1, b2, c3), (b1, a2, d3)):
                add([-x for x in tri])

    return cnt[0], cl, meta


def decode(model_lits, instance, meta):
    n = int(meta.get("n", 0))
    T = int(meta.get("T", 0))
    pos = set(l for l in model_lits if l > 0)
    gates = []
    for t in range(T):
        o = 1 + 2 * t * n
        cq = [q for q in range(n) if o + q in pos]
        gq = [q for q in range(n) if o + n + q in pos]
        if cq and gq and cq[0] != gq[0]:
            gates.append([cq[0], gq[0]])
    return {"gates": gates}
