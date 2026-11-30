T_CONST = 1 << 30
F_CONST = -T_CONST


def _mat_inv_gf2(mat):
    n = len(mat)
    a = [row[:] for row in mat]
    inv = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if a[r][col]:
                piv = r
                break
        if piv == -1:
            return None
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            inv[col], inv[piv] = inv[piv], inv[col]
        ac, ic = a[col], inv[col]
        for r in range(n):
            if r != col and a[r][col]:
                ar, ir = a[r], inv[r]
                for j in range(n):
                    ar[j] ^= ac[j]
                    ir[j] ^= ic[j]
    return inv


def _transpose(mat):
    n = len(mat)
    return [[mat[j][i] for j in range(n)] for i in range(n)]


def _choose_orientation(target):
    n = len(target)
    cands = [("orig", target), ("trans", _transpose(target))]
    inv = _mat_inv_gf2(target)
    if inv is not None:
        cands.append(("inv", inv))
        cands.append(("inv_trans", _transpose(inv)))
    best_mode, best_mat, best_key = "orig", target, None
    for mode, m in cands:
        nr = sum(1 for i in range(n) if any(m[i][j] != (1 if i == j else 0) for j in range(n)))
        nc = sum(1 for j in range(n) if any(m[i][j] != (1 if i == j else 0) for i in range(n)))
        wt = sum(m[i][j] for i in range(n) for j in range(n))
        key = (nr, nc, -wt)
        if best_key is None or key > best_key:
            best_mode, best_mat, best_key = mode, m, key
    return best_mode, best_mat


def _find_automorphisms(mat):
    n = len(mat)
    perms = []
    for i in range(n):
        for j in range(i + 1, n):
            p = list(range(n))
            p[i], p[j] = j, i
            if all(mat[p[r]][p[c]] == mat[r][c] for r in range(n) for c in range(n)):
                perms.append(p)
    for k in range(1, n):
        p = [(q + k) % n for q in range(n)]
        if all(mat[p[r]][p[c]] == mat[r][c] for r in range(n) for c in range(n)):
            perms.append(p)
    return perms


class _CNF:
    def __init__(self):
        self.nvars = 1
        self.true_var = 1
        self.clauses = [[1]]

    def new_var(self):
        self.nvars += 1
        return self.nvars

    def add(self, lits):
        out = []
        seen = set()
        for x in lits:
            if x == T_CONST:
                return
            if x == F_CONST:
                continue
            if -x in seen:
                return
            if x not in seen:
                seen.add(x)
                out.append(x)
        self.clauses.append(out if out else [-self.true_var])

    def add_amk(self, lits, k):
        rem = []
        for x in lits:
            if x == T_CONST:
                k -= 1
            elif x != F_CONST:
                rem.append(x)
        if k < 0:
            self.add([])
            return
        if k == 0:
            for x in rem:
                self.add([-x])
            return
        m = len(rem)
        if k >= m:
            return
        s = [[self.new_var() for _ in range(min(i + 1, k))] for i in range(m - 1)]
        self.add([-rem[0], s[0][0]])
        for i in range(1, m - 1):
            self.add([-rem[i], s[i][0]])
            for j in range(min(i, k)):
                self.add([-s[i - 1][j], s[i][j]])
            for j in range(1, min(i + 1, k)):
                self.add([-rem[i], -s[i - 1][j - 1], s[i][j]])
            if i >= k:
                self.add([-rem[i], -s[i - 1][k - 1]])
        self.add([-rem[m - 1], -s[m - 2][k - 1]])

    def add_onehot_ladder(self, lits, active):
        n = len(lits)
        if n == 1:
            self.add([-lits[0], active])
            self.add([-active, lits[0]])
            return [lits[0]]
        le = [lits[0]] + [self.new_var() for _ in range(n - 2)] + [active]
        for i in range(1, n):
            self.add([-lits[i], le[i]])
            self.add([-le[i - 1], le[i]])
            self.add([-le[i - 1], -lits[i]])
            self.add([-le[i], le[i - 1], lits[i]])
        return le

    def eq_pair(self, xs, ys, active, exact=False):
        eq = self.new_var()
        self.add([-eq, active])
        for x, y in zip(xs, ys):
            self.add([-x, -y, eq])
            if exact:
                self.add([-eq, -x, y])
                self.add([-eq, -y, x])
        return eq


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = int(instance["n_qubits"])
    target = [[int(x) & 1 for x in row] for row in instance["target"]]
    T = int(instance["budget"])
    if T < 0:
        return 1, [[1], [-1]], {"mode": "orig", "c_vars": [], "r_vars": [], "a_vars": []}
    if n == 0:
        return 1, [[1]], {"mode": "orig", "c_vars": [], "r_vars": [], "a_vars": []}

    mode, A = _choose_orientation(target)
    cnf = _CNF()

    if T == 0:
        for i in range(n):
            for j in range(n):
                v = cnf.new_var()
                cnf.add([v if i == j else -v])
                cnf.add([v if A[i][j] else -v])
        return cnf.nvars, cnf.clauses, {"mode": mode, "c_vars": [], "r_vars": [], "a_vars": []}

    k_r = sum(1 for i in range(n) if any(A[i][j] != (1 if i == j else 0) for j in range(n)))
    k_c = sum(1 for j in range(n) if any(A[i][j] != (1 if i == j else 0) for i in range(n)))
    min_active = min(T, max(k_r, k_c))

    a = [None] + [T_CONST if t <= min_active else cnf.new_var() for t in range(1, T + 1)]
    for t in range(1, T):
        cnf.add([-a[t + 1], a[t]])

    c = [None]
    r = [None]
    c_le = [None]
    r_le = [None]
    for t in range(1, T + 1):
        ct = [cnf.new_var() for _ in range(n)]
        rt = [cnf.new_var() for _ in range(n)]
        c_le.append(cnf.add_onehot_ladder(ct, a[t]))
        r_le.append(cnf.add_onehot_ladder(rt, a[t]))
        for i in range(n):
            cnf.add([-ct[i], -rt[i]])
        c.append(ct)
        r.append(rt)

    M = [None] * (T + 1)
    M[0] = [[T_CONST if i == j else F_CONST for j in range(n)] for i in range(n)]
    M[T] = [[T_CONST if A[i][j] else F_CONST for j in range(n)] for i in range(n)]

    if T == 1:
        for i in range(n):
            if A[i][i] == 0:
                cnf.add([])
            for j in range(n):
                if i != j:
                    if A[i][j]:
                        cnf.add([r[1][i]])
                        cnf.add([c[1][j]])
                    else:
                        cnf.add([-r[1][i], -c[1][j]])
    else:
        M[1] = [[T_CONST if i == j else cnf.new_var() for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(n):
                if i != j:
                    m = M[1][i][j]
                    cnf.add([-m, r[1][i]])
                    cnf.add([-m, c[1][j]])
                    cnf.add([-r[1][i], -c[1][j], m])
        for t in range(2, T):
            Mt = [[cnf.new_var() for _ in range(n)] for _ in range(n)]
            for i in range(n):
                cnf.add(Mt[i])
            for j in range(n):
                cnf.add([Mt[i][j] for i in range(n)])
            M[t] = Mt

        u_vars = [None] * (T + 1)
        for t in range(2, T + 1):
            u = [cnf.new_var() for _ in range(n)]
            u_vars[t] = u
            for j in range(n):
                cnf.add([-u[j], a[t]])
            cnf.add([-a[t]] + u)
            if t < T:
                for i in range(n):
                    ci = c[t][i]
                    for j in range(n):
                        mp, mc, uj = M[t - 1][i][j], M[t][i][j], u[j]
                        cnf.add([-ci, -mp, uj])
                        cnf.add([-ci, mp, -uj])
                        cnf.add([-ci, -mc, uj])
                        cnf.add([-ci, mc, -uj])
            else:
                for i in range(n):
                    ci = c[T][i]
                    for j in range(n):
                        cnf.add([-ci, u[j] if A[i][j] else -u[j]])
                for j in range(n):
                    cnf.add([-u[j]] + [c[T][i] for i in range(n) if A[i][j]])
                    cnf.add([-a[T], u[j]] + [c[T][i] for i in range(n) if not A[i][j]])
            for i in range(n):
                ri = r[t][i]
                for j in range(n):
                    mp, mc, uj = M[t - 1][i][j], M[t][i][j], u[j]
                    cnf.add([ri, -mp, mc])
                    cnf.add([ri, mp, -mc])
                    cnf.add([uj, -mp, mc])
                    cnf.add([uj, mp, -mc])
                    cnf.add([-ri, -uj, -mp, -mc])
                    cnf.add([-ri, -uj, mp, mc])

        past_ctrl = [None] * (T + 1)
        past_ctrl[1] = c[1]
        for t in range(2, T + 1):
            pc = [cnf.new_var() for _ in range(n)]
            past_ctrl[t] = pc
            for j in range(n):
                cnf.add([-c[t][j], pc[j]])
                cnf.add([-past_ctrl[t - 1][j], pc[j]])
                cnf.add([-pc[j], c[t][j], past_ctrl[t - 1][j]])
                cnf.add([past_ctrl[t - 1][j], -u_vars[t][j], c[t][j]])
                cnf.add([past_ctrl[t - 1][j], u_vars[t][j], -c[t][j]])
            if t < T:
                for j in range(n):
                    cnf.add([past_ctrl[t - 1][j], M[t][j][j]])
                    for i in range(n):
                        if i != j:
                            cnf.add([pc[j], -M[t][i][j]])
            else:
                for j in range(n):
                    if A[j][j] == 0:
                        cnf.add([past_ctrl[T - 1][j]])
                    if any(A[i][j] for i in range(n) if i != j):
                        cnf.add([pc[j]])
            if t < n:
                cnf.add_amk(pc, t)

        rem_targ = [None] * T
        rem_targ[T - 1] = r[T]
        for t in range(T - 2, -1, -1):
            rt = [cnf.new_var() for _ in range(n)]
            rem_targ[t] = rt
            for i in range(n):
                cnf.add([-r[t + 1][i], rt[i]])
                cnf.add([-rem_targ[t + 1][i], rt[i]])
                cnf.add([-rt[i], r[t + 1][i], rem_targ[t + 1][i]])
            if T - t < n:
                cnf.add_amk(rt, T - t)
        for i in range(n):
            if any(A[i][j] != (1 if i == j else 0) for j in range(n)):
                cnf.add([rem_targ[0][i]])
        for t in range(1, T):
            for i in range(n):
                for j in range(n):
                    cnf.add([rem_targ[t][i], M[t][i][j] if A[i][j] else -M[t][i][j]])

        pt_max = min(T - 1, n - 1)
        if pt_max >= 2:
            past_targ = [None] * (pt_max + 1)
            past_targ[1] = r[1]
            for t in range(2, pt_max + 1):
                pt = [cnf.new_var() for _ in range(n)]
                past_targ[t] = pt
                for i in range(n):
                    cnf.add([-r[t][i], pt[i]])
                    cnf.add([-past_targ[t - 1][i], pt[i]])
                    cnf.add([-pt[i], r[t][i], past_targ[t - 1][i]])
                    for j in range(n):
                        cnf.add([pt[i], M[t][i][j] if i == j else -M[t][i][j]])
                cnf.add_amk(pt, t)

        for t in range(2, T):
            cnf.add([-a[t]] + [-M[t][i][i] for i in range(n)] + [M[t][i][j] for i in range(n) for j in range(n) if i != j])
        for t in range(1, T):
            cnf.add([-a[t + 1]] + [-M[t][i][j] if A[i][j] else M[t][i][j] for i in range(n) for j in range(n)])

    for perm in _find_automorphisms(A):
        for p in range(n):
            if perm[p] < p:
                cnf.add([-c[1][p]])
            elif perm[p] == p:
                for q in range(n):
                    if q != p and perm[q] < q:
                        cnf.add([-c[1][p], -r[1][q]])

    eq_rc1, eq_cr1, eq_cc1, eq_rr1, nc1 = [None] * T, [None] * T, [None] * T, [None] * T, [None] * T
    for t in range(1, T):
        eq_rc1[t] = cnf.eq_pair(r[t], c[t + 1], a[t + 1], exact=True)
        eq_cr1[t] = cnf.eq_pair(c[t], r[t + 1], a[t + 1], exact=True)
        eq_cc1[t] = cnf.eq_pair(c[t], c[t + 1], a[t + 1], exact=False)
        eq_rr1[t] = cnf.eq_pair(r[t], r[t + 1], a[t + 1], exact=False)
        nc1[t] = cnf.new_var()
        cnf.add([-nc1[t], a[t + 1]])
        cnf.add([-nc1[t], eq_rc1[t], eq_cr1[t]])
        for i in range(n - 1):
            cnf.add([nc1[t], -c_le[t + 1][i], c_le[t][i]])
        cnf.add([-eq_cc1[t], -r[t + 1][0]])
        cnf.add([-eq_rr1[t], -c[t + 1][0]])
        for i in range(1, n):
            cnf.add([-eq_cc1[t], -r_le[t + 1][i], r_le[t][i - 1]])
            cnf.add([-eq_rr1[t], -c_le[t + 1][i], c_le[t][i - 1]])

    for t in range(1, T - 1):
        eq_rc2 = cnf.eq_pair(r[t], c[t + 2], a[t + 2], exact=True)
        eq_cr2 = cnf.eq_pair(c[t], r[t + 2], a[t + 2], exact=True)
        eq_cc2 = cnf.eq_pair(c[t], c[t + 2], a[t + 2], exact=False)
        eq_rr2 = cnf.eq_pair(r[t], r[t + 2], a[t + 2], exact=False)
        nc2 = cnf.new_var()
        cnf.add([-nc2, a[t + 2]])
        cnf.add([-nc2, eq_rc2, eq_cr2])
        for i in range(n - 1):
            cnf.add([nc1[t + 1], nc2, -c_le[t + 2][i], c_le[t][i]])
        cnf.add([nc1[t + 1], -eq_cc2, -r[t + 2][0]])
        for i in range(1, n):
            cnf.add([nc1[t + 1], -eq_cc2, -r_le[t + 2][i], r_le[t][i - 1]])
        cnf.add([-eq_rc1[t], -eq_rr1[t + 1], -eq_cc2])
        cnf.add([-eq_cr1[t], -eq_rr2, -eq_cc1[t + 1]])
        cnf.add([-eq_cc1[t], -eq_rc2, -eq_rr1[t + 1]])
        cnf.add([-eq_rr1[t], -eq_cr2, -eq_cc1[t + 1]])
        cnf.add([-eq_cc1[t], -eq_rc1[t + 1], -eq_rr2])
        cnf.add([-eq_rr1[t], -eq_cr1[t + 1], -eq_cc2])
        gt_cr = cnf.new_var()
        cnf.add([-gt_cr, a[t]])
        for i in range(1, n):
            cnf.add([-c[t][i], -r_le[t][i - 1], gt_cr])
        cnf.add([-eq_rc1[t], -eq_cr1[t], -eq_cc2, -eq_rr2, -gt_cr])

    meta = {"mode": mode, "c_vars": c[1:], "r_vars": r[1:], "a_vars": a[1:]}
    return cnf.nvars, cnf.clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    pos = {lit for lit in model_lits if lit > 0}
    gates = []
    for av, cv, rv in zip(meta["a_vars"], meta["c_vars"], meta["r_vars"]):
        if av == T_CONST or av in pos:
            ctrl = next(i for i, v in enumerate(cv) if v in pos)
            targ = next(i for i, v in enumerate(rv) if v in pos)
            gates.append([ctrl, targ])
    mode = meta["mode"]
    if mode == "inv":
        gates.reverse()
    elif mode == "trans":
        gates = [[r, c] for c, r in reversed(gates)]
    elif mode == "inv_trans":
        gates = [[r, c] for c, r in gates]
    return {"gates": gates}
