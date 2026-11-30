from __future__ import annotations


def _neg(lit: int | bool) -> int | bool:
    return (not lit) if type(lit) is bool else -lit


class _CNF:
    def __init__(self) -> None:
        self.nvars: int = 0
        self.clauses: list[list[int]] = []

    def new_var(self) -> int:
        self.nvars += 1
        return self.nvars

    def add(self, *lits: int | bool) -> None:
        clause: list[int] = []
        for lit in lits:
            if type(lit) is bool:
                if lit:
                    return
            else:
                clause.append(lit)
        if not clause:
            if self.nvars == 0:
                self.nvars = 1
            self.clauses.append([1])
            self.clauses.append([-1])
            return
        self.clauses.append(clause)

    def encode_eo_gated(self, xs: list[int], act: int) -> list[int]:
        n = len(xs)
        le = [xs[0]] + [self.new_var() for _ in range(n - 2)] + [act]
        for q in range(1, n):
            self.add(-le[q - 1], le[q])
            self.add(-xs[q], le[q])
            self.add(-xs[q], -le[q - 1])
            self.add(-le[q], le[q - 1], xs[q])
        return le

    def at_most_k(self, xs: list[int], k: int) -> None:
        m = len(xs)
        if k >= m:
            return
        if k <= 0:
            for x in xs:
                self.add(-x)
            return
        prev = [xs[0]]
        for i in range(1, m - 1):
            lim = i + 1 if i + 1 < k else k
            cur = [self.new_var() for _ in range(lim)]
            self.add(-xs[i], cur[0])
            self.add(-prev[0], cur[0])
            for j in range(1, lim):
                if j < len(prev):
                    self.add(-prev[j], cur[j])
                self.add(-xs[i], -prev[j - 1], cur[j])
            if i >= k:
                self.add(-xs[i], -prev[k - 1])
            prev = cur
        self.add(-xs[m - 1], -prev[k - 1])

    def eq_pair(self, xs: list[int], ys: list[int], act_y: int) -> int:
        v = self.new_var()
        self.add(-v, act_y)
        for x, y in zip(xs, ys):
            self.add(-x, -y, v)
            self.add(-v, -x, y)
            self.add(-v, -y, x)
        return v


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = int(instance["n_qubits"])
    T = int(instance["budget"])
    raw_target = instance["target"]
    empty_meta = {
        "n": n,
        "T": 0,
        "transposed": False,
        "active": [],
        "ctrl": [],
        "targ": [],
    }

    if T < 0:
        return 1, [[1], [-1]], empty_meta
    if n == 0:
        return 0, [], empty_meta

    mat = [[int(v) & 1 for v in row] for row in raw_target]
    cnf = _CNF()

    if n == 1:
        v = cnf.new_var()
        cnf.add(v)
        cnf.add(v if mat[0][0] else -v)
        return cnf.nvars, cnf.clauses, empty_meta

    if T == 0:
        for r in range(n):
            for j in range(n):
                v = cnf.new_var()
                cnf.add(v if r == j else -v)
                cnf.add(v if mat[r][j] else -v)
        return cnf.nvars, cnf.clauses, empty_meta

    req_rows = [r for r in range(n) if any(mat[r][j] != (1 if r == j else 0) for j in range(n))]
    req_cols = [c for c in range(n) if any(mat[r][c] != (1 if r == c else 0) for r in range(n))]
    transposed = len(req_cols) > len(req_rows)
    if transposed:
        mat = [[mat[r][c] for r in range(n)] for c in range(n)]
        req_rows, req_cols = req_cols, req_rows

    active = [cnf.new_var() for _ in range(T)]
    ctrl = [[cnf.new_var() for _ in range(n)] for _ in range(T)]
    targ = [[cnf.new_var() for _ in range(n)] for _ in range(T)]
    c_le = [cnf.encode_eo_gated(ctrl[t], active[t]) for t in range(T)]
    d_le = [cnf.encode_eo_gated(targ[t], active[t]) for t in range(T)]

    # Idle steps compressed to the end; lower bound on required active steps
    lb = len(req_rows) if len(req_rows) >= len(req_cols) else len(req_cols)
    for t in range(T):
        for q in range(n):
            cnf.add(-ctrl[t][q], -targ[t][q])
        if t > 0:
            cnf.add(-active[t], active[t - 1])
        if t < lb:
            cnf.add(active[t])

    # State matrices M[1..T-1] (M[0] = I_n, M[T] = mat are folded directly)
    M: list[list[list[int | bool]]] = [[]]
    for t in range(1, T):
        if t == 1:
            layer: list[list[int | bool]] = [
                [True if r == j else cnf.new_var() for j in range(n)] for r in range(n)
            ]
        else:
            layer = [[cnf.new_var() for _ in range(n)] for _ in range(n)]
        M.append(layer)

    # Step 0 -> 1 transition
    if T == 1:
        for r in range(n):
            if not mat[r][r]:
                cnf.add(False)
            for j in range(n):
                if r == j:
                    continue
                if mat[r][j]:
                    cnf.add(targ[0][r])
                    cnf.add(ctrl[0][j])
                else:
                    cnf.add(-targ[0][r], -ctrl[0][j])
    else:
        for r in range(n):
            for j in range(n):
                if r == j:
                    continue
                m1 = M[1][r][j]
                cnf.add(_neg(m1), targ[0][r])
                cnf.add(_neg(m1), ctrl[0][j])
                cnf.add(-targ[0][r], -ctrl[0][j], m1)

        # Intermediate transitions t -> t + 1 for t in 1..T-2
        for t in range(1, T - 1):
            C = [cnf.new_var() for _ in range(n)]
            cnf.add(-active[t], *C)
            m_cur_mat = M[t]
            m_nxt_mat = M[t + 1]
            for c in range(n):
                ct = ctrl[t][c]
                for j in range(n):
                    mc = m_cur_mat[c][j]
                    mn = m_nxt_mat[c][j]
                    cnf.add(-ct, _neg(mc), C[j])
                    cnf.add(-ct, mc, -C[j])
                    cnf.add(-ct, _neg(mn), C[j])
                    cnf.add(-ct, mn, -C[j])
            for d in range(n):
                td = targ[t][d]
                for j in range(n):
                    mc = m_cur_mat[d][j]
                    mn = m_nxt_mat[d][j]
                    cnf.add(td, _neg(mc), mn)
                    cnf.add(td, mc, _neg(mn))
                    cnf.add(-td, _neg(mc), -C[j], _neg(mn))
                    cnf.add(-td, _neg(mc), C[j], mn)
                    cnf.add(-td, mc, -C[j], mn)
                    cnf.add(-td, mc, C[j], _neg(mn))

        # Final transition T-1 -> T (folded with constant target matrix)
        C_last = [cnf.new_var() for _ in range(n)]
        cnf.add(-active[T - 1], *C_last)
        for c in range(n):
            ct = ctrl[T - 1][c]
            for j in range(n):
                cnf.add(-ct, C_last[j] if mat[c][j] else -C_last[j])
        m_last = M[T - 1]
        for d in range(n):
            td = targ[T - 1][d]
            for j in range(n):
                mc = m_last[d][j]
                if mat[d][j]:
                    cnf.add(td, mc)
                    cnf.add(-td, -C_last[j], _neg(mc))
                    cnf.add(-td, C_last[j], mc)
                else:
                    cnf.add(td, _neg(mc))
                    cnf.add(-td, -C_last[j], mc)
                    cnf.add(-td, C_last[j], _neg(mc))

        # Non-zero row and column invariants for M[2..T-1]
        for t in range(2, T):
            mt = M[t]
            for r in range(n):
                cnf.add(*mt[r])
            for j in range(n):
                cnf.add(*(mt[r][j] for r in range(n)))

    # Suffix target reachability: has_targ_from[t][r] = OR_{s=t..T-1} targ[s][r]
    has_tf: list[list[int]] = [[] for _ in range(T)]
    has_tf[T - 1] = list(targ[T - 1])
    for t in range(T - 2, -1, -1):
        cur = [cnf.new_var() for _ in range(n)]
        nxt = has_tf[t + 1]
        for r in range(n):
            v, a, b = cur[r], targ[t][r], nxt[r]
            cnf.add(-v, a, b)
            cnf.add(-a, v)
            cnf.add(-b, v)
        has_tf[t] = cur
    for r in req_rows:
        cnf.add(has_tf[0][r])
    for t in range(1, T - 1):
        mt = M[t]
        ht = has_tf[t]
        for r in range(n):
            for j in range(n):
                cnf.add(mt[r][j] if mat[r][j] else _neg(mt[r][j]), ht[r])
    for t in range(T - 1):
        rem = T - t
        if 2 <= rem < n:
            cnf.at_most_k(has_tf[t], rem)

    # Prefix target reachability: has_targ_to[t][r] = OR_{s=0..t-1} targ[s][r]
    if T >= 3:
        prev_tt = targ[0]
        for t in range(2, T):
            cur = [cnf.new_var() for _ in range(n)]
            for r in range(n):
                v, a, b = cur[r], prev_tt[r], targ[t - 1][r]
                cnf.add(-v, a, b)
                cnf.add(-a, v)
                cnf.add(-b, v)
            mt = M[t]
            for r in range(n):
                for j in range(n):
                    cnf.add(mt[r][j] if r == j else _neg(mt[r][j]), cur[r])
            if t < n:
                cnf.at_most_k(cur, t)
            prev_tt = cur

    # Prefix control reachability: has_ctrl_to[t][c] = OR_{s=0..t-1} ctrl[s][c]
    prev_ct = ctrl[0]
    for t in range(2, T + 1):
        cur = [cnf.new_var() for _ in range(n)]
        for c in range(n):
            v, a, b = cur[c], prev_ct[c], ctrl[t - 1][c]
            cnf.add(-v, a, b)
            cnf.add(-a, v)
            cnf.add(-b, v)
        if t < T:
            mt = M[t]
            for r in range(n):
                for c in range(n):
                    cnf.add(mt[r][c] if r == c else _neg(mt[r][c]), cur[c])
        if t < n:
            cnf.at_most_k(cur, t)
        prev_ct = cur
    for c in req_cols:
        cnf.add(prev_ct[c])

    # Sound symmetry breaking for lex-minimal optimal CNOT sequence under (ctrl, targ)
    if T >= 2:
        dc = [cnf.eq_pair(targ[t], ctrl[t + 1], active[t + 1]) for t in range(T - 1)]
        cd = [cnf.eq_pair(ctrl[t], targ[t + 1], active[t + 1]) for t in range(T - 1)]
        eq_cc = [cnf.eq_pair(ctrl[t], ctrl[t + 1], active[t + 1]) for t in range(T - 1)]
        eq_dd = (
            [cnf.eq_pair(targ[t], targ[t + 1], active[t + 1]) for t in range(T - 1)]
            if T >= 3
            else []
        )
        dep1: list[int] = []
        for t in range(T - 1):
            dp = cnf.new_var()
            cnf.add(-dp, dc[t], cd[t])
            cnf.add(-dc[t], dp)
            cnf.add(-cd[t], dp)
            dep1.append(dp)
            # Commuting adjacent gates: ctrl[t] <= ctrl[t+1]
            for q in range(n - 1):
                cnf.add(dp, -c_le[t + 1][q], c_le[t][q])
            # Equal controls (always commute): targ[t] < targ[t+1]
            cnf.add(-eq_cc[t], -d_le[t + 1][0])
            cnf.add(-eq_cc[t], d_le[t][n - 2])
            for q in range(1, n - 1):
                cnf.add(-eq_cc[t], -d_le[t + 1][q], d_le[t][q - 1])

        # Distance-2 commutation, 3-step repeat elimination, and 6 commutator triangles
        for t in range(T - 2):
            dc2 = cnf.eq_pair(targ[t], ctrl[t + 2], active[t + 2])
            cd2 = cnf.eq_pair(ctrl[t], targ[t + 2], active[t + 2])
            eq_cc2 = cnf.eq_pair(ctrl[t], ctrl[t + 2], active[t + 2])
            eq_dd2 = cnf.eq_pair(targ[t], targ[t + 2], active[t + 2])

            dep2 = cnf.new_var()
            cnf.add(-dep2, dep1[t + 1], dc2, cd2)
            cnf.add(-dep1[t + 1], dep2)
            cnf.add(-dc2, dep2)
            cnf.add(-cd2, dep2)
            for q in range(n - 1):
                cnf.add(dep2, -c_le[t + 2][q], c_le[t][q])
            cnf.add(dep1[t + 1], -eq_cc2, -d_le[t + 2][0])
            cnf.add(dep1[t + 1], -eq_cc2, d_le[t][n - 2])
            for q in range(1, n - 1):
                cnf.add(dep1[t + 1], -eq_cc2, -d_le[t + 2][q], d_le[t][q - 1])

            same2 = cnf.new_var()
            cnf.add(-eq_cc2, -eq_dd2, same2)
            cnf.add(-same2, dc[t])
            cnf.add(-same2, cd[t])
            cnf.add(-same2, -d_le[t][0])
            cnf.add(-same2, c_le[t][n - 2])
            for q in range(1, n - 1):
                cnf.add(-same2, -d_le[t][q], c_le[t][q - 1])

            cnf.add(-dc[t], -eq_cc2, -eq_dd[t + 1])
            cnf.add(-cd[t], -eq_dd2, -eq_cc[t + 1])
            cnf.add(-eq_cc[t], -dc[t + 1], -eq_dd2)
            cnf.add(-eq_dd[t], -cd[t + 1], -eq_cc2)
            cnf.add(-eq_cc[t], -eq_dd[t + 1], -dc2)
            cnf.add(-eq_dd[t], -eq_cc[t + 1], -cd2)

    meta = {
        "n": n,
        "T": T,
        "transposed": transposed,
        "active": active,
        "ctrl": ctrl,
        "targ": targ,
    }
    return cnf.nvars, cnf.clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    pos = {lit for lit in model_lits if lit > 0}
    gates: list[list[int]] = []
    for t in range(meta["T"]):
        if meta["active"][t] not in pos:
            continue
        c = next(q for q, v in enumerate(meta["ctrl"][t]) if v in pos)
        d = next(q for q, v in enumerate(meta["targ"][t]) if v in pos)
        gates.append([c, d])
    if meta["transposed"]:
        gates = [[d, c] for c, d in reversed(gates)]
    return {"gates": gates}
