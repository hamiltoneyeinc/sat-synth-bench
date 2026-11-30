"""SAT encoder for Reversible Clifford CNOT Exact Synthesis (clifford_cnot_synth)."""


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = int(instance["n_qubits"])
    target = [[int(x) & 1 for x in row] for row in instance["target"]]
    T = int(instance["budget"])

    if T < 0:
        return 1, [[1], [-1]], {"ctrl": [], "targ": []}
    if n == 0:
        return 1, [[1]], {"ctrl": [], "targ": []}

    nvars = 0
    clauses: list[list[int]] = []
    CONST_TRUE = 1 << 30
    CONST_FALSE = -CONST_TRUE

    def new_var() -> int:
        nonlocal nvars
        nvars += 1
        return nvars

    def add_clause(lits: list[int]) -> None:
        out: list[int] = []
        seen: set[int] = set()
        for lit in lits:
            if lit == CONST_TRUE:
                return
            if lit == CONST_FALSE:
                continue
            if -lit in seen:
                return
            if lit not in seen:
                seen.add(lit)
                out.append(lit)
        if not out:
            v = 1 if nvars >= 1 else new_var()
            clauses.append([v])
            clauses.append([-v])
            return
        clauses.append(out)

    # Budget 0: direct equality between I_n and target
    if T == 0:
        for r in range(n):
            for c in range(n):
                v = new_var()
                clauses.append([v] if r == c else [-v])
                clauses.append([v] if target[r][c] else [-v])
        return nvars, clauses, {"ctrl": [], "targ": []}

    def build_ge_ladder(vec: list[int], top_var: int) -> list[int]:
        """Exact suffix-OR ladder ge[k] <=> OR(vec[k..n-1]) with AMO(vec)."""
        ge = [0] * n
        ge[0] = top_var
        ge[n - 1] = vec[n - 1]
        for k in range(1, n - 1):
            ge[k] = new_var()
        for k in range(n - 1):
            add_clause([-vec[k], ge[k]])
            add_clause([-ge[k + 1], ge[k]])
            add_clause([-ge[k], vec[k], ge[k + 1]])
            add_clause([-vec[k], -ge[k + 1]])
        return ge

    def at_most_k(xs: list[int], k: int) -> None:
        """Triangular Sinz sequential counter for sum(xs) <= k."""
        m = len(xs)
        if k >= m:
            return
        if k <= 0:
            for x in xs:
                add_clause([-x])
            return
        if k == m - 1:
            add_clause([-x for x in xs])
            return
        prev = [xs[0]]
        for i in range(1, m - 1):
            jmax = i if i < k else k - 1
            cur = [new_var() for _ in range(jmax + 1)]
            add_clause([-xs[i], cur[0]])
            add_clause([-prev[0], cur[0]])
            for j in range(1, jmax + 1):
                if j < len(prev):
                    add_clause([-prev[j], cur[j]])
                add_clause([-xs[i], -prev[j - 1], cur[j]])
            if i >= k:
                add_clause([-xs[i], -prev[k - 1]])
            prev = cur
        add_clause([-xs[m - 1], -prev[k - 1]])

    # 1. Gate selection variables: one-hot ctrl[t], targ[t] when active[t], all-zero when inactive
    ctrl = [[new_var() for _ in range(n)] for _ in range(T)]
    targ = [[new_var() for _ in range(n)] for _ in range(T)]
    active: list[int] = []
    ctrl_ge: list[list[int]] = []
    targ_ge: list[list[int]] = []

    for t in range(T):
        if n == 1:
            act = targ[t][0]
            active.append(act)
            ctrl_ge.append([ctrl[t][0]])
            targ_ge.append([targ[t][0]])
            add_clause([-ctrl[t][0], targ[t][0]])
            add_clause([ctrl[t][0], -targ[t][0]])
            add_clause([-ctrl[t][0], -targ[t][0]])
        else:
            act = new_var()
            active.append(act)
            ctrl_ge.append(build_ge_ladder(ctrl[t], act))
            targ_ge.append(build_ge_ladder(targ[t], act))
            for i in range(n):
                add_clause([-ctrl[t][i], -targ[t][i]])

    # Push all no-ops to the suffix: active[t+1] => active[t]
    for t in range(T - 1):
        add_clause([-active[t + 1], active[t]])

    # 2. State matrices M[0..T] (M[0] = I_n, M[T] = target folded as constants)
    M: list[list[list[int]]] = [
        [[CONST_TRUE if r == c else CONST_FALSE for c in range(n)] for r in range(n)]
    ]
    for _ in range(1, T):
        M.append([[new_var() for _ in range(n)] for _ in range(n)])
    M.append([[CONST_TRUE if target[r][c] else CONST_FALSE for c in range(n)] for r in range(n)])

    # After 0 or 1 CNOT from I_n, diagonal entries of M[1] are always 1
    if T >= 2:
        for r in range(n):
            add_clause([M[1][r][r]])

    # 3. Factored control-row mux X[t][j]: equals M[t][c][j] (= M[t+1][c][j]) when ctrl[t][c]
    # At t = 0, M[0] = I_n so X[0][j] == ctrl[0][j] directly
    X: list[list[int]] = [ctrl[0]]
    for t in range(1, T):
        xt = [new_var() for _ in range(n)]
        X.append(xt)
        for j in range(n):
            add_clause([active[t], -xt[j]])
        add_clause([-active[t]] + xt)

    # 4. O(n^2)-per-step transition clauses with prime-implicate XOR+frame & bidirectional ctrl links
    for t in range(T):
        if t >= 1:
            for c in range(n):
                cc = ctrl[t][c]
                for j in range(n):
                    add_clause([-cc, -X[t][j], M[t][c][j]])
                    add_clause([-cc, X[t][j], -M[t][c][j]])
        for c in range(n):
            cc = ctrl[t][c]
            for j in range(n):
                add_clause([-cc, -X[t][j], M[t + 1][c][j]])
                add_clause([-cc, X[t][j], -M[t + 1][c][j]])
        for r in range(n):
            p = targ[t][r]
            for j in range(n):
                x = X[t][j]
                a = M[t][r][j]
                b = M[t + 1][r][j]
                add_clause([p, -a, b])
                add_clause([p, a, -b])
                add_clause([x, -a, b])
                add_clause([x, a, -b])
                add_clause([-p, -x, -a, -b])
                add_clause([-p, -x, a, b])

    # Every intermediate matrix M[t] is invertible over GF(2): no zero row or zero column
    for t in range(1, T):
        for r in range(n):
            add_clause(M[t][r])
        for j in range(n):
            add_clause([M[t][r][j] for r in range(n)])

    # 5. Reachability & cardinality lower bounds (rows modified & controls used)
    if n >= 2:
        # 5a. Backward row-target reachability: need_end[t][r] <=> OR_{s=t}^{T-1} targ[s][r]
        need_end: list[list[int]] = [[] for _ in range(T)]
        need_end[T - 1] = targ[T - 1]
        for t in range(T - 2, -1, -1):
            rv = [new_var() for _ in range(n)]
            need_end[t] = rv
            for r in range(n):
                add_clause([-targ[t][r], rv[r]])
                add_clause([-need_end[t + 1][r], rv[r]])
                add_clause([-rv[r], targ[t][r], need_end[t + 1][r]])
        for r in range(n):
            if any(target[r][j] != (1 if r == j else 0) for j in range(n)):
                add_clause([need_end[0][r]])
        for t in range(1, T):
            for r in range(n):
                ne = need_end[t][r]
                for j in range(n):
                    add_clause([M[t][r][j], ne] if target[r][j] else [-M[t][r][j], ne])
        for t in range(max(0, T - n + 1), T - 1):
            at_most_k(need_end[t], T - t)

        # 5b. Forward row-target reachability: used_start[t][r] <=> OR_{s=0}^{t-1} targ[s][r]
        us_lim = min(T - 1, n - 1)
        if us_lim >= 2:
            used_start: list[list[int]] = [[] for _ in range(us_lim + 1)]
            used_start[1] = targ[0]
            for t in range(2, us_lim + 1):
                rv = [new_var() for _ in range(n)]
                used_start[t] = rv
                for r in range(n):
                    add_clause([-targ[t - 1][r], rv[r]])
                    add_clause([-used_start[t - 1][r], rv[r]])
                    add_clause([-rv[r], targ[t - 1][r], used_start[t - 1][r]])
                for r in range(n):
                    us = rv[r]
                    for j in range(n):
                        add_clause([M[t][r][j], us] if r == j else [-M[t][r][j], us])
                at_most_k(rv, t)

        # 5c. Forward control-column reachability: ctrl_used[t][c] <=> OR_{s=0}^{t-1} ctrl[s][c]
        ctrl_used: list[list[int]] = [[] for _ in range(T + 1)]
        ctrl_used[1] = ctrl[0]
        for t in range(2, T + 1):
            cv = [new_var() for _ in range(n)]
            ctrl_used[t] = cv
            for c in range(n):
                add_clause([-ctrl[t - 1][c], cv[c]])
                add_clause([-ctrl_used[t - 1][c], cv[c]])
                add_clause([-cv[c], ctrl[t - 1][c], ctrl_used[t - 1][c]])
        for c in range(n):
            if any(target[r][c] != (1 if r == c else 0) for r in range(n)):
                add_clause([ctrl_used[T][c]])
        for t in range(2, T):
            for c in range(n):
                cu = ctrl_used[t][c]
                for r in range(n):
                    add_clause([M[t][r][c], cu] if r == c else [-M[t][r][c], cu])
        for t in range(2, min(T, n - 1) + 1):
            at_most_k(ctrl_used[t], t)

    # 6. Canonical minimum-length (targ, ctrl)-lexicographic symmetry breaking
    if n >= 2 and T >= 2:
        same_targ = [new_var() for _ in range(T - 1)]
        same_ctrl = [new_var() for _ in range(T - 1)]
        dep_cr = [new_var() for _ in range(T - 1)]
        dep_rc = [new_var() for _ in range(T - 1)]
        noncomm = [new_var() for _ in range(T - 1)]
        for t in range(T - 1):
            st, sc = same_targ[t], same_ctrl[t]
            dcr, drc, nc = dep_cr[t], dep_rc[t], noncomm[t]
            for i in range(n):
                add_clause([-targ[t][i], -targ[t + 1][i], st])
                add_clause([-ctrl[t][i], -ctrl[t + 1][i], sc])
                add_clause([-targ[t][i], -ctrl[t + 1][i], dcr])
                add_clause([-dcr, -targ[t][i], ctrl[t + 1][i]])
                add_clause([-dcr, targ[t][i], -ctrl[t + 1][i]])
                add_clause([-ctrl[t][i], -targ[t + 1][i], drc])
                add_clause([-drc, -ctrl[t][i], targ[t + 1][i]])
                add_clause([-drc, ctrl[t][i], -targ[t + 1][i]])
            # Same target => strictly increasing control (commutation + self-cancellation)
            add_clause([-st, -ctrl[t][n - 1]])
            for c in range(n - 1):
                add_clause([-st, -ctrl_ge[t][c], ctrl_ge[t + 1][c + 1]])
            # Decreasing target (r_t > r_{t+1}) while active[t+1] => must not commute
            add_clause([-nc, -active[t + 1], dcr, drc])
            for k in range(1, n):
                add_clause([-targ_ge[t][k], targ_ge[t + 1][k], nc])

        # Distance-2 repetition elimination + all 6 Steinberg 3-to-2 triangle reductions
        if T >= 3:
            for t in range(T - 2):
                eq_c2 = new_var()
                eq_r2 = new_var()
                dcr2 = new_var()
                drc2 = new_var()
                for i in range(n):
                    add_clause([-ctrl[t][i], -ctrl[t + 2][i], eq_c2])
                    add_clause([-targ[t][i], -targ[t + 2][i], eq_r2])
                    add_clause([-targ[t][i], -ctrl[t + 2][i], dcr2])
                    add_clause([-ctrl[t][i], -targ[t + 2][i], drc2])
                add_clause([-eq_c2, -eq_r2, dep_cr[t]])
                add_clause([-eq_c2, -eq_r2, dep_rc[t]])
                add_clause([-eq_c2, -eq_r2, -targ[t][n - 1]])
                for k in range(n - 1):
                    add_clause([-eq_c2, -eq_r2, -targ_ge[t][k], ctrl_ge[t][k + 1]])
                add_clause([-dep_cr[t], -eq_c2, -same_targ[t + 1]])
                add_clause([-dep_rc[t], -eq_r2, -same_ctrl[t + 1]])
                add_clause([-same_ctrl[t], -eq_r2, -dep_cr[t + 1]])
                add_clause([-same_targ[t], -eq_c2, -dep_rc[t + 1]])
                add_clause([-same_ctrl[t], -same_targ[t + 1], -dcr2])
                add_clause([-same_targ[t], -same_ctrl[t + 1], -drc2])

    return nvars, clauses, {"ctrl": ctrl, "targ": targ}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    true_vars = {lit for lit in model_lits if lit > 0}
    gates: list[list[int]] = []
    for c_row, t_row in zip(meta["ctrl"], meta["targ"]):
        c_idx = -1
        for i, v in enumerate(c_row):
            if v in true_vars:
                c_idx = i
                break
        if c_idx == -1:
            continue
        t_idx = -1
        for i, v in enumerate(t_row):
            if v in true_vars:
                t_idx = i
                break
        if t_idx != -1:
            gates.append([c_idx, t_idx])
    return {"gates": gates}
