"""Sound, high-performance SAT encoder for exact Clifford CNOT synthesis."""


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    """Encode clifford_cnot_synth into an equisatisfiable CNF."""
    n = int(instance["n_qubits"])
    raw_target = instance["target"]
    budget = int(instance["budget"])

    if budget < 0:
        return 1, [[1], [-1]], {"mode": "unsat"}
    if n == 0:
        return 1, [[1]], {"mode": "empty"}
    if n == 1:
        if raw_target[0][0] == 1:
            return 1, [[1]], {"mode": "empty"}
        return 1, [[1], [-1]], {"mode": "unsat"}

    nvars = 0
    clauses: list[list[int]] = []

    def new_var() -> int:
        nonlocal nvars
        nvars += 1
        return nvars

    def neg(x):
        if isinstance(x, bool):
            return not x
        return -x

    def emit(lits) -> None:
        seen = set()
        out = []
        for x in lits:
            if isinstance(x, bool):
                if x:
                    return
                continue
            if -x in seen:
                return
            if x not in seen:
                seen.add(x)
                out.append(x)
        if not out:
            v = new_var()
            clauses.append([v])
            clauses.append([-v])
            return
        clauses.append(out)

    if budget == 0:
        for r in range(n):
            for c in range(n):
                v = new_var()
                ident_bit = 1 if r == c else 0
                emit([v if ident_bit else -v])
                if int(raw_target[r][c]) != ident_bit:
                    emit([v if raw_target[r][c] else -v])
        return nvars, clauses, {"mode": "empty"}

    target = [[1 if raw_target[r][c] else 0 for c in range(n)] for r in range(n)]
    diff_rows = [r for r in range(n) if any(target[r][c] != (1 if r == c else 0) for c in range(n))]
    diff_cols = [c for c in range(n) if any(target[r][c] != (1 if r == c else 0) for r in range(n))]

    # Transpose orientation when target has more modified columns than rows
    # (target = E_k...E_1 iff target^T = E_1^T...E_k^T, tightening backward row bounds).
    transposed = len(diff_cols) > len(diff_rows)
    if transposed:
        target = [[target[r][c] for r in range(n)] for c in range(n)]
        diff_rows, diff_cols = diff_cols, diff_rows

    T = budget
    d_r = len(diff_rows)
    d_c = len(diff_cols)
    lb_r = d_r + (1 if d_r > 0 and all(target[r][r] == 0 for r in diff_rows) else 0)
    lb_c = d_c + (1 if d_c > 0 and all(target[c][c] == 0 for c in diff_cols) else 0)
    lb = max(lb_r, lb_c)

    def ladder_eo(xs: list[int], act: int) -> list[int]:
        """Encode (act -> EO(xs)) and (~act -> all ~xs); return suffix-OR vars."""
        pref = [0] * n
        pref[0] = act
        pref[n - 1] = xs[n - 1]
        for q in range(1, n - 1):
            pref[q] = new_var()
        for q in range(n - 1):
            emit([-xs[q], pref[q]])
            emit([-pref[q + 1], pref[q]])
            emit([-pref[q], xs[q], pref[q + 1]])
            emit([-xs[q], -pref[q + 1]])
        return pref

    def add_at_most_k(xs: list[int], k: int) -> None:
        """Sinz sequential counter for sum(xs) <= k."""
        m = len(xs)
        if k >= m:
            return
        if k <= 0:
            for x in xs:
                emit([-x])
            return
        prev = [xs[0]]
        for i in range(1, m - 1):
            lim = min(i + 1, k)
            cur = [new_var() for _ in range(lim)]
            emit([-xs[i], cur[0]])
            emit([-prev[0], cur[0]])
            for j in range(1, lim):
                if j < len(prev):
                    emit([-prev[j], cur[j]])
                emit([-xs[i], -prev[j - 1], cur[j]])
            if i >= k:
                emit([-xs[i], -prev[k - 1]])
            prev = cur
        emit([-xs[m - 1], -prev[k - 1]])

    # 1. Gate selection variables per step t = 0..T-1.
    active = [new_var() for _ in range(T)]
    ctrl = [[new_var() for _ in range(n)] for _ in range(T)]
    targ = [[new_var() for _ in range(n)] for _ in range(T)]
    cp: list[list[int]] = []
    tp: list[list[int]] = []

    for t in range(T):
        if t < min(T, lb):
            emit([active[t]])
        if t > 0:
            emit([-active[t], active[t - 1]])
        cp.append(ladder_eo(ctrl[t], active[t]))
        tp.append(ladder_eo(targ[t], active[t]))
        for q in range(n):
            emit([-ctrl[t][q], -targ[t][q]])

    # 2. State matrices M[0..T] (M[0]=I and M[T]=target substituted as constants).
    M = [[[r == c for c in range(n)] for r in range(n)]]
    for _ in range(1, T):
        M.append([[new_var() for _ in range(n)] for _ in range(n)])
    M.append([[bool(target[r][c]) for c in range(n)] for r in range(n)])

    if T >= 2:
        for r in range(n):
            emit([M[1][r][r]])

    # 3. Factored O(n^2) per-step transitions via control-row selector crow[t].
    for t in range(T):
        if t == 0:
            crow_t = ctrl[0]
        else:
            crow_t = [new_var() for _ in range(n)]
            emit([-active[t]] + crow_t)
            for c in range(n):
                cc = ctrl[t][c]
                row_cur = M[t][c]
                row_nxt = M[t + 1][c]
                for j in range(n):
                    emit([-cc, -row_cur[j], crow_t[j]])
                    emit([-cc, row_cur[j], -crow_t[j]])
                    emit([-cc, neg(row_nxt[j]), crow_t[j]])
                    emit([-cc, row_nxt[j], -crow_t[j]])

        for r in range(n):
            tr = targ[t][r]
            row_a = M[t][r]
            row_b = M[t + 1][r]
            for j in range(n):
                a = row_a[j]
                b = row_b[j]
                k = crow_t[j]
                emit([tr, neg(a), b])
                emit([tr, a, neg(b)])
                emit([-tr, neg(a), -k, neg(b)])
                emit([-tr, neg(a), k, b])
                emit([-tr, a, -k, b])
                emit([-tr, a, k, neg(b)])

    # Nonzero row and column invariants on invertible intermediate matrices.
    for t in range(1, T):
        for r in range(n):
            emit(M[t][r])
        for c in range(n):
            emit([M[t][r][c] for r in range(n)])

    # 4. Forward & backward reachability tracking + cardinality bounds.
    targ_before: list[list[int]] = [[]] * (T + 1)
    ctrl_before: list[list[int]] = [[]] * (T + 1)
    targ_before[1] = targ[0]
    ctrl_before[1] = ctrl[0]
    for t in range(2, T + 1):
        tb_t = [new_var() for _ in range(n)]
        cb_t = [new_var() for _ in range(n)]
        for q in range(n):
            emit([-targ_before[t - 1][q], tb_t[q]])
            emit([-targ[t - 1][q], tb_t[q]])
            emit([-tb_t[q], targ_before[t - 1][q], targ[t - 1][q]])
            emit([-ctrl_before[t - 1][q], cb_t[q]])
            emit([-ctrl[t - 1][q], cb_t[q]])
            emit([-cb_t[q], ctrl_before[t - 1][q], ctrl[t - 1][q]])
        targ_before[t] = tb_t
        ctrl_before[t] = cb_t

    for t in range(1, T):
        for r in range(n):
            for c in range(n):
                if t >= 2:
                    emit([M[t][r][c] if r == c else -M[t][r][c], targ_before[t][r]])
                if not (t == 1 and r == c):
                    emit([M[t][r][c] if r == c else -M[t][r][c], ctrl_before[t][c]])
    for r in diff_rows:
        emit([targ_before[T][r]])
    for c in diff_cols:
        emit([ctrl_before[T][c]])
    for t in range(2, min(T, n - 1) + 1):
        add_at_most_k(targ_before[t], t)
        add_at_most_k(ctrl_before[t], t)

    if T >= 2:
        targ_after: list[list[int]] = [[]] * T
        targ_after[T - 1] = targ[T - 1]
        for t in range(T - 2, 0, -1):
            ta_t = [new_var() for _ in range(n)]
            for q in range(n):
                emit([-targ[t][q], ta_t[q]])
                emit([-targ_after[t + 1][q], ta_t[q]])
                emit([-ta_t[q], targ[t][q], targ_after[t + 1][q]])
            targ_after[t] = ta_t
            for r in range(n):
                for j in range(n):
                    emit([M[t][r][j] if target[r][j] else -M[t][r][j], ta_t[r]])
        for t in range(max(1, T - n + 1), T - 1):
            add_at_most_k(targ_after[t], T - t)

    # 5. Sound canonical symmetry breaking for the unique min-length lex-smallest circuit C*.
    sc = [new_var() for _ in range(max(0, T - 1))]
    st = [new_var() for _ in range(max(0, T - 1))]
    tc = [new_var() for _ in range(max(0, T - 1))]
    ct = [new_var() for _ in range(max(0, T - 1))]

    for t in range(T - 1):
        # Adjacent commutation: c_t > c_{t+1} requires non-commutation (r_t=c_{t+1} or c_t=r_{t+1}).
        for c1 in range(1, n):
            for c2 in range(c1):
                emit([-ctrl[t][c1], -ctrl[t + 1][c2], targ[t][c2], targ[t + 1][c1]])
        # Same control => r_t < r_{t+1}; same target => c_t < c_{t+1}.
        emit([-tc[t], active[t + 1]])
        emit([-ct[t], active[t + 1]])
        for q in range(n):
            emit([-ctrl[t][q], -ctrl[t + 1][q], sc[t]])
            emit([-targ[t][q], -targ[t + 1][q], st[t]])
            emit([-targ[t][q], -ctrl[t + 1][q], tc[t]])
            emit([-tc[t], -targ[t][q], ctrl[t + 1][q]])
            emit([-ctrl[t][q], -targ[t + 1][q], ct[t]])
            emit([-ct[t], -ctrl[t][q], targ[t + 1][q]])
        emit([-sc[t], -targ[t][n - 1]])
        emit([-st[t], -ctrl[t][n - 1]])
        for q in range(n - 1):
            emit([-sc[t], -targ[t][q], tp[t + 1][q + 1]])
            emit([-st[t], -ctrl[t][q], cp[t + 1][q + 1]])

    # Distance-2 same-gate theorem (forces canonical SWAP with c < r) + 6 triangle 3->2 rules.
    sc2 = [new_var() for _ in range(max(0, T - 2))]
    st2 = [new_var() for _ in range(max(0, T - 2))]
    tc2 = [new_var() for _ in range(max(0, T - 2))]
    ct2 = [new_var() for _ in range(max(0, T - 2))]

    for t in range(T - 2):
        emit([-tc2[t], active[t + 2]])
        emit([-ct2[t], active[t + 2]])
        for q in range(n):
            emit([-ctrl[t][q], -ctrl[t + 2][q], sc2[t]])
            emit([-targ[t][q], -targ[t + 2][q], st2[t]])
            emit([-targ[t][q], -ctrl[t + 2][q], tc2[t]])
            emit([-tc2[t], -targ[t][q], ctrl[t + 2][q]])
            emit([-ctrl[t][q], -targ[t + 2][q], ct2[t]])
            emit([-ct2[t], -ctrl[t][q], targ[t + 2][q]])
            emit([-sc2[t], -st2[t], -ctrl[t][q], targ[t + 1][q]])
            emit([-sc2[t], -st2[t], -targ[t][q], ctrl[t + 1][q]])
        emit([-sc2[t], -st2[t], -ctrl[t][n - 1]])
        for q in range(n - 1):
            emit([-sc2[t], -st2[t], -ctrl[t][q], tp[t][q + 1]])
        emit([-sc2[t], -tc[t], -st[t + 1]])
        emit([-sc[t + 1], -ct[t], -st2[t]])
        emit([-sc[t], -tc[t + 1], -st2[t]])
        emit([-sc2[t], -ct[t + 1], -st[t]])
        emit([-sc[t], -tc2[t], -st[t + 1]])
        emit([-sc[t + 1], -ct2[t], -st[t]])

    # Multi-step lex-minimal commutation normal form: if g_j commutes with g_i..g_{j-1}, g_i < g_j.
    max_dist = 16
    for j in range(2, T):
        prev_blk = 0
        i_min = max(0, j - max_dist)
        for i in range(j - 2, i_min - 1, -1):
            blk = new_var()
            if i == j - 2:
                tc_ij, ct_ij, sc_ij = tc2[i], ct2[i], sc2[i]
                emit([-blk, tc[j - 1], ct[j - 1], tc_ij, ct_ij])
            else:
                tc_ij, ct_ij, sc_ij = new_var(), new_var(), new_var()
                emit([-tc_ij, active[j]])
                emit([-ct_ij, active[j]])
                for q in range(n):
                    emit([-tc_ij, -targ[i][q], ctrl[j][q]])
                    emit([-ct_ij, -ctrl[i][q], targ[j][q]])
                    emit([-ctrl[i][q], -ctrl[j][q], sc_ij])
                emit([-blk, prev_blk, tc_ij, ct_ij])
            for q in range(1, n):
                emit([-active[j], -ctrl[i][q], cp[j][q], blk])
            emit([-sc_ij, -targ[i][n - 1], blk])
            for q in range(n - 1):
                emit([-sc_ij, -targ[i][q], tp[j][q + 1], blk])
            prev_blk = blk

    meta = {
        "mode": "full",
        "transposed": transposed,
        "active": active,
        "ctrl": ctrl,
        "targ": targ,
    }
    return nvars, clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    """Decode a SAT model into a sequence of CNOT gates [[ctrl, targ], ...]."""
    if meta.get("mode") != "full":
        return {"gates": []}
    pos = {lit for lit in model_lits if lit > 0}
    active = meta["active"]
    ctrl = meta["ctrl"]
    targ = meta["targ"]
    gates: list[list[int]] = []
    for t in range(len(active)):
        if active[t] not in pos:
            break
        c = next(q for q, v in enumerate(ctrl[t]) if v in pos)
        r = next(q for q, v in enumerate(targ[t]) if v in pos)
        gates.append([c, r])
    if meta.get("transposed"):
        gates = [[r, c] for c, r in reversed(gates)]
    return {"gates": gates}
