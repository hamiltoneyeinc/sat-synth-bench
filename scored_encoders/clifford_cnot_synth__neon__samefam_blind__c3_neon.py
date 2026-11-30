"""Sound, high-performance SAT encoder for exact Clifford CNOT synthesis."""


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = int(instance["n_qubits"])
    target = [[int(x) & 1 for x in row] for row in instance["target"]]
    T = int(instance["budget"])

    empty_meta = {"a_vars": [], "c_vars": [], "r_vars": []}
    if T < 0:
        return 1, [[1], [-1]], empty_meta
    if n == 0:
        return 1, [[1]], empty_meta

    TRUE_LIT = 1
    FALSE_LIT = -1
    nvars = 1
    clauses: list[list[int]] = [[TRUE_LIT]]

    def new_var() -> int:
        nonlocal nvars
        nvars += 1
        return nvars

    def add_clause(lits: list[int]) -> None:
        seen: set[int] = set()
        out: list[int] = []
        for lit in lits:
            if lit == TRUE_LIT:
                return
            if lit == FALSE_LIT:
                continue
            if -lit in seen:
                return
            if lit not in seen:
                seen.add(lit)
                out.append(lit)
        clauses.append(out if out else [FALSE_LIT])

    if T == 0:
        for i in range(n):
            for j in range(n):
                if target[i][j] != (1 if i == j else 0):
                    add_clause([FALSE_LIT])
        return nvars, clauses, empty_meta

    def encode_amo_sinz(xs: list[int], guard: int | None = None) -> list[int]:
        m = len(xs)
        if m <= 1:
            return list(xs)
        s = [xs[0]]
        for i in range(1, m - 1):
            si = new_var()
            s.append(si)
            add_clause([-xs[i], si])
            add_clause([-s[i - 1], si])
            add_clause([-s[i - 1], -xs[i]])
            if guard is not None:
                add_clause([-si, guard])
        add_clause([-s[-1], -xs[-1]])
        return s

    def encode_at_most_k(xs: list[int], k: int) -> None:
        m = len(xs)
        if k >= m:
            return
        if k <= 0:
            for x in xs:
                add_clause([-x])
            return
        if k == 1:
            encode_amo_sinz(xs)
            return
        prev = [xs[0]]
        for i in range(1, m - 1):
            jmax = min(i, k - 1)
            curr = [new_var() for _ in range(jmax + 1)]
            add_clause([-xs[i], curr[0]])
            add_clause([-prev[0], curr[0]])
            for j in range(1, jmax + 1):
                if j < len(prev):
                    add_clause([-prev[j], curr[j]])
                add_clause([-xs[i], -prev[j - 1], curr[j]])
            if i >= k:
                add_clause([-xs[i], -prev[k - 1]])
            prev = curr
        add_clause([-xs[-1], -prev[k - 1]])

    # Active flags, control/target one-hot vectors, and Sinz prefixes.
    a = [new_var() for _ in range(T)]
    c = [[new_var() for _ in range(n)] for _ in range(T)]
    r = [[new_var() for _ in range(n)] for _ in range(T)]
    sc: list[list[int]] = []
    sr: list[list[int]] = []

    for t in range(T):
        if t > 0:
            add_clause([-a[t], a[t - 1]])
        add_clause([-a[t], *c[t]])
        add_clause([-a[t], *r[t]])
        for i in range(n):
            add_clause([-c[t][i], a[t]])
            add_clause([-r[t][i], a[t]])
            add_clause([-c[t][i], -r[t][i]])
        sc.append(encode_amo_sinz(c[t], a[t]))
        sr.append(encode_amo_sinz(r[t], a[t]))

    diff_rows = [
        i for i in range(n) if any(target[i][j] != (1 if i == j else 0) for j in range(n))
    ]
    diff_cols = [
        j for j in range(n) if any(target[i][j] != (1 if i == j else 0) for i in range(n))
    ]
    for t in range(min(T, max(len(diff_rows), len(diff_cols)))):
        add_clause([a[t]])

    # Intermediate matrices M[1..T-1] and constant boundary M[T] = target.
    M: list[list[list[int]]] = [[] for _ in range(T + 1)]
    for t in range(1, T):
        mat = []
        for i in range(n):
            row = []
            for j in range(n):
                row.append(TRUE_LIT if (t == 1 and i == j) else new_var())
            mat.append(row)
        M[t] = mat
    M[T] = [[TRUE_LIT if target[i][j] else FALSE_LIT for j in range(n)] for i in range(n)]

    # Step t = 0 transition from M[0] = I_n to M[1].
    for i in range(n):
        add_clause([M[1][i][i]])
        for j in range(n):
            if i != j:
                mij = M[1][i][j]
                add_clause([-mij, r[0][i]])
                add_clause([-mij, c[0][j]])
                add_clause([-r[0][i], -c[0][j], mij])

    # Steps t = 1..T-1 factored transitions via control row vector C[t].
    for t in range(1, T):
        ctrl_row = [new_var() for _ in range(n)]
        add_clause([-a[t], *ctrl_row])
        for j in range(n):
            add_clause([-ctrl_row[j], a[t]])
        Mt = M[t]
        Mt1 = M[t + 1]
        for i in range(n):
            ci = c[t][i]
            ri = r[t][i]
            for j in range(n):
                cj = ctrl_row[j]
                x = Mt[i][j]
                y = Mt1[i][j]
                # Control row copy (forward and backward for stronger UP).
                add_clause([-ci, -cj, x])
                add_clause([-ci, cj, -x])
                add_clause([-ci, -cj, y])
                add_clause([-ci, cj, -y])
                # Frame axiom for non-target rows.
                add_clause([ri, -x, y])
                add_clause([ri, x, -y])
                # Target row XOR update: y = x ^ cj.
                add_clause([-ri, -x, -cj, -y])
                add_clause([-ri, -x, cj, y])
                add_clause([-ri, x, -cj, y])
                add_clause([-ri, x, cj, -y])

    # Every intermediate state M[t] is invertible, so all rows and cols are non-zero.
    for t in range(1, T):
        for i in range(n):
            add_clause(M[t][i])
            add_clause([M[t][k][i] for k in range(n)])

    # Suffix target reachability: has_r_after[t][i] <=> OR_{tau=t..T-1} r[tau][i].
    has_r_after: list[list[int]] = [[] for _ in range(T)]
    has_r_after[T - 1] = list(r[T - 1])
    for t in range(T - 2, -1, -1):
        row = []
        for i in range(n):
            v = new_var()
            row.append(v)
            add_clause([-r[t][i], v])
            add_clause([-has_r_after[t + 1][i], v])
            add_clause([-v, r[t][i], has_r_after[t + 1][i]])
        has_r_after[t] = row
    for i in diff_rows:
        add_clause([has_r_after[0][i]])
    for t in range(1, T):
        for i in range(n):
            hi = has_r_after[t][i]
            for j in range(n):
                add_clause([M[t][i][j] if target[i][j] else -M[t][i][j], hi])
    for t in range(0, T - 1):
        if T - t < n:
            encode_at_most_k(has_r_after[t], T - t)

    # Prefix target reachability: has_r_before[t][i] <=> OR_{tau=0..t-1} r[tau][i].
    if T >= 2:
        has_r_before: list[list[int]] = [[] for _ in range(T)]
        has_r_before[1] = list(r[0])
        for t in range(2, T):
            row = []
            for i in range(n):
                v = new_var()
                row.append(v)
                add_clause([-r[t - 1][i], v])
                add_clause([-has_r_before[t - 1][i], v])
                add_clause([-v, r[t - 1][i], has_r_before[t - 1][i]])
            has_r_before[t] = row
            for i in range(n):
                hi = has_r_before[t][i]
                for j in range(n):
                    add_clause([M[t][i][j] if i == j else -M[t][i][j], hi])
            if t < n:
                encode_at_most_k(has_r_before[t], t)

    # Prefix control reachability: has_c_before[t][j] <=> OR_{tau=0..t-1} c[tau][j].
    has_c_before: list[list[int]] = [[] for _ in range(T + 1)]
    has_c_before[1] = list(c[0])
    for t in range(2, T + 1):
        row = []
        for j in range(n):
            v = new_var()
            row.append(v)
            add_clause([-c[t - 1][j], v])
            add_clause([-has_c_before[t - 1][j], v])
            add_clause([-v, c[t - 1][j], has_c_before[t - 1][j]])
        has_c_before[t] = row
        if t < T:
            for i in range(n):
                for j in range(n):
                    add_clause([M[t][i][j] if i == j else -M[t][i][j], has_c_before[t][j]])
        if t < n:
            encode_at_most_k(has_c_before[t], t)
    for j in diff_cols:
        add_clause([has_c_before[T][j]])

    # Sound canonical symmetry breaking: minimum-length, lex-min on (ctrl, targ).
    if n >= 2 and T >= 2:
        eq_cc1 = [new_var() for _ in range(T - 1)]
        for t in range(T - 1):
            for i in range(n):
                add_clause([-c[t][i], -c[t + 1][i], eq_cc1[t]])
                for j in range(i):
                    add_clause([-c[t][i], -c[t + 1][j], r[t][j], r[t + 1][i]])
            add_clause([-eq_cc1[t], -r[t + 1][0]])
            for k in range(1, n):
                add_clause([-eq_cc1[t], -r[t + 1][k], sr[t][k - 1]])

        # Long-range commutation slide and blocking indicators (exact trace lex-min).
        W = 16
        blk_c: dict[tuple[int, int], int] = {}
        blk_r: dict[tuple[int, int], int] = {}
        for t2 in range(1, T):
            t_lo = max(0, t2 - W)
            prev_slide = a[t2]
            for t1 in range(t2 - 1, t_lo - 1, -1):
                bc = new_var()
                br = new_var()
                blk_c[(t2, t1)] = bc
                blk_r[(t2, t1)] = br
                need_fwd = (t2 - t1) <= 2
                for i in range(n):
                    add_clause([-bc, -c[t2][i], r[t1][i]])
                    add_clause([-br, -r[t2][i], c[t1][i]])
                    if need_fwd:
                        add_clause([-r[t1][i], -c[t2][i], bc])
                        add_clause([-c[t1][i], -r[t2][i], br])
                if t2 >= 2:
                    sl = new_var()
                    add_clause([-prev_slide, bc, br, sl])
                    if t1 <= t2 - 2:
                        for k in range(n - 1):
                            add_clause([-sl, -c[t2][k], sc[t1][k]])
                        seq_c = new_var()
                        for i in range(n):
                            add_clause([-sl, -c[t1][i], -c[t2][i], seq_c])
                        add_clause([-seq_c, -r[t2][0]])
                        for k in range(1, n):
                            add_clause([-seq_c, -r[t2][k], sr[t1][k - 1]])
                    prev_slide = sl

        # 3-gate triangle reductions, g_t = g_{t+2} classification, and SWAP canonical form.
        if T >= 3:
            eq_rr1 = [new_var() for _ in range(T - 1)]
            for t in range(T - 1):
                for i in range(n):
                    add_clause([-r[t][i], -r[t + 1][i], eq_rr1[t]])

            for t in range(T - 2):
                eq_cc2 = new_var()
                eq_rr2 = new_var()
                gt_cr = new_var()
                for i in range(n):
                    add_clause([-c[t][i], -c[t + 2][i], eq_cc2])
                    add_clause([-r[t][i], -r[t + 2][i], eq_rr2])
                for k in range(1, n):
                    add_clause([-c[t][k], -sr[t][k - 1], gt_cr])

                # Six permutations of {(a,b), (b,c), (a,c)} all reduce to length 2.
                rc1 = blk_c[(t + 1, t)]
                rc2 = blk_c[(t + 2, t)]
                cr1 = blk_r[(t + 1, t)]
                cr2 = blk_r[(t + 2, t)]
                rc1_next = blk_c[(t + 2, t + 1)]
                cr1_next = blk_r[(t + 2, t + 1)]
                add_clause([-eq_cc2, -rc1, -eq_rr1[t + 1]])
                add_clause([-eq_cc1[t], -rc2, -eq_rr1[t + 1]])
                add_clause([-eq_cc1[t], -eq_rr2, -rc1_next])
                add_clause([-cr1, -eq_rr2, -eq_cc1[t + 1]])
                add_clause([-cr2, -eq_rr1[t], -eq_cc1[t + 1]])
                add_clause([-eq_cc2, -eq_rr1[t], -cr1_next])

                # If g_t == g_{t+2}, canonical form forces g_{t+1} == (r_t, c_t) and c_t < r_t.
                for i in range(n):
                    add_clause([-eq_cc2, -eq_rr2, -c[t][i], r[t + 1][i]])
                    add_clause([-eq_cc2, -eq_rr2, -r[t][i], c[t + 1][i]])
                add_clause([-eq_cc2, -eq_rr2, -gt_cr])

    return nvars, clauses, {"a_vars": a, "c_vars": c, "r_vars": r}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    pos = {lit for lit in model_lits if lit > 0}
    gates: list[list[int]] = []
    for a_v, c_row, r_row in zip(meta["a_vars"], meta["c_vars"], meta["r_vars"]):
        if a_v not in pos:
            continue
        ctrl = next(i for i, v in enumerate(c_row) if v in pos)
        targ = next(i for i, v in enumerate(r_row) if v in pos)
        gates.append([ctrl, targ])
    return {"gates": gates}
