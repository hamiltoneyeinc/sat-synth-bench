"""Sound, high-performance SAT encoder for exact Clifford CNOT synthesis."""

from __future__ import annotations


def _neg(lit: int | bool) -> int | bool:
    return (not lit) if type(lit) is bool else -lit


def _invert_gf2(mat: list[list[int]]) -> list[list[int]] | None:
    n = len(mat)
    a = [row[:] for row in mat]
    inv = [[1 if r == c else 0 for c in range(n)] for r in range(n)]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if a[r][col]:
                piv = r
                break
        if piv < 0:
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


def _orient_stats(mat: list[list[int]]) -> tuple[list[int], list[int], list[list[int]], int]:
    n = len(mat)
    diff_rows = [r for r in range(n) if any(mat[r][c] != (1 if r == c else 0) for c in range(n))]
    diff_cols = [c for c in range(n) if any(mat[r][c] != (1 if r == c else 0) for r in range(n))]
    fib = [1, 2]
    while fib[-1] < n:
        fib.append(fib[-1] + fib[-2])
    must: list[list[int]] = [
        diff_rows,
        [r for r in diff_rows if mat[r][r] == 0 or sum(mat[r]) >= 3],
    ]
    for t in range(2, len(fib)):
        mt = [r for r in diff_rows if sum(mat[r]) > fib[t]]
        if not mt:
            break
        must.append(mt)
    lb = max(len(diff_rows), len(diff_cols))
    for t in range(1, len(must)):
        if must[t] and t + len(must[t]) > lb:
            lb = t + len(must[t])
    return diff_rows, diff_cols, must, lb


class _CNF:
    def __init__(self) -> None:
        self.nvars: int = 0
        self.clauses: list[list[int]] = []

    def new_var(self) -> int:
        self.nvars += 1
        return self.nvars

    def emit(self, lits: list[int | bool]) -> None:
        seen: set[int] = set()
        out: list[int] = []
        for x in lits:
            if type(x) is bool:
                if x:
                    return
                continue
            if -x in seen:
                return
            if x not in seen:
                seen.add(x)
                out.append(x)
        if not out:
            if self.nvars == 0:
                self.nvars = 1
            self.clauses.append([1])
            self.clauses.append([-1])
            return
        self.clauses.append(out)

    def eo_gated(self, xs: list[int], act: int) -> list[int]:
        n = len(xs)
        le = [xs[0]] + [self.new_var() for _ in range(n - 2)] + [act]
        for q in range(1, n):
            self.emit([-le[q - 1], le[q]])
            self.emit([-xs[q], le[q]])
            self.emit([-xs[q], -le[q - 1]])
            self.emit([-le[q], le[q - 1], xs[q]])
        return le

    def at_most_k(self, xs: list[int], k: int) -> None:
        m = len(xs)
        if k >= m:
            return
        if k <= 0:
            for x in xs:
                self.emit([-x])
            return
        prev = [xs[0]]
        for i in range(1, m - 1):
            lim = i + 1 if i + 1 < k else k
            cur = [self.new_var() for _ in range(lim)]
            self.emit([-xs[i], cur[0]])
            self.emit([-prev[0], cur[0]])
            for j in range(1, lim):
                if j < len(prev):
                    self.emit([-prev[j], cur[j]])
                self.emit([-xs[i], -prev[j - 1], cur[j]])
            if i >= k:
                self.emit([-xs[i], -prev[k - 1]])
            prev = cur
        self.emit([-xs[m - 1], -prev[k - 1]])

    def eq_pair(self, xs: list[int], ys: list[int], act_y: int) -> int:
        v = self.new_var()
        self.emit([-v, act_y])
        for x, y in zip(xs, ys):
            self.emit([-x, -y, v])
            self.emit([-v, -x, y])
            self.emit([-v, -y, x])
        return v


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    """Encode clifford_cnot_synth into an equisatisfiable CNF."""
    n = int(instance["n_qubits"])
    T = int(instance["budget"])
    raw_target = instance["target"]

    if T < 0:
        return 1, [[1], [-1]], {"mode": "empty"}
    if n == 0:
        return 1, [[1]], {"mode": "empty"}

    mat0 = [[int(v) & 1 for v in row] for row in raw_target]
    if n == 1:
        return 1, [[1]] if mat0[0][0] else [[1], [-1]], {"mode": "empty"}

    cnf = _CNF()
    if T == 0:
        for r in range(n):
            for c in range(n):
                v = cnf.new_var()
                cnf.emit([v if r == c else -v])
                cnf.emit([v if mat0[r][c] else -v])
        return cnf.nvars, cnf.clauses, {"mode": "empty"}

    # Evaluate equivalent Klein-group orientations (M, M^T, M^-1, M^-T).
    cands: list[tuple[int, list[list[int]]]] = [
        (0, mat0),
        (1, [[mat0[r][c] for r in range(n)] for c in range(n)]),
    ]
    inv = _invert_gf2(mat0)
    if inv is not None:
        cands.append((2, inv))
        cands.append((3, [[inv[r][c] for r in range(n)] for c in range(n)]))

    best_orient, mat = 0, mat0
    diff_rows: list[int] = []
    diff_cols: list[int] = []
    must: list[list[int]] = []
    best_score = (-1, -1)
    lb = 0
    for orient, m_cand in cands:
        dr, dc, mu, c_lb = _orient_stats(m_cand)
        if c_lb > lb:
            lb = c_lb
        score = (len(dr), sum(len(x) for x in mu[1:]))
        if score > best_score:
            best_score = score
            best_orient, mat, diff_rows, diff_cols, must = orient, m_cand, dr, dc, mu

    # 1. Gate selection variables, prefix-OR ladders, and active compression.
    active = [cnf.new_var() for _ in range(T)]
    ctrl = [[cnf.new_var() for _ in range(n)] for _ in range(T)]
    targ = [[cnf.new_var() for _ in range(n)] for _ in range(T)]
    c_le = [cnf.eo_gated(ctrl[t], active[t]) for t in range(T)]
    d_le = [cnf.eo_gated(targ[t], active[t]) for t in range(T)]

    for t in range(T):
        if t < lb:
            cnf.emit([active[t]])
        if t > 0:
            cnf.emit([-active[t], active[t - 1]])
        for q in range(n):
            cnf.emit([-ctrl[t][q], -targ[t][q]])

    # 2. State matrices M[1..T-1] (M[0] = I_n, M[1][r][r] = True, M[T] = mat).
    M: list[list[list[int | bool]]] = [[]]
    for t in range(1, T):
        if t == 1:
            M.append([[True if r == j else cnf.new_var() for j in range(n)] for r in range(n)])
        else:
            M.append([[cnf.new_var() for _ in range(n)] for _ in range(n)])

    if T == 1:
        for r in range(n):
            if not mat[r][r]:
                cnf.emit([False])
            for j in range(n):
                if r != j:
                    if mat[r][j]:
                        cnf.emit([targ[0][r]])
                        cnf.emit([ctrl[0][j]])
                    else:
                        cnf.emit([-targ[0][r], -ctrl[0][j]])
    else:
        for r in range(n):
            for j in range(n):
                if r != j:
                    m1 = M[1][r][j]
                    cnf.emit([_neg(m1), targ[0][r]])
                    cnf.emit([_neg(m1), ctrl[0][j]])
                    cnf.emit([-targ[0][r], -ctrl[0][j], m1])

        for t in range(1, T - 1):
            crow = [cnf.new_var() for _ in range(n)]
            cnf.emit([-active[t], *crow])
            for j in range(n):
                cnf.emit([-crow[j], active[t]])
            mt, mn = M[t], M[t + 1]
            for c in range(n):
                cc = ctrl[t][c]
                for j in range(n):
                    a, b = mt[c][j], mn[c][j]
                    cnf.emit([-cc, _neg(a), crow[j]])
                    cnf.emit([-cc, a, -crow[j]])
                    cnf.emit([-cc, _neg(b), crow[j]])
                    cnf.emit([-cc, b, -crow[j]])
            for r in range(n):
                tr = targ[t][r]
                for j in range(n):
                    a, b, k = mt[r][j], mn[r][j], crow[j]
                    cnf.emit([tr, _neg(a), b])
                    cnf.emit([tr, a, _neg(b)])
                    cnf.emit([-tr, _neg(a), -k, _neg(b)])
                    cnf.emit([-tr, _neg(a), k, b])
                    cnf.emit([-tr, a, -k, b])
                    cnf.emit([-tr, a, k, _neg(b)])

        c_last = [cnf.new_var() for _ in range(n)]
        cnf.emit([-active[T - 1], *c_last])
        for j in range(n):
            cnf.emit([-c_last[j], active[T - 1]])
        for c in range(n):
            cc = ctrl[T - 1][c]
            for j in range(n):
                cnf.emit([-cc, c_last[j] if mat[c][j] else -c_last[j]])
        m_last = M[T - 1]
        for r in range(n):
            tr = targ[T - 1][r]
            for j in range(n):
                a, k = m_last[r][j], c_last[j]
                if mat[r][j]:
                    cnf.emit([tr, a])
                    cnf.emit([-tr, -k, _neg(a)])
                    cnf.emit([-tr, k, a])
                else:
                    cnf.emit([tr, _neg(a)])
                    cnf.emit([-tr, -k, a])
                    cnf.emit([-tr, k, _neg(a)])

        for t in range(2, T):
            mt = M[t]
            for r in range(n):
                cnf.emit(mt[r])
            for c in range(n):
                cnf.emit([mt[r][c] for r in range(n)])

    # 3. Suffix target, prefix target, and prefix control reachability + Sinz AMK.
    def or_vec(xs: list[int], ys: list[int]) -> list[int]:
        out = [cnf.new_var() for _ in range(n)]
        for v, x, y in zip(out, xs, ys):
            cnf.emit([-v, x, y])
            cnf.emit([-x, v])
            cnf.emit([-y, v])
        return out

    targ_after: list[list[int]] = [[] for _ in range(T)]
    targ_after[T - 1] = targ[T - 1]
    for t in range(T - 2, -1, -1):
        targ_after[t] = or_vec(targ[t], targ_after[t + 1])
    for t in range(min(T, len(must))):
        for r in must[t]:
            cnf.emit([targ_after[t][r]])
    for t in range(1, T - 1):
        mt_set = set(must[t]) if t < len(must) else set()
        mt, ta = M[t], targ_after[t]
        for r in range(n):
            if r in mt_set:
                continue
            for j in range(n):
                cnf.emit([mt[r][j] if mat[r][j] else _neg(mt[r][j]), ta[r]])
    for t in range(T - 1):
        if 2 <= T - t < n:
            cnf.at_most_k(targ_after[t], T - t)

    if T >= 3:
        prev_tb = targ[0]
        for t in range(2, T):
            cur_tb = or_vec(prev_tb, targ[t - 1])
            mt = M[t]
            for r in range(n):
                for j in range(n):
                    cnf.emit([mt[r][j] if r == j else _neg(mt[r][j]), cur_tb[r]])
            mt_set = set(must[t]) if t < len(must) else set()
            for r in diff_rows:
                if r not in mt_set:
                    cnf.emit([cur_tb[r], targ_after[t][r]])
            if t < n:
                cnf.at_most_k(cur_tb, t)
            prev_tb = cur_tb

    prev_cb = ctrl[0]
    for t in range(2, T + 1):
        cur_cb = or_vec(prev_cb, ctrl[t - 1])
        if t < T:
            mt = M[t]
            for r in range(n):
                for c in range(n):
                    cnf.emit([mt[r][c] if r == c else _neg(mt[r][c]), cur_cb[c]])
        if t < n:
            cnf.at_most_k(cur_cb, t)
        prev_cb = cur_cb
    for c in diff_cols:
        cnf.emit([prev_cb[c]])

    # 4. Sound symmetry breaking for unique min-length lex-minimal circuit C*.
    if T >= 2:
        def le_ladder(a_le: list[int], b_le: list[int], g: int) -> None:
            for q in range(n - 1):
                cnf.emit([-g, -b_le[q], a_le[q]])

        def lt_ladder(a_le: list[int], b_le: list[int], g: int) -> None:
            cnf.emit([-g, -b_le[0]])
            cnf.emit([-g, a_le[n - 2]])
            for q in range(1, n - 1):
                cnf.emit([-g, -b_le[q], a_le[q - 1]])

        dc1 = [cnf.eq_pair(targ[t], ctrl[t + 1], active[t + 1]) for t in range(T - 1)]
        cd1 = [cnf.eq_pair(ctrl[t], targ[t + 1], active[t + 1]) for t in range(T - 1)]
        cc1 = [cnf.eq_pair(ctrl[t], ctrl[t + 1], active[t + 1]) for t in range(T - 1)]
        dd1 = [cnf.eq_pair(targ[t], targ[t + 1], active[t + 1]) for t in range(T - 1)]
        sl1 = [cnf.new_var() for _ in range(T - 1)]

        for t in range(T - 1):
            cnf.emit([-active[t + 1], dc1[t], cd1[t], sl1[t]])
            le_ladder(c_le[t], c_le[t + 1], sl1[t])
            for c1 in range(1, n):
                for c2 in range(c1):
                    cnf.emit([-ctrl[t][c1], -ctrl[t + 1][c2], targ[t][c2], targ[t + 1][c1]])
            lt_ladder(d_le[t], d_le[t + 1], cc1[t])
            lt_ladder(c_le[t], c_le[t + 1], dd1[t])

        if T >= 3:
            dc2 = [cnf.eq_pair(targ[t], ctrl[t + 2], active[t + 2]) for t in range(T - 2)]
            cd2 = [cnf.eq_pair(ctrl[t], targ[t + 2], active[t + 2]) for t in range(T - 2)]
            cc2 = [cnf.eq_pair(ctrl[t], ctrl[t + 2], active[t + 2]) for t in range(T - 2)]
            dd2 = [cnf.eq_pair(targ[t], targ[t + 2], active[t + 2]) for t in range(T - 2)]

            for t in range(T - 2):
                same2, c_lt_r, sw_dd = cnf.new_var(), cnf.new_var(), cnf.new_var()
                cnf.emit([-cc2[t], -dd2[t], same2])
                cnf.emit([-same2, dc1[t]])
                cnf.emit([-same2, cd1[t]])
                cnf.emit([-same2, c_lt_r])
                cnf.emit([-dc1[t], -cd1[t], -cc2[t], c_lt_r])
                lt_ladder(c_le[t], d_le[t], c_lt_r)
                cnf.emit([-dc1[t], -cd1[t], -dd2[t], sw_dd])
                le_ladder(c_le[t], c_le[t + 2], sw_dd)
                cnf.emit([-dc1[t], -cc2[t], -dd1[t + 1]])
                cnf.emit([-cd1[t], -dd2[t], -cc1[t + 1]])
                cnf.emit([-cc1[t], -dc1[t + 1], -dd2[t]])
                cnf.emit([-dd1[t], -cd1[t + 1], -cc2[t]])
                cnf.emit([-cc1[t], -dd1[t + 1], -dc2[t]])
                cnf.emit([-dd1[t], -cc1[t + 1], -cd2[t]])

            W = 16
            for j in range(2, T):
                prev_sl = sl1[j - 1]
                for i in range(j - 2, max(-1, j - W - 1), -1):
                    if i == j - 2:
                        bc, br = dc2[i], cd2[i]
                    else:
                        bc, br = cnf.new_var(), cnf.new_var()
                        cnf.emit([-bc, active[j]])
                        cnf.emit([-br, active[j]])
                        for q in range(n):
                            cnf.emit([-bc, -ctrl[j][q], targ[i][q]])
                            cnf.emit([-bc, -targ[i][q], ctrl[j][q]])
                            cnf.emit([-br, -targ[j][q], ctrl[i][q]])
                            cnf.emit([-br, -ctrl[i][q], targ[j][q]])
                    sl = cnf.new_var()
                    cnf.emit([-prev_sl, bc, br, sl])
                    le_ladder(c_le[i], c_le[j], sl)
                    tie = cnf.new_var()
                    if i == j - 2:
                        cnf.emit([-prev_sl, -cc2[i], tie])
                        tiet = cnf.new_var()
                        cnf.emit([-prev_sl, -dd2[i], tiet])
                        lt_ladder(c_le[i], c_le[j], tiet)
                    else:
                        for q in range(n):
                            cnf.emit([-prev_sl, -ctrl[i][q], -ctrl[j][q], tie])
                    lt_ladder(d_le[i], d_le[j], tie)
                    prev_sl = sl

    meta = {
        "mode": "full",
        "orient": best_orient,
        "active": active,
        "ctrl": ctrl,
        "targ": targ,
    }
    return cnf.nvars, cnf.clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    """Decode a SAT model into a sequence of CNOT gates [[ctrl, targ], ...]."""
    if meta.get("mode") != "full":
        return {"gates": []}
    pos = {lit for lit in model_lits if lit > 0}
    gates: list[list[int]] = []
    for act, c_row, r_row in zip(meta["active"], meta["ctrl"], meta["targ"]):
        if act not in pos:
            continue
        c = next(q for q, v in enumerate(c_row) if v in pos)
        r = next(q for q, v in enumerate(r_row) if v in pos)
        gates.append([c, r])
    orient = meta.get("orient", 0)
    if orient == 1:
        gates = [[r, c] for c, r in reversed(gates)]
    elif orient == 2:
        gates.reverse()
    elif orient == 3:
        gates = [[r, c] for c, r in gates]
    return {"gates": gates}
