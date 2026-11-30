"""Exact SAT encoder for Reversible Clifford CNOT Synthesis over GF(2)."""

from __future__ import annotations


class _CNF:
    def __init__(self) -> None:
        self.nvars = 0
        self.clauses: list[list[int]] = []

    def new(self) -> int:
        self.nvars += 1
        return self.nvars

    def new_vec(self, k: int) -> list[int]:
        start = self.nvars + 1
        self.nvars += k
        return list(range(start, start + k))

    def new_mat(self, n: int) -> list[list[int]]:
        return [self.new_vec(n) for _ in range(n)]

    def add_or(self, a: int, b: int) -> int:
        y = self.new()
        add = self.clauses.append
        add([-a, y]); add([-b, y]); add([-y, a, b])
        return y

    def add_one_hot_cond(self, xs: list[int], active: int) -> list[int]:
        """Encode sum(xs) == active; return prefix vars s[k] <-> OR_{i<=k} xs[i] (k < n-1)."""
        n = len(xs)
        add = self.clauses.append
        s = [xs[0]] + [self.new() for _ in range(n - 2)] + [active]
        for k in range(1, n):
            prev, cur, xk = s[k - 1], s[k], xs[k]
            add([-prev, cur]); add([-xk, cur])
            add([-cur, prev, xk]); add([-prev, -xk])
        return s[:-1]

    def add_lt_cond(self, cond: int, s_a: list[int], x_b0: int, s_b: list[int]) -> None:
        """Encode cond -> (idx(x_a) < idx(x_b)) using prefix order vars."""
        add = self.clauses.append
        add([-cond, -x_b0])
        for k in range(1, len(s_b)):
            add([-cond, -s_b[k], s_a[k - 1]])
        add([-cond, s_a[-1]])

    def add_amk(self, xs: list[int], k: int) -> None:
        """Trimmed Sinz sequential counter (pairwise for small AMO) for sum(xs) <= k."""
        m = len(xs)
        if k >= m:
            return
        add = self.clauses.append
        if k == 0:
            for x in xs:
                add([-x])
            return
        if k == m - 1:
            add([-x for x in xs])
            return
        if k == 1:
            if m <= 4:
                for i in range(m):
                    for j in range(i + 1, m):
                        add([-xs[i], -xs[j]])
                return
            prev = xs[0]
            for i in range(1, m - 1):
                cur = self.new()
                add([-prev, cur]); add([-xs[i], cur]); add([-prev, -xs[i]])
                prev = cur
            add([-prev, -xs[m - 1]])
            return
        prev_row = [xs[0]]
        for i in range(1, m - 1):
            j_max = min(i + 1, k)
            cur_row = self.new_vec(j_max)
            xi = xs[i]
            add([-xi, cur_row[0]])
            for j in range(len(prev_row)):
                add([-prev_row[j], cur_row[j]])
            for j in range(1, j_max):
                add([-xi, -prev_row[j - 1], cur_row[j]])
            if i >= k:
                add([-xi, -prev_row[k - 1]])
            prev_row = cur_row
        add([-xs[m - 1], -prev_row[k - 1]])


def _invert_gf2(mat: list[list[int]]) -> list[list[int]] | None:
    n = len(mat)
    aug = [(sum(1 << c for c, v in enumerate(mat[r]) if v), 1 << r) for r in range(n)]
    for col in range(n):
        bit = 1 << col
        pivot = next((r for r in range(col, n) if aug[r][0] & bit), -1)
        if pivot == -1:
            return None
        if pivot != col:
            aug[col], aug[pivot] = aug[pivot], aug[col]
        p_l, p_r = aug[col]
        for r in range(n):
            if r != col and (aug[r][0] & bit):
                aug[r] = (aug[r][0] ^ p_l, aug[r][1] ^ p_r)
    return [[(aug[r][1] >> c) & 1 for c in range(n)] for r in range(n)]


def _eq_active(cnf: _CNF, xs: list[int], ys: list[int], act: int) -> int:
    """Encode e <-> (act & (idx(xs) == idx(ys))) with symmetric two-way propagation."""
    e = cnf.new()
    add = cnf.clauses.append
    add([-e, act])
    for x, y in zip(xs, ys):
        add([-x, -y, e]); add([-e, -x, y]); add([-e, -y, x])
    return e


def _encode_step(
    cnf: _CNF, n: int, active_t: int, mat_cur: list[list[int]],
    mat_nxt: list[list[int]] | None, target_const: list[list[int]] | None,
    ctrl: list[int], targ: list[int], v: list[int], link_next: bool,
) -> None:
    add = cnf.clauses.append
    add([-active_t] + v)
    for vj in v:
        add([-vj, active_t])
    if target_const is not None:
        for i in range(n):
            ci, row = ctrl[i], target_const[i]
            for j in range(n):
                add([-ci, v[j] if row[j] else -v[j]])
        for r in range(n):
            tr, cur_r, tgt_r = targ[r], mat_cur[r], target_const[r]
            for j in range(n):
                m0, vj = cur_r[j], v[j]
                if tgt_r[j]:
                    add([tr, m0]); add([vj, m0]); add([-tr, -vj, -m0])
                else:
                    add([tr, -m0]); add([vj, -m0]); add([-tr, -vj, m0])
        return
    assert mat_nxt is not None
    ref = mat_nxt if link_next else mat_cur
    for i in range(n):
        ci, ref_i = ctrl[i], ref[i]
        for j in range(n):
            add([-ci, -ref_i[j], v[j]]); add([-ci, ref_i[j], -v[j]])
    for r in range(n):
        tr, cur_r, nxt_r = targ[r], mat_cur[r], mat_nxt[r]
        for j in range(n):
            m0, m1, vj = cur_r[j], nxt_r[j], v[j]
            add([tr, -m0, m1]); add([tr, m0, -m1])
            add([vj, -m0, m1]); add([vj, m0, -m1])
            add([-tr, -vj, -m0, -m1]); add([-tr, -vj, m0, m1])


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = int(instance["n_qubits"])
    T = int(instance["budget"])
    A = [[int(x) & 1 for x in row] for row in instance["target"]]

    if T < 0:
        return 1, [[1], [-1]], {"c": [], "tau": []}
    if n == 0:
        return 1, [[1]], {"c": [], "tau": []}

    cnf = _CNF()
    add = cnf.clauses.append
    if n == 1 or T == 0:
        m0 = cnf.new_mat(n)
        for r in range(n):
            for j in range(n):
                add([m0[r][j] if r == j else -m0[r][j]])
                add([m0[r][j] if A[r][j] else -m0[r][j]])
        return cnf.nvars, cnf.clauses, {"c": [], "tau": []}

    active = cnf.new_vec(T)
    c_vars = [cnf.new_vec(n) for _ in range(T)]
    tau_vars = [cnf.new_vec(n) for _ in range(T)]
    s_c: list[list[int]] = []
    s_tau: list[list[int]] = []
    for t in range(T):
        if t > 0:
            add([-active[t], active[t - 1]])
        s_c.append(cnf.add_one_hot_cond(c_vars[t], active[t]))
        s_tau.append(cnf.add_one_hot_cond(tau_vars[t], active[t]))
        for i in range(n):
            add([-c_vars[t][i], -tau_vars[t][i]])

    m: list[list[list[int]] | None] = [None] + [cnf.new_mat(n) for _ in range(1, T)]
    m1 = m[1]
    assert m1 is not None
    for r in range(n):
        tr0 = tau_vars[0][r]
        for j in range(n):
            if r == j:
                add([m1[r][j]])
            else:
                cj0, mv = c_vars[0][j], m1[r][j]
                add([-mv, tr0]); add([-mv, cj0]); add([-tr0, -cj0, mv])

    if T == 1:
        for r in range(n):
            for j in range(n):
                add([m1[r][j] if A[r][j] else -m1[r][j]])
        return cnf.nvars, cnf.clauses, {"c": c_vars, "tau": tau_vars}

    inv_a = _invert_gf2(A)
    B = [[inv_a[c][r] for c in range(n)] for r in range(n)] if inv_a is not None else None
    p: list[list[list[int]] | None] = [None] * T
    if B is not None:
        p[1] = [[m1[c][r] for c in range(n)] for r in range(n)]
        for t in range(2, T):
            p[t] = cnf.new_mat(n)

    half = (T + 1) // 2
    for t in range(1, T):
        is_last = t == T - 1
        link_next = t >= half
        mt, pt = m[t], p[t]
        assert mt is not None
        _encode_step(cnf, n, active[t], mt, None if is_last else m[t + 1],
                     A if is_last else None, c_vars[t], tau_vars[t], cnf.new_vec(n), link_next)
        if B is not None:
            assert pt is not None
            _encode_step(cnf, n, active[t], pt, None if is_last else p[t + 1],
                         B if is_last else None, tau_vars[t], c_vars[t], cnf.new_vec(n), link_next)
        if t >= 2:
            for r in range(n):
                add(mt[r]); add([mt[k][r] for k in range(n)])
                if pt is not None:
                    add(pt[r]); add([pt[k][r] for k in range(n)])

    done_t: list[list[int]] = [[] for _ in range(T)]
    done_c: list[list[int]] = [[] for _ in range(T)]
    done_t[1], done_c[1] = tau_vars[0], c_vars[0]
    for t in range(2, T):
        done_t[t] = [cnf.add_or(done_t[t - 1][r], tau_vars[t - 1][r]) for r in range(n)]
        done_c[t] = [cnf.add_or(done_c[t - 1][j], c_vars[t - 1][j]) for j in range(n)]
        if t < n:
            cnf.add_amk(done_t[t], t); cnf.add_amk(done_c[t], t)
        mt, pt = m[t], p[t]
        assert mt is not None
        for r in range(n):
            dt, dc = done_t[t][r], done_c[t][r]
            for j in range(n):
                add([dt, mt[r][j] if r == j else -mt[r][j]])
                add([dc, mt[j][r] if r == j else -mt[j][r]])
                if pt is not None:
                    add([dt, pt[j][r] if r == j else -pt[j][r]])
                    add([dc, pt[r][j] if r == j else -pt[r][j]])

    rem_t: list[list[int]] = [[] for _ in range(T)]
    rem_c: list[list[int]] = [[] for _ in range(T)]
    rem_t[T - 1], rem_c[T - 1] = tau_vars[T - 1], c_vars[T - 1]
    for t in range(T - 2, -1, -1):
        rem_t[t] = [cnf.add_or(tau_vars[t][r], rem_t[t + 1][r]) for r in range(n)]
        rem_c[t] = [cnf.add_or(c_vars[t][j], rem_c[t + 1][j]) for j in range(n)]
        at = active[t]
        for r in range(n):
            add([-rem_t[t][r], at]); add([-rem_c[t][r], at])
        if 2 <= T - t < n:
            cnf.add_amk(rem_t[t], T - t); cnf.add_amk(rem_c[t], T - t)
        if t >= 1:
            mt, pt = m[t], p[t]
            assert mt is not None
            for r in range(n):
                rt, rc = rem_t[t][r], rem_c[t][r]
                for j in range(n):
                    add([rt, mt[r][j] if A[r][j] else -mt[r][j]])
                    if pt is not None and B is not None:
                        add([rc, pt[r][j] if B[r][j] else -pt[r][j]])

    if B is not None:
        unit_a = [(r, A[r].index(1)) for r in range(n) if sum(A[r]) == 1]
        unit_b = [(r, B[r].index(1)) for r in range(n) if sum(B[r]) == 1]
        for t in range(2, T):
            mt, pt = m[t], p[t]
            assert mt is not None and pt is not None
            for r, k in unit_a:
                rt = rem_t[t][r]
                for j in range(n):
                    add([rt, pt[j][k] if j == r else -pt[j][k]])
            for r, k in unit_b:
                rc = rem_c[t][r]
                for j in range(n):
                    add([rc, mt[j][k] if j == r else -mt[j][k]])

    diff_rows = [r for r in range(n) if any(A[r][j] != (1 if r == j else 0) for j in range(n))]
    diff_cols = [j for j in range(n) if any(A[r][j] != (1 if r == j else 0) for r in range(n))]
    for diff, g_vars, d_arr, r_arr in ((diff_rows, tau_vars, done_t, rem_t),
                                       (diff_cols, c_vars, done_c, rem_c)):
        d_set = set(diff)
        for r in range(n):
            if r in d_set:
                add([r_arr[0][r]])
                for t in range(1, T):
                    add([d_arr[t][r], r_arr[t][r]])
            else:
                add([-g_vars[0][r], r_arr[1][r]])
                add([-g_vars[T - 1][r], d_arr[T - 1][r]])
                for t in range(1, T - 1):
                    add([-g_vars[t][r], d_arr[t][r], r_arr[t + 1][r]])
        if T >= len(diff):
            free = [r_arr[0][r] for r in range(n) if r not in d_set]
            if free:
                cnf.add_amk(free, (T - len(diff)) // 2)

    def _add_mat_bounds(mat: list[list[int]], reach: list[list[int]], is_fwd: bool,
                        ctrl0: list[int], targ0: list[int], ctrl1: list[int], targ1: list[int]) -> int:
        best = 0
        for r in range(n):
            row = mat[r]
            w = sum(row)
            if w == 0:
                continue
            diag = row[r]
            s_min = w - 1 if diag else w + 1
            if s_min > best:
                best = s_min
            req = s_min - 1
            if req >= 1:
                add([reach[min(req, T - 1) if is_fwd else max(1, T - req)][r]])
            if w == 2 and diag:
                i = next(j for j in range(n) if j != r and row[j])
                add([reach[1 if is_fwd else T - 1][r], ctrl0[i]])
            if w == 1 and not diag:
                i = row.index(1)
                pfx = [] if T == 2 else [reach[2 if is_fwd else T - 2][r]]
                add(pfx + [ctrl0[r]]); add(pfx + [targ0[i]])
                add(pfx + [ctrl1[i]]); add(pfx + [targ1[r]])
            if w == 3 and diag:
                i1, i2 = (j for j in range(n) if j != r and row[j])
                pfx = [] if T == 2 else [reach[2 if is_fwd else T - 2][r]]
                add(pfx + [ctrl0[i1], ctrl0[i2]]); add(pfx + [ctrl1[i1], ctrl1[i2]])
                add(pfx + [targ0[r], targ0[i1], targ0[i2]])
                add(pfx + [-ctrl0[i1], -ctrl1[i1]]); add(pfx + [-ctrl0[i2], -ctrl1[i2]])
        return best

    lb = max(len(diff_rows), len(diff_cols),
             _add_mat_bounds(A, rem_t, True, c_vars[0], tau_vars[0], c_vars[1], tau_vars[1]))
    if diff_rows and not any(A[r][r] == 1 and sum(A[r]) == 2 for r in diff_rows):
        lb = max(lb, len(diff_rows) + 1)
    if inv_a is not None and B is not None:
        a_t = [[A[k][r] for k in range(n)] for r in range(n)]
        lb = max(lb,
                 _add_mat_bounds(B, rem_c, True, tau_vars[0], c_vars[0], tau_vars[1], c_vars[1]),
                 _add_mat_bounds(inv_a, done_t, False, c_vars[T - 1], tau_vars[T - 1], c_vars[T - 2], tau_vars[T - 2]),
                 _add_mat_bounds(a_t, done_c, False, tau_vars[T - 1], c_vars[T - 1], tau_vars[T - 2], c_vars[T - 2]))
        if diff_rows and not any(inv_a[r][r] == 1 and sum(inv_a[r]) == 2 for r in diff_rows):
            lb = max(lb, len(diff_rows) + 1)
        if diff_cols and (not any(B[r][r] == 1 and sum(B[r]) == 2 for r in diff_cols)
                          or not any(a_t[r][r] == 1 and sum(a_t[r]) == 2 for r in diff_cols)):
            lb = max(lb, len(diff_cols) + 1)
        if A == B:
            cnf.add_lt_cond(active[0], s_tau[0], c_vars[0][0], s_c[0])
        if A == inv_a:
            for k in range(n - 1):
                add([-active[T - 1], -s_tau[T - 1][k], s_tau[0][k]])
        if A == a_t:
            for k in range(n - 1):
                add([-active[T - 1], -s_c[T - 1][k], s_tau[0][k]])
    for t in range(min(lb, T)):
        add([active[t]])

    # Sound Aut(A) qubit-symmetry breaking consistent with unique lex-min shortest sequence.
    forbid_t0: set[int] = set()
    forbid_t0c0: set[tuple[int, int]] = set()
    for u in range(n):
        for v in range(u + 1, n):
            if (A[u][u] == A[v][v] and A[u][v] == A[v][u]
                    and all(A[u][k] == A[v][k] and A[k][u] == A[k][v]
                            for k in range(n) if k != u and k != v)):
                forbid_t0.add(v); add([tau_vars[0][u], -c_vars[0][v]])
                for t in range(1, T):
                    du, cu, dv, cv = done_t[t][u], done_c[t][u], done_t[t][v], done_c[t][v]
                    add([du, cu, dv, cv, -tau_vars[t][v]])
                    add([du, cu, dv, cv, tau_vars[t][u], -c_vars[t][v]])
    for start in range(n):
        if sum(A[start]) != 1:
            continue
        cyc, cur = [], start
        for _ in range(n):
            if sum(A[cur]) != 1:
                break
            cyc.append(cur); cur = A[cur].index(1)
            if cur == start:
                break
        if cur == start and len(cyc) >= 3 and start == min(cyc):
            pi = list(range(n))
            for idx, node in enumerate(cyc):
                pi[node] = cyc[(idx + 1) % len(cyc)]
            if all(A[pi[r]][pi[c]] == A[r][c] for r in range(n) for c in range(n)):
                others = sorted(v for v in cyc if v != start)
                for v in others:
                    forbid_t0.add(v); add([tau_vars[0][start], -c_vars[0][v]])
                if len(cyc) < n:
                    for t in range(1, T):
                        guard = [done_t[t][s] for s in cyc] + [done_c[t][s] for s in cyc]
                        for v in others:
                            add(guard + [-tau_vars[t][v]])
                            add(guard + [tau_vars[t][start], -c_vars[t][v]])
    cand_perms = ([[(i + s) % n for i in range(n)] for s in range(1, n)]
                  + [[(-i + s) % n for i in range(n)] for s in range(n)]
                  + [[i ^ m for i in range(n)] for m in range(1, n)
                     if all((i ^ m) < n for i in range(n))])
    for pi in cand_perms:
        if all(A[pi[r]][pi[c]] == A[r][c] for r in range(n) for c in range(n)):
            for i in range(n):
                if pi[i] < i:
                    forbid_t0.add(i)
                elif pi[i] == i:
                    for j in range(n):
                        if j != i and pi[j] < j:
                            forbid_t0c0.add((i, j))
    for i in sorted(forbid_t0):
        add([-tau_vars[0][i]])
    for i, j in sorted(forbid_t0c0):
        if i not in forbid_t0:
            add([-tau_vars[0][i], -c_vars[0][j]])

    # Circuit symmetry breaking on the unique lex-min shortest sequence under (targ, ctrl).
    eq_tt1, eq_cc1, eq_ct1, eq_tc1 = [0] * T, [0] * T, [0] * T, [0] * T
    for t in range(1, T):
        for i in range(1, n):
            for j in range(i):
                add([-tau_vars[t - 1][i], -tau_vars[t][j], c_vars[t - 1][j], c_vars[t][i]])
        et, ec = cnf.new(), cnf.new()
        ect = _eq_active(cnf, c_vars[t - 1], tau_vars[t], active[t])
        etc = _eq_active(cnf, tau_vars[t - 1], c_vars[t], active[t])
        eq_tt1[t], eq_cc1[t], eq_ct1[t], eq_tc1[t] = et, ec, ect, etc
        for i in range(n):
            add([-tau_vars[t - 1][i], -tau_vars[t][i], et])
            add([-c_vars[t - 1][i], -c_vars[t][i], ec])
        cnf.add_lt_cond(et, s_c[t - 1], c_vars[t][0], s_c[t])
        cnf.add_lt_cond(ec, s_tau[t - 1], tau_vars[t][0], s_tau[t])
        slide_next = cnf.new()
        add([-active[t], ect, etc, slide_next])
        for k in range(n - 1):
            add([-slide_next, -s_tau[t][k], s_tau[t - 1][k]])
        if t < 2:
            continue
        ec2, et2 = cnf.new(), cnf.new()
        ect2 = _eq_active(cnf, c_vars[t - 2], tau_vars[t], active[t])
        etc2 = _eq_active(cnf, tau_vars[t - 2], c_vars[t], active[t])
        for i in range(n):
            add([-c_vars[t - 2][i], -c_vars[t][i], ec2])
            add([-tau_vars[t - 2][i], -tau_vars[t][i], et2])
        add([-ec2, -et2, ect]); add([-ec2, -et2, etc])
        add([-ec2, -et2, eq_ct1[t - 1]]); add([-ec2, -et2, eq_tc1[t - 1]])
        ra, r_bc, rd = cnf.new(), cnf.new(), cnf.new()
        add([-ec2, -et2, ra]); add([-ect, -etc, -eq_tc1[t - 1], ra])
        cnf.add_lt_cond(ra, s_tau[t], c_vars[t][0], s_c[t])
        add([-eq_ct1[t - 1], -eq_tc1[t - 1], -ect, r_bc])
        add([-ect, -etc, -eq_ct1[t - 1], r_bc])
        cnf.add_lt_cond(r_bc, s_tau[t - 2], c_vars[t - 2][0], s_c[t - 2])
        add([-eq_ct1[t - 1], -eq_tc1[t - 1], -etc, rd])
        for k in range(n - 1):
            add([-rd, -s_tau[t][k], s_tau[t - 2][k]])
        add([-eq_tc1[t - 1], -et, -ec2]); add([-eq_ct1[t - 1], -et2, -ec])
        add([-eq_cc1[t - 1], -et2, -etc]); add([-eq_tt1[t - 1], -ec2, -ect])
        add([-eq_cc1[t - 1], -et, -etc2]); add([-eq_tt1[t - 1], -ec, -ect2])
        for a in range(t - 2, max(-1, t - 21), -1):
            if a == t - 2:
                d_ct, d_tc = ect2, etc2
            else:
                d_ct, d_tc = cnf.new(), cnf.new()
                for i in range(n):
                    add([-d_ct, -c_vars[a][i], tau_vars[t][i]])
                    add([-d_ct, -tau_vars[t][i], c_vars[a][i]])
                    add([-d_tc, -tau_vars[a][i], c_vars[t][i]])
                    add([-d_tc, -c_vars[t][i], tau_vars[a][i]])
            sl = cnf.new()
            add([-slide_next, d_ct, d_tc, sl])
            for k in range(n - 1):
                add([-sl, -s_tau[t][k], s_tau[a][k]])
            same_t = cnf.new()
            for i in range(n):
                add([-sl, -tau_vars[a][i], -tau_vars[t][i], same_t])
            cnf.add_lt_cond(same_t, s_c[a], c_vars[t][0], s_c[t])
            slide_next = sl

    return cnf.nvars, cnf.clauses, {"c": c_vars, "tau": tau_vars}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    pos = {lit for lit in model_lits if lit > 0}
    gates: list[list[int]] = []
    for cv, tv in zip(meta["c"], meta["tau"]):
        ctrl = next((i for i, v in enumerate(cv) if v in pos), None)
        targ = next((i for i, v in enumerate(tv) if v in pos), None)
        if ctrl is not None and targ is not None:
            gates.append([ctrl, targ])
    return {"gates": gates}
