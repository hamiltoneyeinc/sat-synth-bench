"""High-performance, 100% sound SAT encoder for clifford_cnot_synth."""

from __future__ import annotations


def _transpose(mat: list[list[int]]) -> list[list[int]]:
    n = len(mat)
    return [[mat[r][c] for r in range(n)] for c in range(n)]


def _gf2_inv(mat: list[list[int]]) -> list[list[int]] | None:
    n = len(mat)
    aug = [row[:] + [1 if i == j else 0 for j in range(n)] for i, row in enumerate(mat)]
    for col in range(n):
        pivot = -1
        for r in range(col, n):
            if aug[r][col]:
                pivot = r
                break
        if pivot == -1:
            return None
        if pivot != col:
            aug[col], aug[pivot] = aug[pivot], aug[col]
        piv_row = aug[col]
        for r in range(n):
            if r != col and aug[r][col]:
                row_r = aug[r]
                for c in range(col, 2 * n):
                    row_r[c] ^= piv_row[c]
    return [row[n:] for row in aug]


def _pick_orientation(
    target: list[list[int]],
) -> tuple[list[list[int]], list[list[int]] | None, bool, bool]:
    """Choose best equivalent orientation in {A, A^-1, A^T, (A^-1)^T}."""
    n = len(target)
    a = [[v & 1 for v in row] for row in target]
    a_t = _transpose(a)
    a_inv = _gf2_inv(a)
    candidates: list[tuple[list[list[int]], list[list[int]] | None, bool, bool]] = [
        (a, a_inv, False, False),
        (a_t, _transpose(a_inv) if a_inv is not None else None, True, True),
    ]
    if a_inv is not None:
        a_inv_t = _transpose(a_inv)
        candidates.append((a_inv, a, True, False))
        candidates.append((a_inv_t, a_t, False, True))

    def score(cand: tuple[list[list[int]], list[list[int]] | None, bool, bool]) -> tuple[int, int, int]:
        b, b_inv, _, _ = cand
        r_diff = sum(
            1 for r in range(n) if any(b[r][c] != (1 if r == c else 0) for c in range(n))
        )
        wt_le2 = 0
        if b_inv is not None:
            for c in range(n):
                w = sum(b_inv[r][c] for r in range(n))
                if 1 <= w <= 2:
                    wt_le2 += 1
        ones = sum(sum(row) for row in b)
        return (r_diff, wt_le2, -ones)

    return max(candidates, key=score)


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = int(instance["n_qubits"])
    T = int(instance["budget"])
    raw_target = instance["target"]

    if T < 0:
        return 1, [[1], [-1]], {"trivial_empty": True}
    if n <= 0:
        return 1, [[1]], {"trivial_empty": True}

    nvars = 0
    clauses: list[list[int]] = []

    def new_var() -> int:
        nonlocal nvars
        nvars += 1
        return nvars

    if n == 1:
        v = new_var()
        clauses.append([v])
        clauses.append([v] if (raw_target[0][0] & 1) else [-v])
        return nvars, clauses, {"trivial_empty": True}

    if T == 0:
        for r in range(n):
            for c in range(n):
                v = new_var()
                clauses.append([v] if r == c else [-v])
                clauses.append([v] if (raw_target[r][c] & 1) else [-v])
        return nvars, clauses, {"trivial_empty": True}

    B, B_inv, rev_flag, swap_flag = _pick_orientation(raw_target)

    def add_amo(lits: list[int]) -> None:
        m = len(lits)
        if m <= 1:
            return
        if m <= 8:
            for i in range(m):
                li = -lits[i]
                for j in range(i + 1, m):
                    clauses.append([li, -lits[j]])
            return
        prev = lits[0]
        for i in range(1, m - 1):
            cur = new_var()
            clauses.append([-lits[i], cur])
            clauses.append([-prev, cur])
            clauses.append([-lits[i], -prev])
            prev = cur
        clauses.append([-lits[-1], -prev])

    def add_amk(lits: list[int], k: int) -> None:
        m = len(lits)
        if k <= 0:
            for x in lits:
                clauses.append([-x])
            return
        if k >= m:
            return
        if k == 1:
            add_amo(lits)
            return
        prev = [lits[0]]
        for i in range(1, m - 1):
            lim = min(i + 1, k)
            cur = [new_var() for _ in range(lim)]
            xi = lits[i]
            clauses.append([-xi, cur[0]])
            clauses.append([-prev[0], cur[0]])
            for j in range(1, lim):
                if j < len(prev):
                    clauses.append([-prev[j], cur[j]])
                clauses.append([-xi, -prev[j - 1], cur[j]])
            if i >= k:
                clauses.append([-xi, -prev[k - 1]])
            prev = cur
        clauses.append([-lits[-1], -prev[k - 1]])

    # Decision variables: active[t], ctrl[t][q], targ[t][q]
    active = [new_var() for _ in range(T)]
    ctrl = [[new_var() for _ in range(n)] for _ in range(T)]
    targ = [[new_var() for _ in range(n)] for _ in range(T)]

    # Matrix layers M[t] for t = 1..max(1, T-1)
    num_m = 1 if T == 1 else T - 1
    M: dict[int, list[list[int]]] = {
        t: [[new_var() for _ in range(n)] for _ in range(n)] for t in range(1, num_m + 1)
    }
    C: dict[int, list[int]] = {
        t: [new_var() for _ in range(n)] for t in range(1, T)
    }

    # Gate well-formedness & monotone no-op padding
    for t in range(T):
        at = active[t]
        ct = ctrl[t]
        gt = targ[t]
        clauses.append([-at] + ct)
        clauses.append([-at] + gt)
        add_amo(ct)
        add_amo(gt)
        for q in range(n):
            clauses.append([-ct[q], at])
            clauses.append([-gt[q], at])
            clauses.append([-ct[q], -gt[q]])
    for t in range(T - 1):
        clauses.append([-active[t + 1], active[t]])

    # Sound lower bound on active gate count
    diff_rows = [r for r in range(n) if any(B[r][c] != (1 if r == c else 0) for c in range(n))]
    diff_cols = [c for c in range(n) if any(B[r][c] != (1 if r == c else 0) for r in range(n))]
    lb_r = len(diff_rows)
    if lb_r > 0 and not any(B[r][r] == 1 and sum(B[r]) == 2 for r in diff_rows):
        lb_r += 1
    lb_c = len(diff_cols)
    if lb_c > 0 and not any(B[c][c] == 1 and sum(B[r][c] for r in range(n)) == 2 for c in diff_cols):
        lb_c += 1
    for t in range(min(T, max(lb_r, lb_c))):
        clauses.append([active[t]])

    # Step 0: M[0] = I_n folded directly into M[1]
    m1 = M[1]
    c0, g0 = ctrl[0], targ[0]
    for r in range(n):
        clauses.append([m1[r][r]])
        for c in range(n):
            if r != c:
                v = m1[r][c]
                clauses.append([-v, g0[r]])
                clauses.append([-v, c0[c]])
                clauses.append([-g0[r], -c0[c], v])

    if T == 1:
        for r in range(n):
            for c in range(n):
                clauses.append([m1[r][c]] if B[r][c] else [-m1[r][c]])
    else:
        # Inner steps t = 1..T-2
        for t in range(1, T - 1):
            mt, mnext = M[t], M[t + 1]
            ct, gt, cv, at = ctrl[t], targ[t], C[t], active[t]
            clauses.append([-at] + cv)
            for j in range(n):
                clauses.append([at, -cv[j]])
                for c in range(n):
                    clauses.append([-ct[c], -cv[j], mt[c][j]])
                    clauses.append([-ct[c], cv[j], -mt[c][j]])
            for r in range(n):
                gr = gt[r]
                mr, mnr = mt[r], mnext[r]
                for j in range(n):
                    a, b, d = mr[j], cv[j], mnr[j]
                    clauses.append([gr, -d, a])
                    clauses.append([gr, d, -a])
                    clauses.append([-gr, -a, -b, -d])
                    clauses.append([-gr, -a, b, d])
                    clauses.append([-gr, a, -b, d])
                    clauses.append([-gr, a, b, -d])

        # Last step t = T-1: M[T] = B folded directly
        t = T - 1
        mt, ct, gt, cv, at = M[t], ctrl[t], targ[t], C[t], active[t]
        clauses.append([-at] + cv)
        for j in range(n):
            clauses.append([at, -cv[j]])
            for c in range(n):
                clauses.append([-ct[c], cv[j]] if B[c][j] else [-ct[c], -cv[j]])
        for r in range(n):
            gr, mr, br = gt[r], mt[r], B[r]
            for j in range(n):
                a, b = mr[j], cv[j]
                if br[j]:
                    clauses.append([gr, a])
                    clauses.append([-gr, -b, -a])
                    clauses.append([-gr, b, a])
                else:
                    clauses.append([gr, -a])
                    clauses.append([-gr, -b, a])
                    clauses.append([-gr, b, -a])

        # Invertibility invariants: every row and column of M[t] is nonzero
        for t in range(2, T):
            mt = M[t]
            for r in range(n):
                clauses.append(mt[r][:])
            for c in range(n):
                clauses.append([mt[r][c] for r in range(n)])

    # Range-OR variables has_targ[i,k,q] and has_ctrl[i,k,q]
    D = min(T - 1, 12)
    or_t: dict[tuple[int, int, int], int] = {}
    or_c: dict[tuple[int, int, int], int] = {}

    def get_or(cache: dict[tuple[int, int, int], int], base: list[list[int]], i: int, k: int, q: int) -> int:
        return base[i][q] if k == i + 1 else cache[(i, k, q)]

    def build_or(cache: dict[tuple[int, int, int], int], base: list[list[int]]) -> None:
        for k in range(2, T):
            lo = max(0, k - D)
            for i in range(k - 2, lo - 1, -1):
                for q in range(n):
                    v = new_var()
                    cache[(i, k, q)] = v
                    a, b = base[i][q], get_or(cache, base, i + 1, k, q)
                    clauses.append([-a, v])
                    clauses.append([-b, v])
                    clauses.append([-v, a, b])
        for i in range(T - 2, -1, -1):
            for q in range(n):
                v = new_var()
                cache[(i, T, q)] = v
                a, b = base[i][q], get_or(cache, base, i + 1, T, q)
                clauses.append([-a, v])
                clauses.append([-b, v])
                clauses.append([-v, a, b])
        for k in range(D + 1, T):
            for q in range(n):
                v = new_var()
                cache[(0, k, q)] = v
                a, b = get_or(cache, base, 0, k - 1, q), base[k - 1][q]
                clauses.append([-a, v])
                clauses.append([-b, v])
                clauses.append([-v, a, b])

    build_or(or_t, targ)
    build_or(or_c, ctrl)

    # Global target/control reachability & budget bounds
    for r in diff_rows:
        clauses.append([get_or(or_t, targ, 0, T, r)])
    for c in diff_cols:
        clauses.append([get_or(or_c, ctrl, 0, T, c)])
    if 2 <= T < n:
        add_amk([get_or(or_t, targ, 0, T, q) for q in range(n)], T)
        add_amk([get_or(or_c, ctrl, 0, T, q) for q in range(n)], T)

    # Layer reachability & cardinality pruning
    inv_cols_le2: list[tuple[int, list[int]]] = []
    if B_inv is not None:
        for c in range(n):
            supp = [k for k in range(n) if B_inv[k][c]]
            if 1 <= len(supp) <= 2:
                inv_cols_le2.append((c, supp))

    for t in range(1, T):
        mt = M[t]
        if t >= 2:
            for r in range(n):
                ht = get_or(or_t, targ, 0, t, r)
                for j in range(n):
                    clauses.append([ht, mt[r][j]] if r == j else [ht, -mt[r][j]])
            for c in range(n):
                hc = get_or(or_c, ctrl, 0, t, c)
                for r in range(n):
                    clauses.append([hc, mt[r][c]] if r == c else [hc, -mt[r][c]])
            if t < n:
                add_amk([get_or(or_t, targ, 0, t, q) for q in range(n)], t)
                add_amk([get_or(or_c, ctrl, 0, t, q) for q in range(n)], t)
        rem = T - t
        if t <= T - 2:
            for r in range(n):
                ht = get_or(or_t, targ, t, T, r)
                for j in range(n):
                    clauses.append([ht, mt[r][j]] if B[r][j] else [ht, -mt[r][j]])
        for c, supp in inv_cols_le2:
            hc = get_or(or_c, ctrl, t, T, c)
            if len(supp) == 1:
                k0 = supp[0]
                for r in range(n):
                    clauses.append([hc, mt[r][k0]] if r == c else [hc, -mt[r][k0]])
            else:
                k0, k1 = supp
                for r in range(n):
                    a, b = mt[r][k0], mt[r][k1]
                    if r == c:
                        clauses.append([hc, a, b])
                        clauses.append([hc, -a, -b])
                    else:
                        clauses.append([hc, -a, b])
                        clauses.append([hc, a, -b])
        if 2 <= rem < n:
            add_amk([get_or(or_t, targ, t, T, q) for q in range(n)], rem)
            add_amk([get_or(or_c, ctrl, t, T, q) for q in range(n)], rem)

    # Provably sound symmetry & redundancy breaking (lex-min optimal trace w*)
    eq_cache: dict[tuple[str, int, int], int] = {}

    def get_eq(kind: str, p: int, q: int) -> int:
        key = (kind, p, q)
        v = eq_cache.get(key)
        if v is not None:
            return v
        v = new_var()
        eq_cache[key] = v
        a = ctrl[p] if kind[0] == "c" else targ[p]
        b = ctrl[q] if kind[1] == "c" else targ[q]
        for i in range(n):
            clauses.append([-a[i], -b[i], v])
        return v

    # Adjacent commutation normal form (k = i + 1)
    for t in range(T - 1):
        sc = get_eq("cc", t, t + 1)
        for c1 in range(n):
            for c2 in range(c1):
                clauses.append([-ctrl[t][c1], -ctrl[t + 1][c2], targ[t][c2], targ[t + 1][c1]])
        for g1 in range(n):
            for g2 in range(g1 + 1):
                clauses.append([-sc, -targ[t][g1], -targ[t + 1][g2]])

    # Non-adjacent Lex-Min Trace normal form (2 <= k - i <= D)
    for k in range(2, T):
        for i in range(max(0, k - D), k - 1):
            blk_c, blk_g = new_var(), new_var()
            for q in range(n):
                clauses.append([-ctrl[k][q], get_or(or_t, targ, i, k, q), -blk_c])
                clauses.append([-targ[k][q], get_or(or_c, ctrl, i, k, q), -blk_g])
            for c1 in range(n):
                for c2 in range(c1):
                    clauses.append([-ctrl[i][c1], -ctrl[k][c2], get_or(or_t, targ, i, k, c2), blk_g])
            sc = get_eq("cc", i, k)
            for g1 in range(n):
                for g2 in range(g1 + 1):
                    clauses.append([-sc, -targ[i][g1], -targ[k][g2], blk_c, blk_g])

    # 3-gate reductions: no G_t == G_{t+2} (except canonical SWAP) & no 3-gate triangles
    for t in range(T - 2):
        ec, eg = get_eq("cc", t, t + 2), get_eq("gg", t, t + 2)
        for c in range(n):
            for g in range(c):
                clauses.append([-ec, -eg, -ctrl[t][c], -targ[t][g]])
        for q in range(n):
            clauses.append([-ec, -eg, -targ[t][q], ctrl[t + 1][q]])
            clauses.append([-ec, -eg, -ctrl[t][q], targ[t + 1][q]])
        if n >= 3:
            clauses.append([-get_eq("gc", t, t + 1), -ec, -get_eq("gg", t + 1, t + 2)])
            clauses.append([-get_eq("cg", t, t + 1), -get_eq("cc", t + 1, t + 2), -eg])
            clauses.append([-get_eq("cc", t, t + 1), -get_eq("gc", t + 1, t + 2), -eg])
            clauses.append([-get_eq("gg", t, t + 1), -ec, -get_eq("cg", t + 1, t + 2)])
            clauses.append([-get_eq("cc", t, t + 1), -get_eq("gc", t, t + 2), -get_eq("gg", t + 1, t + 2)])
            clauses.append([-get_eq("gg", t, t + 1), -get_eq("cc", t + 1, t + 2), -get_eq("cg", t, t + 2)])

    meta = {
        "n": n,
        "T": T,
        "reverse": rev_flag,
        "swap_ct": swap_flag,
        "active": active,
        "ctrl": ctrl,
        "targ": targ,
    }
    return nvars, clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    if meta.get("trivial_empty"):
        return {"gates": []}
    true_vars = {lit for lit in model_lits if lit > 0}
    n = meta["n"]
    T = meta["T"]
    active = meta["active"]
    ctrl = meta["ctrl"]
    targ = meta["targ"]
    gates: list[list[int]] = []
    for t in range(T):
        if active[t] not in true_vars:
            continue
        c = next(q for q in range(n) if ctrl[t][q] in true_vars)
        g = next(q for q in range(n) if targ[t][q] in true_vars)
        gates.append([c, g])
    if meta.get("reverse"):
        gates.reverse()
    if meta.get("swap_ct"):
        gates = [[g, c] for c, g in gates]
    return {"gates": gates}
