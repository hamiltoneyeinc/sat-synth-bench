import math


class CNF:
    def __init__(self) -> None:
        self.nvars = 0
        self.clauses: list[list[int]] = []

    def new_var(self) -> int:
        self.nvars += 1
        return self.nvars

    def add(self, clause: list[int]) -> None:
        self.clauses.append(clause)


def add_amo(cnf: CNF, lits: list[int]) -> None:
    n = len(lits)
    if n <= 1:
        return
    if n <= 5:
        for i in range(n):
            li = -lits[i]
            for j in range(i + 1, n):
                cnf.add([li, -lits[j]])
        return
    rows = math.isqrt(n)
    cols = (n + rows - 1) // rows
    u = [cnf.new_var() for _ in range(rows)]
    v = [cnf.new_var() for _ in range(cols)]
    for idx, lit in enumerate(lits):
        r, c = divmod(idx, cols)
        cnf.add([-lit, u[r]])
        cnf.add([-lit, v[c]])
    add_amo(cnf, u)
    add_amo(cnf, v)


def add_sinz_amk(cnf: CNF, lits: list[int], k: int) -> None:
    n = len(lits)
    if k >= n:
        return
    if k <= 0:
        for lit in lits:
            cnf.add([-lit])
        return
    if k == 1:
        add_amo(cnf, lits)
        return
    prev = [lits[0]]
    for j in range(1, n - 1):
        lj = lits[j]
        if len(prev) == k:
            cnf.add([-prev[k - 1], -lj])
        m = min(j + 1, k)
        curr = [cnf.new_var() for _ in range(m)]
        cnf.add([-lj, curr[0]])
        cnf.add([-prev[0], curr[0]])
        for c in range(1, m):
            if c < len(prev):
                cnf.add([-prev[c], curr[c]])
            cnf.add([-prev[c - 1], -lj, curr[c]])
        prev = curr
    cnf.add([-prev[k - 1], -lits[n - 1]])


def add_at_least_raw(cnf: CNF, lits: list[int], k: int) -> None:
    if k <= 0:
        return
    prev = [cnf.new_var() for _ in range(k)]
    for v in prev:
        cnf.add([-v])
    for lj in lits:
        curr = [cnf.new_var() for _ in range(k)]
        cnf.add([-curr[0], prev[0], lj])
        for c in range(1, k):
            cnf.add([-curr[c], prev[c], lj])
            cnf.add([-curr[c], prev[c - 1]])
        prev = curr
    cnf.add([prev[k - 1]])


def add_cardinality_bounds(cnf: CNF, lits: list[int], lo: int, hi: int) -> None:
    n = len(lits)
    if lo <= 0 and hi >= n:
        return
    if lo <= 0:
        add_sinz_amk(cnf, lits, hi)
        return
    if hi >= n:
        add_sinz_amk(cnf, [-x for x in lits], n - lo)
        return
    # 1 <= lo <= hi <= n - 1 (hence n >= 2)
    L = [0] + [max(0, lo - (n - j)) for j in range(1, n)]
    U = [0] + [min(j, hi) for j in range(1, n)]
    dp: list[dict[int, int]] = [{} for _ in range(n)]
    dp[1][1] = lits[0]
    for j in range(2, n):
        for c in range(L[j] + 1, U[j] + 1):
            dp[j][c] = cnf.new_var()

    def get(j: int, c: int):
        if c <= L[j]:
            return True
        if c > U[j]:
            return False
        return dp[j][c]

    def neg(val):
        if val is True:
            return False
        if val is False:
            return True
        return -val

    def emit(items: list) -> None:
        if True in items:
            return
        cnf.add([x for x in items if x is not False])

    for j in range(2, n):
        v = lits[j - 1]
        for c in range(L[j], U[j] + 2):
            rc = get(j, c)
            pc = get(j - 1, c)
            pcm1 = get(j - 1, c - 1)
            emit([neg(pc), rc])
            emit([neg(pcm1), -v, rc])
            emit([neg(rc), pc, v])
            emit([neg(rc), pcm1])
    v_last = lits[n - 1]
    cnf.add([dp[n - 1][lo], v_last])
    cnf.add([-dp[n - 1][hi], -v_last])


def add_lex_ge(cnf: CNF, a: list[int], b: list[int], strict: bool = False) -> None:
    L = len(a)
    if L == 0:
        return
    if L == 1:
        if strict:
            cnf.add([a[0]])
            cnf.add([-b[0]])
        else:
            cnf.add([a[0], -b[0]])
        return
    e = cnf.new_var()
    cnf.add([a[0], -b[0]])
    cnf.add([a[0], e])
    cnf.add([-b[0], e])
    for t in range(1, L - 1):
        ne = cnf.new_var()
        cnf.add([-e, a[t], -b[t]])
        cnf.add([-e, a[t], ne])
        cnf.add([-e, -b[t], ne])
        e = ne
    if strict:
        cnf.add([-e, a[L - 1]])
        cnf.add([-e, -b[L - 1]])
    else:
        cnf.add([-e, a[L - 1], -b[L - 1]])


def greedy_clique_partition(verts: list[int], adj: list[set[int]]) -> list[list[int]]:
    rem = set(verts)
    cliques: list[list[int]] = []
    while rem:
        u = max(rem, key=lambda v: (len(adj[v] & rem), -v))
        clq = [u]
        rem.remove(u)
        cands = adj[u] & rem
        while cands:
            v = max(cands, key=lambda x: (len(adj[x] & cands), -x))
            clq.append(v)
            rem.remove(v)
            cands &= adj[v]
        cliques.append(clq)
    return cliques


def johnson_bound(n: int, w: int, k: int) -> int:
    if w < 0 or n < w:
        return 0
    if w == 0 or k < 0:
        return 1
    if k >= w:
        return math.comb(n, w)
    res = 1
    for t in range(k, -1, -1):
        res = (res * (n - t)) // (w - t)
    return res


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    N = int(instance["N"])
    w = int(instance["w"])
    d_min = int(instance["d_min"])
    M = int(instance["M"])
    forbid_pairs = instance.get("forbid_pairs", [])

    if M == 0:
        return 1, [[1]], {"M": 0, "N": N}
    if M < 0 or N < 0 or w < 0 or w > N:
        return 1, [[1], [-1]], {"M": M, "N": N}
    if N == 0:
        if M >= 2 and d_min >= 1:
            return 1, [[1], [-1]], {"M": M, "N": 0}
        return 1, [[1]], {"M": M, "N": 0}

    K = (2 * w - d_min) // 2
    bar_K_orig = (2 * (N - w) - d_min) // 2
    if M >= 2 and (K < 0 or bar_K_orig < 0):
        return 1, [[1], [-1]], {"M": M, "N": N}

    adj: list[set[int]] = [set() for _ in range(N)]
    dead = [False] * N
    for pair in forbid_pairs:
        u, v = int(pair[0]), int(pair[1])
        if 0 <= u < N and 0 <= v < N:
            if u == v:
                dead[u] = True
            else:
                adj[u].add(v)
                adj[v].add(u)
    has_forbid = any(dead) or any(adj)

    active = [i for i in range(N) if not dead[i]]
    if has_forbid and w >= 2:
        changed = True
        while changed:
            changed = False
            for u in active:
                nbrs = [v for v in active if v != u and v not in adj[u]]
                if len(nbrs) < w - 1 or len(greedy_clique_partition(nbrs, adj)) < w - 1:
                    dead[u] = True
                    changed = True
            if changed:
                active = [i for i in active if not dead[i]]

    n_act = len(active)
    cliques = greedy_clique_partition(active, adj) if has_forbid else [[i] for i in active]
    p = len(cliques)
    strict_dist = M >= 2 and d_min >= 1
    bar_w_act = n_act - w
    bar_K_act = (2 * bar_w_act - d_min) // 2

    U = [0] * N
    L_col = [0] * N
    if strict_dist and w >= 1:
        for i in active:
            deg_allow = sum(1 for j in active if j != i and j not in adj[i])
            U[i] = min(M, johnson_bound(deg_allow, w - 1, K - 1))
        delta = sum(U[i] for i in active) - M * w
        comp_lo = 0
        if bar_w_act >= 1 and bar_K_act >= 0:
            comp_lo = max(0, M - johnson_bound(n_act - 1, bar_w_act - 1, bar_K_act - 1))
        for i in active:
            lo_i = comp_lo
            if delta >= 0:
                lo_i = max(lo_i, U[i] - delta)
            L_col[i] = lo_i
    else:
        for i in active:
            U[i] = M

    if not has_forbid:
        pi = list(range(N))
        twin_classes = [pi] if N >= 2 else []
    else:
        act_set = set(active)
        adj_act = {u: adj[u] & act_set for u in active}
        f_groups: dict[frozenset[int], list[int]] = {}
        for u in active:
            f_groups.setdefault(frozenset(adj_act[u]), []).append(u)
        classes: list[list[int]] = []
        rem_t: list[int] = []
        for grp in f_groups.values():
            if len(grp) >= 2:
                classes.append(grp)
            else:
                rem_t.extend(grp)
        t_groups: dict[frozenset[int], list[int]] = {}
        for u in rem_t:
            t_groups.setdefault(frozenset(adj_act[u] | {u}), []).append(u)
        for grp in t_groups.values():
            classes.append(grp)
        classes.sort(
            key=lambda c: (
                -(len(c) if len(c) >= 3 else 0),
                min(U[u] for u in c),
                -max(len(adj_act[u]) for u in c),
                c[0],
            )
        )
        pi = [u for c in classes for u in c]
        twin_classes = [c for c in classes if len(c) >= 2]

    cnf = CNF()
    x = [[cnf.new_var() for _ in range(N)] for _ in range(M)]
    fixed: list[list[int | None]] = [[None] * N for _ in range(M)]
    for i in range(N):
        if dead[i]:
            for a in range(M):
                fixed[a][i] = 0
    if not has_forbid:
        for i in range(w):
            fixed[0][i] = 1
        for i in range(w, N):
            fixed[0][i] = 0
        if M >= 2 and 0 <= K < w and 2 * w - K <= N:
            for i in range(K, w):
                fixed[1][i] = 0
            for i in range(w, 2 * w - K):
                fixed[1][i] = 1
    if strict_dist and w >= 1 and n_act >= 1:
        pi0 = pi[0]
        u0, l0 = U[pi0], L_col[pi0]
        for a in range(u0, M):
            if fixed[a][pi0] is None:
                fixed[a][pi0] = 0
        if l0 <= u0:
            for a in range(min(l0, M)):
                if fixed[a][pi0] is None:
                    fixed[a][pi0] = 1

    for a in range(M):
        for i in range(N):
            if fixed[a][i] == 1:
                cnf.add([x[a][i]])
            elif fixed[a][i] == 0:
                cnf.add([-x[a][i]])

    # Forbidden pairs & clique-compressed exact-weight-w
    clq_id = [-1] * N
    for cid, clq in enumerate(cliques):
        for u in clq:
            clq_id[u] = cid
    if has_forbid:
        cross_edges = [
            (u, v) for u in active for v in sorted(adj[u])
            if u < v and not dead[v] and clq_id[u] != clq_id[v]
        ]
        for a in range(M):
            for clq in cliques:
                if len(clq) >= 2:
                    c_lits = [x[a][u] for u in clq if fixed[a][u] != 0]
                    if len(clq) <= 10:
                        for idx, u in enumerate(clq):
                            if fixed[a][u] == 0:
                                continue
                            for v in clq[idx + 1:]:
                                if fixed[a][v] != 0:
                                    cnf.add([-x[a][u], -x[a][v]])
                    else:
                        add_amo(cnf, c_lits)
            for u, v in cross_edges:
                if fixed[a][u] != 0 and fixed[a][v] != 0:
                    cnf.add([-x[a][u], -x[a][v]])

    for a in range(M):
        if not has_forbid and a == 0:
            continue
        if p >= w:
            w_rem = w
            s_lits: list[int] = []
            for clq in cliques:
                if any(fixed[a][u] == 1 for u in clq):
                    w_rem -= 1
                    continue
                free_u = [u for u in clq if fixed[a][u] is None]
                if len(free_u) == 1:
                    s_lits.append(x[a][free_u[0]])
                elif len(free_u) > 1:
                    sk = cnf.new_var()
                    for u in free_u:
                        cnf.add([-x[a][u], sk])
                    cnf.add([-sk] + [x[a][u] for u in free_u])
                    s_lits.append(sk)
            if 0 <= w_rem <= len(s_lits):
                add_cardinality_bounds(cnf, s_lits, w_rem, w_rem)
            else:
                add_cardinality_bounds(cnf, x[a], w, w)
        else:
            s_all: list[int] = []
            for clq in cliques:
                if len(clq) == 1:
                    s_all.append(x[a][clq[0]])
                else:
                    sk = cnf.new_var()
                    for u in clq:
                        cnf.add([-x[a][u], sk])
                    cnf.add([-sk] + [x[a][u] for u in clq])
                    s_all.append(sk)
            add_at_least_raw(cnf, s_all, w)
            add_cardinality_bounds(cnf, x[a], w, w)

    # Pairwise distance / overlap constraints
    if strict_dist:
        use_zero_ov = bar_K_act >= 0 and bar_K_act < K and (
            bar_K_act <= 1 or n_act * bar_K_act < p * K
        )
        if use_zero_ov:
            if bar_K_act == 0:
                for i in active:
                    add_amo(cnf, [-x[a][i] for a in range(M) if fixed[a][i] != 1])
            else:
                for a in range(M):
                    for b in range(a + 1, M):
                        k_rem = bar_K_act
                        ov_lits: list[int] = []
                        both_free: list[int] = []
                        for i in active:
                            fa, fb = fixed[a][i], fixed[b][i]
                            if fa == 1 or fb == 1:
                                continue
                            if fa == 0 and fb == 0:
                                k_rem -= 1
                            elif fa == 0:
                                ov_lits.append(-x[b][i])
                            elif fb == 0:
                                ov_lits.append(-x[a][i])
                            else:
                                both_free.append(i)
                        if k_rem < 0:
                            all_ov = []
                            for i in active:
                                yi = cnf.new_var()
                                cnf.add([x[a][i], x[b][i], yi])
                                all_ov.append(yi)
                            add_sinz_amk(cnf, all_ov, bar_K_act)
                        elif k_rem == 0:
                            for lit in ov_lits:
                                cnf.add([-lit])
                            for i in both_free:
                                cnf.add([x[a][i], x[b][i]])
                        elif len(ov_lits) + len(both_free) > k_rem:
                            for i in both_free:
                                yi = cnf.new_var()
                                cnf.add([x[a][i], x[b][i], yi])
                                ov_lits.append(yi)
                            add_sinz_amk(cnf, ov_lits, k_rem)
        elif K == 0:
            for i in active:
                add_amo(cnf, [x[a][i] for a in range(M) if fixed[a][i] != 0])
        else:
            use_bit_pair = False
            exact_steiner = False
            allowed_pairs: list[tuple[int, int]] = []
            if K == 1:
                allowed_pairs = [
                    (u, v) for idx, u in enumerate(active)
                    for v in active[idx + 1:] if v not in adj[u]
                ]
                exact_steiner = M * w * (w - 1) // 2 == len(allowed_pairs)
                use_bit_pair = exact_steiner or (
                    len(allowed_pairs) * 3 * M < (M * (M - 1) // 2) * (n_act + 2 * p)
                )
            if use_bit_pair:
                for u, v in allowed_pairs:
                    fixed_ones = [a for a in range(M) if fixed[a][u] == 1 and fixed[a][v] == 1]
                    if len(fixed_ones) == 1:
                        a0 = fixed_ones[0]
                        for a in range(M):
                            if a == a0 or fixed[a][u] == 0 or fixed[a][v] == 0:
                                continue
                            if fixed[a][u] == 1:
                                cnf.add([-x[a][v]])
                            elif fixed[a][v] == 1:
                                cnf.add([-x[a][u]])
                            else:
                                cnf.add([-x[a][u], -x[a][v]])
                        continue
                    pair_lits: list[int] = []
                    for a in range(M):
                        if fixed[a][u] == 0 or fixed[a][v] == 0:
                            continue
                        if fixed[a][u] == 1 and fixed[a][v] is None:
                            pair_lits.append(x[a][v])
                        elif fixed[a][v] == 1 and fixed[a][u] is None:
                            pair_lits.append(x[a][u])
                        else:
                            pv = cnf.new_var()
                            cnf.add([-x[a][u], -x[a][v], pv])
                            if exact_steiner:
                                cnf.add([-pv, x[a][u]])
                                cnf.add([-pv, x[a][v]])
                            pair_lits.append(pv)
                    if exact_steiner and not pair_lits:
                        for a in range(M):
                            pv = cnf.new_var()
                            cnf.add([-x[a][u], -x[a][v], pv])
                            cnf.add([-pv, x[a][u]])
                            cnf.add([-pv, x[a][v]])
                            pair_lits.append(pv)
                    add_amo(cnf, pair_lits)
                    if exact_steiner:
                        cnf.add(pair_lits)
            else:
                for a in range(M):
                    for b in range(a + 1, M):
                        k_rem = K
                        ov_lits = []
                        defer: list[list[tuple[int, int | None, int | None]]] = []
                        for clq in cliques:
                            hit = False
                            cands: list[tuple[int, int | None, int | None]] = []
                            for i in clq:
                                fa, fb = fixed[a][i], fixed[b][i]
                                if fa == 0 or fb == 0:
                                    continue
                                if fa == 1 and fb == 1:
                                    hit = True
                                    break
                                cands.append((i, fa, fb))
                            if hit:
                                k_rem -= 1
                            elif len(cands) == 1 and cands[0][1] == 1:
                                ov_lits.append(x[b][cands[0][0]])
                            elif len(cands) == 1 and cands[0][2] == 1:
                                ov_lits.append(x[a][cands[0][0]])
                            elif cands:
                                defer.append(cands)
                        if k_rem < 0:
                            all_ov = []
                            for clq in cliques:
                                yk = cnf.new_var()
                                for i in clq:
                                    cnf.add([-x[a][i], -x[b][i], yk])
                                all_ov.append(yk)
                            add_sinz_amk(cnf, all_ov, K)
                        elif k_rem == 0:
                            for lit in ov_lits:
                                cnf.add([-lit])
                            for cands in defer:
                                for i, fa, fb in cands:
                                    if fa == 1:
                                        cnf.add([-x[b][i]])
                                    elif fb == 1:
                                        cnf.add([-x[a][i]])
                                    else:
                                        cnf.add([-x[a][i], -x[b][i]])
                        elif len(ov_lits) + len(defer) > k_rem:
                            for cands in defer:
                                yk = cnf.new_var()
                                for i, fa, fb in cands:
                                    if fa == 1:
                                        cnf.add([-x[b][i], yk])
                                    elif fb == 1:
                                        cnf.add([-x[a][i], yk])
                                    else:
                                        cnf.add([-x[a][i], -x[b][i], yk])
                                ov_lits.append(yk)
                            add_sinz_amk(cnf, ov_lits, k_rem)

    # Symmetry breaking: row-lex + twin-class col-lex
    if M >= 2 and n_act >= 1:
        strict_row = d_min >= 1
        lex_cols = pi[:-1] if (strict_row and n_act >= 2) else pi
        for a in range(M - 1):
            add_lex_ge(cnf, [x[a][i] for i in lex_cols], [x[a + 1][i] for i in lex_cols], strict_row)
    for cls in twin_classes:
        for r in range(len(cls) - 1):
            u, v = cls[r], cls[r + 1]
            add_lex_ge(cnf, [x[a][u] for a in range(M)], [x[a][v] for a in range(M)], False)

    # Sound Johnson column-weight bounds
    if strict_dist and w >= 1 and n_act >= 1:
        cell_budget = 60000
        for idx, i in enumerate(pi):
            lo_i, hi_i = L_col[i], U[i]
            if idx == 0 and lo_i <= hi_i:
                continue
            if lo_i <= 0 and hi_i >= M:
                continue
            if hi_i == 1 and lo_i <= 0:
                add_amo(cnf, [x[a][i] for a in range(M) if fixed[a][i] != 0])
                continue
            if lo_i > hi_i:
                add_sinz_amk(cnf, [x[a][i] for a in range(M)], hi_i)
                add_sinz_amk(cnf, [-x[a][i] for a in range(M)], M - lo_i)
                continue
            ones_f = sum(1 for a in range(M) if fixed[a][i] == 1)
            free_c = [x[a][i] for a in range(M) if fixed[a][i] is None]
            alo, ahi = max(0, lo_i - ones_f), hi_i - ones_f
            if 0 <= alo <= ahi <= len(free_c):
                width = min(ahi, len(free_c) - alo) if alo > 0 else ahi
                cost = len(free_c) * width
                if cost <= cell_budget:
                    cell_budget -= cost
                    add_cardinality_bounds(cnf, free_c, alo, ahi)

    return cnf.nvars, cnf.clauses, {"M": M, "N": N, "x": x}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    M = int(instance["M"])
    N = int(instance["N"])
    if M == 0:
        return {"codewords": []}
    if N == 0:
        return {"codewords": [[] for _ in range(M)]}
    pos = {lit for lit in model_lits if lit > 0}
    return {"codewords": [[1 if v in pos else 0 for v in row] for row in meta["x"]]}
