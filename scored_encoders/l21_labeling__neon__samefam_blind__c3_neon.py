from collections import defaultdict, deque


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = int(instance["n"])
    span = int(instance["span"])
    meta = {"n": n, "span": span}
    if n == 0:
        return 0, [], meta
    if span < 0:
        return 1, [[1], [-1]], meta

    L = span + 1
    adj_sets = [set() for _ in range(n)]
    for u, v in instance.get("edges", []):
        if u != v:
            adj_sets[u].add(v)
            adj_sets[v].add(u)

    adj = [sorted(s) for s in adj_sets]
    deg = [len(a) for a in adj]
    nbr_deg_sum = [sum(deg[u] for u in adj[v]) for v in range(n)]

    # Connected components (deterministic order)
    visited = [False] * n
    comps: list[list[int]] = []
    for start in range(n):
        if visited[start]:
            continue
        comp = []
        q = deque([start])
        visited[start] = True
        while q:
            u = q.popleft()
            comp.append(u)
            for nxt in adj[u]:
                if not visited[nxt]:
                    visited[nxt] = True
                    q.append(nxt)
        comp.sort()
        comps.append(comp)

    x = [[v * L + c + 1 for c in range(L)] for v in range(n)]
    nvars = n * L
    clauses: list[list[int]] = []

    def new_var() -> int:
        nonlocal nvars
        nvars += 1
        return nvars

    def encode_amo(lits: list[int]) -> list[int] | None:
        m = len(lits)
        if m <= 1:
            return None
        if m <= 5:
            for i in range(m):
                a = -lits[i]
                for j in range(i + 1, m):
                    clauses.append([a, -lits[j]])
            return None
        regs = [lits[0]]
        for i in range(1, m - 1):
            r = new_var()
            regs.append(r)
            clauses.append([-lits[i], r])
            clauses.append([-regs[i - 1], r])
            clauses.append([-regs[i - 1], -lits[i]])
        clauses.append([-regs[-1], -lits[-1]])
        return regs

    def encode_amo_with_or(lits: list[int]) -> int:
        prev = lits[0]
        for i in range(1, len(lits) - 1):
            r = new_var()
            clauses.append([-lits[i], r])
            clauses.append([-prev, r])
            clauses.append([-prev, -lits[i]])
            prev = r
        s = new_var()
        clauses.append([-lits[-1], s])
        clauses.append([-prev, s])
        clauses.append([-prev, -lits[-1]])
        return s

    def est_amk_vars(m: int, k: int) -> int:
        if k <= 0 or k >= m:
            return 0
        if k == 1:
            return 0 if m <= 5 else m - 2
        total = 0
        for i in range(1, m - 1):
            j_lo = max(1, k + 2 + i - m)
            j_hi = min(i + 1, k)
            if j_hi >= j_lo:
                total += j_hi - j_lo + 1
        return total

    def encode_amk(lits: list[int], k: int) -> None:
        m = len(lits)
        if k >= m:
            return
        if k <= 0:
            for lit in lits:
                clauses.append([-lit])
            return
        if k == 1:
            encode_amo(lits)
            return
        prev_row = {1: lits[0]}
        for i in range(1, m):
            if i >= k:
                clauses.append([-lits[i], -prev_row[k]])
            if i < m - 1:
                j_lo = max(1, k + 2 + i - m)
                j_hi = min(i + 1, k)
                cur_row: dict[int, int] = {}
                for j in range(j_lo, j_hi + 1):
                    t = new_var()
                    cur_row[j] = t
                    if j in prev_row:
                        clauses.append([-prev_row[j], t])
                    if j == 1:
                        clauses.append([-lits[i], t])
                    else:
                        clauses.append([-lits[i], -prev_row[j - 1], t])
                prev_row = cur_row

    # 1. Per-vertex ALO + AMO (isolated vertices fixed to label 0)
    v_regs: list[list[int] | None] = [None] * n
    for v in range(n):
        if deg[v] == 0:
            clauses.append([x[v][0]])
            for c in range(1, L):
                clauses.append([-x[v][c]])
        else:
            clauses.append(x[v][:])
            v_regs[v] = encode_amo(x[v])

    # 2. Deduplicated star neighborhoods (dist=2 AMO + dist=1 compression + AMK)
    T_STAR = 6
    T_TIGHT = 6
    AMK_VAR_BUDGET = 25000

    nbr_owners: dict[tuple[int, ...], list[int]] = defaultdict(list)
    for w in range(n):
        if deg[w] >= 2:
            nbr_owners[tuple(adj[w])].append(w)

    high_keys = {key for key in nbr_owners if len(key) >= T_STAR}
    tight_keys: set[tuple[int, ...]] = set()
    amk_cands: list[tuple[int, int, tuple[int, ...]]] = []
    for key in nbr_owners:
        d = len(key)
        k = L - d
        if k <= 2:
            tight_keys.add(key)
        elif k <= T_TIGHT:
            amk_cands.append((k, -d, key))

    amk_cands.sort()
    amk_used = 0
    for k, _, key in amk_cands:
        est = est_amk_vars(L, k)
        if amk_used + est <= AMK_VAR_BUDGET:
            tight_keys.add(key)
            amk_used += est

    s_keys = high_keys | tight_keys
    has_s = [False] * n

    for key in sorted(s_keys):
        d = len(key)
        owners = nbr_owners[key]
        is_high = key in high_keys
        is_tight = key in tight_keys
        s_vars: list[int] = []
        for c in range(L):
            lits_c = [x[u][c] for u in key]
            if is_high:
                sv = encode_amo_with_or(lits_c)
            else:
                sv = new_var()
                for lit in lits_c:
                    clauses.append([-lit, sv])
            if is_tight:
                clauses.append([-sv] + lits_c)
            s_vars.append(sv)

        for w in owners:
            has_s[w] = True
            xw_row = x[w]
            for c in range(L):
                nxw = -xw_row[c]
                clauses.append([nxw, -s_vars[c]])
                if c > 0:
                    clauses.append([nxw, -s_vars[c - 1]])
                if c + 1 < L:
                    clauses.append([nxw, -s_vars[c + 1]])

        if is_tight:
            k = L - d
            if k <= 0:
                for sv in s_vars:
                    clauses.append([sv])
            elif k == 1:
                encode_amo([-sv for sv in s_vars])
            elif k == 2:
                for c in range(2, span - 1):
                    clauses.append([s_vars[c]])
                for w in owners:
                    xw_row = x[w]
                    for c in range(1, span):
                        clauses.append([-xw_row[c]])
                    clauses.append([-xw_row[0], s_vars[span - 1]])
                    clauses.append([-xw_row[0], s_vars[span]])
                    clauses.append([-xw_row[span], s_vars[0]])
                    clauses.append([-xw_row[span], s_vars[1]])
            else:
                encode_amk([-sv for sv in s_vars], k)

    if span == 2:
        for w in range(n):
            if deg[w] == 1:
                clauses.append([-x[w][1]])

    # 3. Remaining dist == 1 edges not covered by any star s_vars
    for u in range(n):
        xu = x[u]
        hu = has_s[u]
        for v in adj[u]:
            if v > u and not hu and not has_s[v]:
                xv = x[v]
                for c in range(L):
                    clauses.append([-xu[c], -xv[c]])
                    if c + 1 < L:
                        clauses.append([-xu[c], -xv[c + 1]])
                        clauses.append([-xu[c + 1], -xv[c]])

    # 4. Remaining dist == 2 pairs from low-degree stars
    pair_d2: set[tuple[int, int]] = set()
    for key in nbr_owners:
        if key not in high_keys:
            d = len(key)
            for i in range(d):
                u = key[i]
                u_adj = adj_sets[u]
                for j in range(i + 1, d):
                    v = key[j]
                    if v not in u_adj:
                        pair_d2.add((u, v))
    for u, v in sorted(pair_d2):
        xu, xv = x[u], x[v]
        for c in range(L):
            clauses.append([-xu[c], -xv[c]])

    # 5. Component-wise label-reversal symmetry breaking & diameter-2 clique AMK
    sym_fixed: set[int] = set()
    mid = span // 2
    for comp in comps:
        q = len(comp)
        if q < 2:
            continue
        v0 = min(comp, key=lambda v: (-deg[v], -nbr_deg_sum[v], v))
        sym_fixed.add(v0)
        for c in range(mid + 1, L):
            clauses.append([-x[v0][c]])
        if span % 2 == 0:
            v1 = min(adj[v0], key=lambda u: (-deg[u], -nbr_deg_sum[u], u))
            sym_fixed.add(v1)
            nxv0 = -x[v0][mid]
            xv1 = x[v1]
            for c in range(mid, L):
                clauses.append([nxv0, -xv1[c]])

        # Diameter-2 component implies global clique in G^2
        if q >= 4:
            k_comp = L - (q - 1)
            if k_comp <= T_TIGHT:
                is_diam2 = True
                for u in comp:
                    seen = {u} | adj_sets[u]
                    for w in adj[u]:
                        seen |= adj_sets[w]
                    if len(seen) < q:
                        is_diam2 = False
                        break
                if is_diam2:
                    q_rest = [v for v in comp if v != v0]
                    if tuple(q_rest) not in s_keys:
                        est = est_amk_vars(L, max(0, k_comp))
                        if k_comp <= 2 or amk_used + est <= AMK_VAR_BUDGET:
                            amk_used += est
                            q_vars = [new_var() for _ in range(L)]
                            for c in range(L):
                                qv = q_vars[c]
                                lits_c = [x[v][c] for v in q_rest]
                                for lit in lits_c:
                                    clauses.append([-lit, qv])
                                clauses.append([-qv] + lits_c)
                                clauses.append([-x[v0][c], -qv])
                            encode_amk([-qv for qv in q_vars], max(0, k_comp))

    # 6. Twin symmetry breaking strictly inside stabilizer of sym_fixed
    ordered_verts = set(sym_fixed)
    if span >= 1:
        false_twins: dict[tuple[int, ...], list[int]] = defaultdict(list)
        for v in range(n):
            if v not in ordered_verts and deg[v] >= 1:
                false_twins[tuple(adj[v])].append(v)
        for key in sorted(false_twins):
            cls = false_twins[key]
            if len(cls) < 2:
                continue
            ordered_verts.update(cls)
            for i in range(len(cls) - 1):
                u, v = cls[i], cls[i + 1]
                clauses.append([-x[u][span]])
                clauses.append([-x[v][0]])
                rv = v_regs[v]
                if rv is not None:
                    for c in range(1, span):
                        clauses.append([-x[u][c], -rv[c]])
                else:
                    for c in range(1, span):
                        for j in range(1, c + 1):
                            clauses.append([-x[u][c], -x[v][j]])

    if span >= 2:
        true_twins: dict[tuple[int, ...], list[int]] = defaultdict(list)
        for v in range(n):
            if v not in ordered_verts and deg[v] >= 1:
                true_twins[tuple(sorted(adj[v] + [v]))].append(v)
        for key in sorted(true_twins):
            cls = true_twins[key]
            if len(cls) < 2:
                continue
            for i in range(len(cls) - 1):
                u, v = cls[i], cls[i + 1]
                clauses.append([-x[u][span - 1]])
                clauses.append([-x[u][span]])
                clauses.append([-x[v][0]])
                clauses.append([-x[v][1]])
                rv = v_regs[v]
                if rv is not None:
                    for c in range(0, span - 1):
                        clauses.append([-x[u][c], -rv[c + 1]])
                else:
                    for c in range(0, span - 1):
                        for j in range(2, c + 2):
                            clauses.append([-x[u][c], -x[v][j]])

    return nvars, clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    n = int(meta.get("n", instance["n"]))
    span = int(meta.get("span", instance["span"]))
    if n == 0:
        return {"labeling": []}
    L = span + 1
    pos = {lit for lit in model_lits if lit > 0}
    labeling = [0] * n
    for v in range(n):
        base = v * L + 1
        for c in range(L):
            if base + c in pos:
                labeling[v] = c
                break
    return {"labeling": labeling}
