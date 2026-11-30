import math


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = int(instance["n"])
    if n == 0:
        return 1, [[1]], {"n": 0, "vmap": []}

    raw_lists = instance["lists"]
    lists_norm = [sorted(set(int(c) for c in raw_lists[v])) for v in range(n)]
    if any(not lst for lst in lists_norm):
        return 1, [[1], [-1]], {"n": n, "vmap": []}

    nvars = 0
    clauses: list[list[int]] = []

    def new_var() -> int:
        nonlocal nvars
        nvars += 1
        return nvars

    def emit_amo(lits: list[int]) -> None:
        m = len(lits)
        if m <= 1:
            return
        if m <= 7:
            for i in range(m):
                li = -lits[i]
                for j in range(i + 1, m):
                    clauses.append([li, -lits[j]])
            return
        p = math.isqrt(m)
        q = (m + p - 1) // p
        if p == 2:
            r = new_var()
            row_lits = [r, -r]
        else:
            row_lits = [new_var() for _ in range(p)]
            emit_amo(row_lits)
        col_lits = [new_var() for _ in range(q)]
        emit_amo(col_lits)
        for idx, lit in enumerate(lits):
            clauses.append([-lit, row_lits[idx // q]])
            clauses.append([-lit, col_lits[idx % q]])

    def emit_at_most_k(lits: list[int], k: int) -> None:
        m = len(lits)
        if k >= m:
            return
        if k == 0:
            for lit in lits:
                clauses.append([-lit])
            return
        if k == 1:
            emit_amo(lits)
            return
        if k == m - 1:
            clauses.append([-lit for lit in lits])
            return
        s_prev: dict[int, int] = {0: lits[0]}
        for i in range(1, m - 1):
            x = lits[i]
            j_min = max(0, k - (m - 1 - i))
            j_max = min(i, k - 1)
            s_curr: dict[int, int] = {}
            for j in range(j_min, j_max + 1):
                sv = new_var()
                s_curr[j] = sv
                if j == 0:
                    clauses.append([-x, sv])
                    clauses.append([-s_prev[0], sv])
                else:
                    clauses.append([-x, -s_prev[j - 1], sv])
                    if j in s_prev:
                        clauses.append([-s_prev[j], sv])
            if i >= k:
                clauses.append([-x, -s_prev[k - 1]])
            s_prev = s_curr
        clauses.append([-lits[m - 1], -s_prev[k - 1]])

    lit_map: list[dict[int, int]] = [{} for _ in range(n)]
    vmap: list[list] = []
    for v in range(n):
        lst = lists_norm[v]
        ln = len(lst)
        if ln == 1:
            x = new_var()
            lit_map[v][lst[0]] = x
            clauses.append([x])
            vmap.append([0, lst[0]])
        elif ln == 2:
            y = new_var()
            lit_map[v][lst[0]] = y
            lit_map[v][lst[1]] = -y
            vmap.append([1, y, lst[0], lst[1]])
        else:
            v_vars: list[int] = []
            pairs: list[list[int]] = []
            lm = lit_map[v]
            for c in lst:
                x = new_var()
                lm[c] = x
                v_vars.append(x)
                pairs.append([c, x])
            clauses.append(v_vars)
            emit_amo(v_vars)
            vmap.append([2, pairs])

    lists_set = [set(lst) for lst in lists_norm]
    active_edges: list[tuple[int, int]] = []
    seen_edges: set[tuple[int, int]] = set()
    adj_active: list[set[int]] = [set() for _ in range(n)]
    for e in instance["edges"]:
        u, v = int(e[0]), int(e[1])
        if u == v:
            for c in lists_norm[u]:
                clauses.append([-lit_map[u][c]])
            continue
        if u > v:
            u, v = v, u
        if (u, v) in seen_edges:
            continue
        seen_edges.add((u, v))
        if not lists_set[u].isdisjoint(lists_set[v]):
            active_edges.append((u, v))
            adj_active[u].add(v)
            adj_active[v].add(u)

    tight_cliques: dict[frozenset[int], set[int]] = {}
    slack_cliques: dict[frozenset[int], tuple[int, set[int]]] = {}
    large_cliques: dict[frozenset[int], set[int]] = {}
    clique_covered_edges: set[tuple[int, int]] = set()

    def grow_clique(init_q: list[int], cand: set[int], u_cols: set[int]) -> None:
        q = list(init_q)
        u_cur = set(u_cols)
        best_slack: tuple[int, list[int], set[int]] | None = None
        if len(q) >= 3:
            sl = len(u_cur) - len(q)
            if sl == 0:
                tight_cliques[frozenset(q)] = set(u_cur)
            elif sl == 1 or (sl == 2 and len(q) >= 4 and len(u_cur) <= 16):
                best_slack = (sl, list(q), set(u_cur))
        while cand:
            min_d = 1 << 30
            tied: list[int] = []
            for w in cand:
                d = len(lists_set[w] - u_cur)
                if d < min_d:
                    min_d = d
                    tied = [w]
                elif d == min_d:
                    tied.append(w)
            if len(tied) == 1:
                best_w = tied[0]
            else:
                if len(tied) > 64:
                    tied.sort(key=lambda w: (-len(adj_active[w]), len(lists_norm[w]), w))
                    tied = tied[:64]
                best_w = min(
                    tied,
                    key=lambda w: (-len(adj_active[w] & cand), len(lists_norm[w]), w),
                )
            q.append(best_w)
            u_cur |= lists_set[best_w]
            cand = cand & adj_active[best_w]
            sl = len(u_cur) - len(q)
            if sl < 0:
                break
            if len(q) >= 3:
                if sl == 0:
                    tight_cliques[frozenset(q)] = set(u_cur)
                elif sl == 1 or (sl == 2 and len(q) >= 4 and len(u_cur) <= 16):
                    if best_slack is None or sl < best_slack[0] or (
                        sl == best_slack[0] and len(q) > len(best_slack[1])
                    ):
                        best_slack = (sl, list(q), set(u_cur))
        if best_slack is not None:
            fq = frozenset(best_slack[1])
            if fq not in tight_cliques and fq not in slack_cliques:
                slack_cliques[fq] = (best_slack[0], best_slack[2])
        if len(q) >= 12:
            large_cliques[frozenset(q)] = set(u_cur)
        if len(q) <= 150:
            sq = sorted(q)
            for i in range(len(sq)):
                ui = sq[i]
                for j in range(i + 1, len(sq)):
                    clique_covered_edges.add((ui, sq[j]))

    verts_by_prio = sorted(range(n), key=lambda v: (len(lists_norm[v]), -len(adj_active[v]), v))
    for v in verts_by_prio[:250]:
        if len(adj_active[v]) >= 2:
            grow_clique([v], set(adj_active[v]), lists_set[v])

    edge_seeds = 0
    for u in verts_by_prio:
        if edge_seeds >= 300:
            break
        au = adj_active[u]
        if len(au) < 2:
            continue
        for v in sorted(au):
            if v <= u or (u, v) in clique_covered_edges:
                continue
            cand = au & adj_active[v]
            if cand:
                grow_clique([u, v], cand, lists_set[u] | lists_set[v])
                edge_seeds += 1
                if edge_seeds >= 300:
                    break

    amo_covered_edges: set[tuple[int, int]] = set()
    for fq, u_cols in sorted(large_cliques.items(), key=lambda it: (-len(it[0]), sorted(it[0]))):
        sq = sorted(fq)
        m_q = len(sq)
        tot_pairs = m_q * (m_q - 1) // 2
        uncov = 0
        for i in range(m_q):
            ui = sq[i]
            for j in range(i + 1, m_q):
                if (ui, sq[j]) not in amo_covered_edges:
                    uncov += 1
        if uncov * 10 < tot_pairs * 7:
            continue
        for c in sorted(u_cols):
            q_c = [lit_map[v][c] for v in sq if c in lists_set[v]]
            if len(q_c) >= 2:
                emit_amo(q_c)
        for i in range(m_q):
            ui = sq[i]
            for j in range(i + 1, m_q):
                amo_covered_edges.add((ui, sq[j]))

    for u, v in active_edges:
        if (u, v) in amo_covered_edges:
            continue
        lu, lv = lists_norm[u], lists_norm[v]
        lmu, lmv = lit_map[u], lit_map[v]
        if len(lu) <= len(lv):
            sv = lists_set[v]
            for c in lu:
                if c in sv:
                    clauses.append([-lmu[c], -lmv[c]])
        else:
            su = lists_set[u]
            for c in lv:
                if c in su:
                    clauses.append([-lmu[c], -lmv[c]])

    tight_sorted = sorted(tight_cliques.items(), key=lambda it: (len(it[0]), sorted(it[0])))
    for fq, u_cols in tight_sorted[:400]:
        sq = sorted(fq)
        for c in sorted(u_cols):
            clauses.append([lit_map[v][c] for v in sq if c in lists_set[v]])

    slack_sorted = sorted(
        ((sl, fq, u_cols) for fq, (sl, u_cols) in slack_cliques.items() if fq not in tight_cliques),
        key=lambda it: (it[0], -len(it[1]), sorted(it[1])),
    )
    slack_budget = max(64, n)
    clause_before_slack = len(clauses)
    for sl, fq, u_cols in slack_sorted[:slack_budget]:
        if len(clauses) - clause_before_slack > 15000:
            break
        sq = sorted(fq)
        used_u_vars: set[int] = set()
        neg_u: list[int] = []
        for c in sorted(u_cols):
            q_c = [v for v in sq if c in lists_set[v]]
            if len(q_c) == 1:
                l_vc = lit_map[q_c[0]][c]
                if abs(l_vc) not in used_u_vars:
                    used_u_vars.add(abs(l_vc))
                    neg_u.append(-l_vc)
                    continue
            u_var = new_var()
            clauses.append([-u_var] + [lit_map[v][c] for v in q_c])
            used_u_vars.add(u_var)
            neg_u.append(-u_var)
        emit_at_most_k(neg_u, sl)

    color_verts: dict[int, list[int]] = {}
    for v in range(n):
        for c in lists_norm[v]:
            color_verts.setdefault(c, []).append(v)
    sym_groups: dict[tuple[int, ...], list[int]] = {}
    for c, verts in sorted(color_verts.items()):
        sym_groups.setdefault(tuple(verts), []).append(c)

    vp_var_budget = 8000
    for verts_tup, cols in sorted(sym_groups.items(), key=lambda it: (-len(it[1]), -len(it[0]), it[1][0])):
        k = len(cols)
        if k < 2:
            continue
        if len(verts_tup) == 1:
            v0 = verts_tup[0]
            for c in cols[1:]:
                clauses.append([-lit_map[v0][c]])
            continue
        vc_set = set(verts_tup)
        v_start = min(verts_tup, key=lambda v: (len(lists_norm[v]), -len(adj_active[v] & vc_set), v))
        q_c = [v_start]
        cand = adj_active[v_start] & vc_set
        while cand:
            w = min(cand, key=lambda u: (len(lists_norm[u]), -len(adj_active[u] & cand), u))
            q_c.append(w)
            cand = cand & adj_active[w]
        q_pure = [v for v in q_c if len(lists_norm[v]) == k]
        p = min(len(q_pure), k)
        for i in range(p):
            clauses.append([lit_map[q_pure[i]][cols[i]]])
        c_rem = cols[p:]
        k_rem = len(c_rem)
        if k_rem < 2:
            continue
        pinned_set = set(q_pure[:p])
        qc_set = set(q_c)
        rem_q = [v for v in q_c if v not in pinned_set]
        rem_other = sorted(
            (v for v in verts_tup if v not in qc_set),
            key=lambda v: (-len(adj_active[v] & qc_set), len(lists_norm[v]), -len(adj_active[v]), v),
        )
        rem_verts = rem_q + rem_other
        if not rem_verts:
            continue
        max_m = 1 + vp_var_budget // (k_rem - 1) if vp_var_budget >= k_rem - 1 else 1
        m_limit = min(len(rem_verts), max_m, max(24, 3000 // k_rem))
        v0 = rem_verts[0]
        for j in range(1, k_rem):
            clauses.append([-lit_map[v0][c_rem[j]]])
        prev_seen: list[int | None] = [None] * (k_rem - 1)
        prev_seen[0] = lit_map[v0][c_rem[0]]
        for i in range(1, m_limit):
            vi = rem_verts[i]
            for j in range(1, k_rem):
                ps = prev_seen[j - 1]
                l_ij = lit_map[vi][c_rem[j]]
                clauses.append([-l_ij] if ps is None else [-l_ij, ps])
            if i + 1 < m_limit:
                for j in range(min(i, k_rem - 2) + 1):
                    l_ij = lit_map[vi][c_rem[j]]
                    ps = prev_seen[j]
                    if ps is None:
                        prev_seen[j] = l_ij
                    else:
                        sv = new_var()
                        vp_var_budget -= 1
                        clauses.append([-sv, ps, l_ij])
                        prev_seen[j] = sv

    return nvars, clauses, {"n": n, "vmap": vmap}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    n = int(meta["n"])
    if n == 0:
        return {"coloring": []}
    pos = {lit for lit in model_lits if lit > 0}
    coloring: list[int] = []
    for entry in meta["vmap"]:
        kind = entry[0]
        if kind == 0:
            coloring.append(entry[1])
        elif kind == 1:
            coloring.append(entry[2] if entry[1] in pos else entry[3])
        else:
            chosen = entry[1][0][0]
            for c, var in entry[1]:
                if var in pos:
                    chosen = c
                    break
            coloring.append(chosen)
    return {"coloring": coloring}
