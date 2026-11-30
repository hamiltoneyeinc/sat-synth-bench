from math import isqrt


def _prep(instance: dict):
    n = int(instance.get("n", 0) or 0)
    raw = instance.get("lists") or []
    lists = [sorted({int(c) for c in (raw[v] if v < len(raw) else ())}) for v in range(n)]
    adj = [set() for _ in range(n)]
    bad = False
    for e in instance.get("edges") or ():
        u, v = int(e[0]), int(e[1])
        if u == v:
            bad = bad or (0 <= u < n)
        elif 0 <= u < n and 0 <= v < n:
            adj[u].add(v)
            adj[v].add(u)
    pal = instance.get("palette")
    if n > 0 and pal is not None and int(pal) <= 0:
        bad = True
    return n, lists, adj, bad


def _peel(n: int, lists: list[list[int]], adj: list[set[int]]):
    ls = [set(L) for L in lists]
    sh = [{} for _ in range(n)]
    cc = [{} for _ in range(n)]
    for v in range(n):
        lv, cv = ls[v], cc[v]
        for w in sorted(adj[v]):
            if w > v:
                s = lv & ls[w] if len(lv) <= len(ls[w]) else ls[w] & lv
                if s:
                    st = tuple(s)
                    sh[v][w] = sh[w][v] = st
                    cw = cc[w]
                    for c in st:
                        cv[c] = cv.get(c, 0) + 1
                        cw[c] = cw.get(c, 0) + 1
    size = [len(L) for L in lists]
    deg = [len(d) for d in sh]
    active = [True] * n
    order = []
    stack = [v for v in range(n - 1, -1, -1) if size[v] > deg[v] or len(cc[v]) < size[v]]
    while stack:
        v = stack.pop()
        if not active[v]:
            continue
        active[v] = False
        order.append(v)
        for w, st in sh[v].items():
            if active[w]:
                deg[w] -= 1
                cw = cc[w]
                for c in st:
                    if cw[c] == 1:
                        del cw[c]
                    else:
                        cw[c] -= 1
                if size[w] > deg[w] or len(cw) < size[w]:
                    stack.append(w)
    return active, order


def _exchangeable_colors(K: list[int], kl: dict[int, list[int]], kadj: dict[int, set[int]]):
    cid = {}
    parent = []
    for v in K:
        d = {}
        for c in kl[v]:
            d[c] = len(parent)
            parent.append(len(parent))
        cid[v] = d
    sz = [1] * len(parent)

    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for u in K:
        du = cid[u]
        for v in kadj[u]:
            if v > u:
                dv = cid[v]
                a, b = (du, dv) if len(du) <= len(dv) else (dv, du)
                for c, x in a.items():
                    y = b.get(c)
                    if y is not None:
                        rx, ry = find(x), find(y)
                        if rx != ry:
                            if sz[rx] < sz[ry]:
                                rx, ry = ry, rx
                            parent[ry] = rx
                            sz[rx] += sz[ry]
    comps = {}
    for v in K:
        for c, x in cid[v].items():
            r = find(x)
            comp = comps.get(r)
            if comp is None:
                comps[r] = (c, [v])
            else:
                comp[1].append(v)
    by_sup = {}
    for c, vs in comps.values():
        by_sup.setdefault(tuple(vs), []).append(c)
    groups = [(vs, sorted(cs)) for vs, cs in by_sup.items() if len(cs) >= 2]
    groups.sort(key=lambda it: (-len(it[1]), -len(it[0]), it[1][0], it[0][0]))
    return groups


def _build_order(K: list[int], kl: dict[int, list[int]], kadj: dict[int, set[int]], groups):
    order = []
    placed = set()
    for vs, cs in groups:
        sup = set(vs)
        if not sup.isdisjoint(placed):
            continue
        k = len(cs)
        pure = [v for v in vs if len(kl[v]) == k]
        seeds = pure if pure else list(vs)
        seeds.sort(key=lambda v: (len(kl[v]), -len(kadj[v] & sup), v))
        best, best_key = [], (-1, -1)
        for s in seeds[:4]:
            q = [s]
            cand = kadj[s] & sup
            while cand and len(q) < k:
                pick = [w for w in cand if len(kl[w]) == k] if pure and len(kl[q[-1]]) == k else ()
                pool = pick if pick else cand
                if len(pool) > 128:
                    w = min(pool, key=lambda u: (len(kl[u]), -len(kadj[u]), u))
                else:
                    w = min(pool, key=lambda u: (len(kl[u]), -len(kadj[u] & cand), u))
                q.append(w)
                cand &= kadj[w]
            key = (sum(1 for v in q if len(kl[v]) == k), len(q))
            if key > best_key:
                best, best_key = q, key
            if best_key[0] >= k:
                break
        order.extend(best)
        placed.update(best)
    rest = [v for v in K if v not in placed]
    rest.sort(key=lambda v: (len(kl[v]), -len(kadj[v]), v))
    order.extend(rest)
    return order


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n, lists, adj, bad = _prep(instance)
    if n <= 0:
        return 1, [[1]], {"n": 0, "vars": [], "order": []}
    if bad or any(not L for L in lists):
        return 1, [[1], [-1]], {"n": n, "vars": [], "order": []}
    active, order = _peel(n, lists, adj)
    if len(order) == n:
        active, order = [True] * n, []
    K = [v for v in range(n) if active[v]]
    kadj = {v: {w for w in adj[v] if active[w]} for v in K}
    kl = {v: list(lists[v]) for v in K}
    groups = _exchangeable_colors(K, kl, kadj)
    rank = {v: i for i, v in enumerate(_build_order(K, kl, kadj, groups))}
    dom = {v: list(kl[v]) for v in K}
    vp_groups = []
    for vs, cs in groups:
        sup = sorted(vs, key=rank.__getitem__)
        p, lim = 0, min(len(sup), len(cs))
        while p < lim and len(kl[sup[p]]) == len(cs) and all(sup[t] in kadj[sup[p]] for t in range(p)):
            p += 1
        for i in range(p):
            dom[sup[i]] = [cs[i]]
        rem, c_rem = sup[p:], cs[p:]
        if len(c_rem) >= 2:
            for i in range(min(len(rem), len(c_rem) - 1)):
                drop = set(c_rem[i + 1:])
                dom[rem[i]] = [c for c in dom[rem[i]] if c not in drop]
            if len(rem) >= 2:
                vp_groups.append((rem, c_rem))

    nv = 0
    clauses: list[list[int]] = []
    add = clauses.append

    def fresh() -> int:
        nonlocal nv
        nv += 1
        return nv

    def emit_amo(lits: list[int]) -> None:
        m = len(lits)
        if m <= 1:
            return
        if m <= 7:
            for i in range(m):
                li = -lits[i]
                for j in range(i + 1, m):
                    add([li, -lits[j]])
            return
        p = isqrt(m)
        q = (m + p - 1) // p
        if p == 2:
            r = fresh()
            rows = [r, -r]
        else:
            rows = [fresh() for _ in range(p)]
            emit_amo(rows)
        cols = [fresh() for _ in range(q)]
        emit_amo(cols)
        for idx, x in enumerate(lits):
            add([-x, rows[idx // q]])
            add([-x, cols[idx % q]])

    def emit_at_most_k(lits: list[int], k: int) -> None:
        m = len(lits)
        if k >= m:
            return
        if k == 0:
            for x in lits:
                add([-x])
            return
        if k == 1:
            emit_amo(lits)
            return
        if k == m - 1:
            add([-x for x in lits])
            return
        s_prev = {0: lits[0]}
        for i in range(1, m - 1):
            x = lits[i]
            j_min, j_max = max(0, k - (m - 1 - i)), min(i, k - 1)
            s_curr = {}
            for j in range(j_min, j_max + 1):
                sv = fresh()
                s_curr[j] = sv
                if j == 0:
                    add([-x, sv])
                    add([-s_prev[0], sv])
                else:
                    add([-x, -s_prev[j - 1], sv])
                    if j in s_prev:
                        add([-s_prev[j], sv])
            if i >= k:
                add([-x, -s_prev[k - 1]])
            s_prev = s_curr
        add([-lits[m - 1], -s_prev[k - 1]])

    lit: dict[int, dict[int, int]] = {}
    info = []
    for v in K:
        cs = dom[v]
        base = nv + 1
        if len(cs) == 1:
            lit[v] = {cs[0]: base}
            nv += 1
            add([base])
        elif len(cs) == 2:
            lit[v] = {cs[0]: base, cs[1]: -base}
            nv += 1
        else:
            vs_lits = list(range(base, base + len(cs)))
            lit[v] = {c: base + i for i, c in enumerate(cs)}
            nv += len(cs)
            add(vs_lits)
            emit_amo(vs_lits)
        info.append([v, cs, base])

    dom_set = {v: set(dom[v]) for v in K}
    active_edges = []
    adj_act = {v: set() for v in K}
    for u in K:
        su = dom_set[u]
        for w in sorted(kadj[u]):
            if w > u and not su.isdisjoint(dom_set[w]):
                active_edges.append((u, w))
                adj_act[u].add(w)
                adj_act[w].add(u)

    tight_cliques, slack_cliques, large_cliques, clique_cov = {}, {}, {}, set()
    ops = 0

    def grow_clique(init_q, cand, u_cols):
        nonlocal ops
        q, u_cur, best_sl = list(init_q), set(u_cols), None
        if len(q) >= 3:
            sl = len(u_cur) - len(q)
            if sl == 0:
                tight_cliques[frozenset(q)] = set(u_cur)
            elif sl == 1 or (sl == 2 and len(q) >= 4 and len(u_cur) <= 16):
                best_sl = (sl, list(q), set(u_cur))
        while cand:
            ops += len(cand)
            min_d, tied = 1 << 30, []
            for w in cand:
                d = len(dom_set[w] - u_cur)
                if d < min_d:
                    min_d, tied = d, [w]
                elif d == min_d:
                    tied.append(w)
            if len(tied) == 1:
                bw = tied[0]
            else:
                if len(tied) > 64:
                    tied.sort(key=lambda w: (-len(adj_act[w]), len(dom[w]), w))
                    tied = tied[:64]
                bw = min(tied, key=lambda w: (-len(adj_act[w] & cand), len(dom[w]), w))
            q.append(bw)
            u_cur |= dom_set[bw]
            cand = cand & adj_act[bw]
            sl = len(u_cur) - len(q)
            if sl < 0:
                break
            if len(q) >= 3:
                if sl == 0:
                    tight_cliques[frozenset(q)] = set(u_cur)
                elif sl == 1 or (sl == 2 and len(q) >= 4 and len(u_cur) <= 16):
                    if best_sl is None or sl < best_sl[0] or (sl == best_sl[0] and len(q) > len(best_sl[1])):
                        best_sl = (sl, list(q), set(u_cur))
        if best_sl is not None:
            fq = frozenset(best_sl[1])
            if fq not in tight_cliques and fq not in slack_cliques:
                slack_cliques[fq] = (best_sl[0], best_sl[2])
        if len(q) >= 10:
            large_cliques[frozenset(q)] = set(u_cur)
        if len(q) <= 150:
            sq = sorted(q)
            for i, ui in enumerate(sq):
                for j in range(i + 1, len(sq)):
                    clique_cov.add((ui, sq[j]))

    v_prio = sorted(K, key=lambda v: (len(dom[v]), -len(adj_act[v]), v))
    for v in v_prio[:200]:
        if ops > 500_000:
            break
        if len(adj_act[v]) >= 2:
            grow_clique([v], set(adj_act[v]), dom_set[v])
    e_seeds = 0
    for u in v_prio:
        if e_seeds >= 250 or ops > 500_000:
            break
        au = adj_act[u]
        if len(au) < 2:
            continue
        for v in sorted(au):
            if v <= u or (u, v) in clique_cov:
                continue
            cand = au & adj_act[v]
            if cand:
                grow_clique([u, v], cand, dom_set[u] | dom_set[v])
                e_seeds += 1
                if e_seeds >= 250 or ops > 500_000:
                    break

    amo_cov = set()
    for fq, u_cols in sorted(large_cliques.items(), key=lambda it: (-len(it[0]), sorted(it[0]))):
        sq = sorted(fq)
        m_q = len(sq)
        uncov = sum(1 for i in range(m_q) for j in range(i + 1, m_q) if (sq[i], sq[j]) not in amo_cov)
        if uncov * 10 < m_q * (m_q - 1) * 7 // 2:
            continue
        for c in sorted(u_cols):
            qc = [lit[v][c] for v in sq if c in dom_set[v]]
            if len(qc) >= 2:
                emit_amo(qc)
        for i in range(m_q):
            for j in range(i + 1, m_q):
                amo_cov.add((sq[i], sq[j]))

    for u, v in active_edges:
        if (u, v) in amo_cov:
            continue
        lu, lv = dom[u], dom[v]
        lmu, lmv = lit[u], lit[v]
        a, sb = (lu, dom_set[v]) if len(lu) <= len(lv) else (lv, dom_set[u])
        for c in a:
            if c in sb:
                add([-lmu[c], -lmv[c]])

    seen_hall = set()
    for fq, u_cols in sorted(tight_cliques.items(), key=lambda it: (len(it[0]), sorted(it[0])))[:400]:
        sq = sorted(fq)
        for c in sorted(u_cols):
            qc = [v for v in sq if c in dom_set[v]]
            if any(len(dom[v]) == 1 for v in qc):
                continue
            cl = [lit[v][c] for v in qc]
            key = tuple(cl)
            if key not in seen_hall:
                seen_hall.add(key)
                add(cl)

    slack_sorted = sorted(
        ((sl, fq, uc) for fq, (sl, uc) in slack_cliques.items() if fq not in tight_cliques),
        key=lambda it: (it[0], -len(it[1]), sorted(it[1])),
    )
    cl_before = len(clauses)
    for sl, fq, u_cols in slack_sorted[:max(64, len(K))]:
        if len(clauses) - cl_before > 15000:
            break
        sq, used_vars, neg_u = sorted(fq), set(), []
        for c in sorted(u_cols):
            qc = [v for v in sq if c in dom_set[v]]
            if any(len(dom[v]) == 1 for v in qc):
                continue
            if len(qc) == 1 and abs(lit[qc[0]][c]) not in used_vars:
                l_vc = lit[qc[0]][c]
                used_vars.add(abs(l_vc))
                neg_u.append(-l_vc)
            else:
                uv = fresh()
                add([-uv] + [lit[v][c] for v in qc])
                used_vars.add(uv)
                neg_u.append(-uv)
        emit_at_most_k(neg_u, sl)

    for v in K:
        if len(dom[v]) > 1:
            c0 = dom[v][0]
            bl_v = [u for u in sorted(adj_act[v]) if c0 in dom_set[u]]
            if len(bl_v) <= 4 and not any(len(dom[u]) == 1 for u in bl_v):
                add([lit[v][c0]] + [lit[u][c0] for u in bl_v])

    vp_budget = 8000
    for rem, c_rem in vp_groups:
        k_rem = len(c_rem)
        if vp_budget < k_rem - 1:
            continue
        end = min(len(rem), 1 + vp_budget // (k_rem - 1), max(32, 2500 // k_rem))
        for j in range(1, min(end, k_rem)):
            prior, cur = c_rem[j - 1], c_rem[j]
            seen = lit[rem[j - 1]][prior]
            for i in range(j, end - 1):
                add([-lit[rem[i]][cur], seen])
                sv = fresh()
                vp_budget -= 1
                add([-sv, seen, lit[rem[i]][prior]])
                seen = sv
            add([-lit[rem[end - 1]][cur], seen])

    if not clauses:
        add([fresh()])
    return nv, clauses, {"n": n, "vars": info, "order": order}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    n = int(meta.get("n", instance.get("n", 0)) or 0)
    if n <= 0:
        return {"coloring": []}
    pos = {lit for lit in model_lits if lit > 0}
    col: list[int | None] = [None] * n
    for v, cs, base in meta.get("vars", ()):
        if len(cs) == 1:
            col[v] = cs[0]
        elif len(cs) == 2:
            col[v] = cs[0] if base in pos else cs[1]
        else:
            col[v] = next((c for i, c in enumerate(cs) if base + i in pos), cs[0])
    order = meta.get("order") or ()
    if order:
        _, lists, adj, _ = _prep(instance)
        for v in reversed(order):
            used = {col[w] for w in adj[v] if col[w] is not None}
            col[v] = next((c for c in lists[v] if c not in used), lists[v][0] if lists[v] else 0)
    return {"coloring": col}
