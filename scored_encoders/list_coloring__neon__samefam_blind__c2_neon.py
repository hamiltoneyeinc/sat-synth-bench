import math
from collections import defaultdict


class _CNF:
    def __init__(self) -> None:
        self.nvars = 0
        self.clauses: list[list[int]] = []

    def new_var(self) -> int:
        self.nvars += 1
        return self.nvars

    def amo(self, lits: list[int]) -> None:
        k = len(lits)
        if k <= 1:
            return
        if k <= 6:
            for i in range(k):
                a = -lits[i]
                for j in range(i + 1, k):
                    b = -lits[j]
                    if a == -b:
                        continue
                    self.clauses.append([a] if a == b else [a, b])
            return
        p = math.isqrt(k)
        if p * p < k:
            p += 1
        q = (k + p - 1) // p
        rows = (k + q - 1) // q
        r_vars = [self.new_var() for _ in range(rows)]
        c_vars = [self.new_var() for _ in range(q)]
        for idx, lit in enumerate(lits):
            self.clauses.append([-lit, r_vars[idx // q]])
            self.clauses.append([-lit, c_vars[idx % q]])
        self.amo(r_vars)
        self.amo(c_vars)

    def amk(self, lits: list[int], k: int) -> None:
        m = len(lits)
        if k >= m:
            return
        if k == 0:
            for lit in lits:
                self.clauses.append([-lit])
            return
        if k == 1:
            self.amo(lits)
            return
        if m == k + 1:
            cl: list[int] = []
            seen: set[int] = set()
            for lit in lits:
                nl = -lit
                if -nl in seen:
                    return
                if nl not in seen:
                    seen.add(nl)
                    cl.append(nl)
            self.clauses.append(cl)
            return
        prev = [self.new_var()]
        self.clauses.append([-lits[0], prev[0]])
        for i in range(1, m - 1):
            hi = min(i + 1, k)
            curr = [self.new_var() for _ in range(hi)]
            xi = -lits[i]
            self.clauses.append([xi, curr[0]])
            self.clauses.append([-prev[0], curr[0]])
            for j in range(1, hi):
                if j < len(prev):
                    self.clauses.append([-prev[j], curr[j]])
                self.clauses.append([xi, -prev[j - 1], curr[j]])
            if i >= k:
                self.clauses.append([xi, -prev[k - 1]])
            prev = curr
        self.clauses.append([-lits[m - 1], -prev[k - 1]])


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = int(instance["n"])
    if n == 0:
        return 1, [[1]], {"n": 0, "rep": [], "v_info": []}

    raw_lists = instance["lists"]
    lists = [sorted(set(raw_lists[v])) for v in range(n)]
    for lst in lists:
        if not lst:
            return 1, [[1], [-1]], {"n": n, "rep": [], "v_info": []}

    list_sets = [set(lst) for lst in lists]
    eff_adj_sets: list[set[int]] = [set() for _ in range(n)]
    for edge in instance["edges"]:
        u, v = int(edge[0]), int(edge[1])
        if u == v:
            return 1, [[1], [-1]], {"n": n, "rep": [], "v_info": []}
        if not list_sets[u].isdisjoint(list_sets[v]):
            eff_adj_sets[u].add(v)
            eff_adj_sets[v].add(u)

    # 1. Exact false-twin quotienting: identical effective neighborhood and list
    sig_to_qid: dict[tuple[tuple[int, ...], tuple[int, ...]], int] = {}
    rep = [0] * n
    active_verts: list[int] = []
    for v in range(n):
        sig = (tuple(sorted(eff_adj_sets[v])), tuple(lists[v]))
        qid = sig_to_qid.get(sig)
        if qid is None:
            qid = len(active_verts)
            sig_to_qid[sig] = qid
            active_verts.append(v)
        rep[v] = qid

    m = len(active_verts)
    q_lists = [lists[v] for v in active_verts]
    q_list_sets = [list_sets[v] for v in active_verts]
    q_edges_set: set[tuple[int, int]] = set()
    for i, u in enumerate(active_verts):
        for w in eff_adj_sets[u]:
            j = rep[w]
            if i < j:
                q_edges_set.add((i, j))
    q_edges = sorted(q_edges_set)

    # 2. Per-color edge index and conflict-free color detection
    edges_by_color: dict[int, list[tuple[int, int]]] = defaultdict(list)
    has_conflict: list[set[int]] = [set() for _ in range(m)]
    for u, v in q_edges:
        shared = q_list_sets[u] & q_list_sets[v]
        has_conflict[u] |= shared
        has_conflict[v] |= shared
        for c in shared:
            edges_by_color[c].append((u, v))

    fixed_color: dict[int, int] = {}
    for i in range(m):
        if len(has_conflict[i]) < len(q_lists[i]):
            for c in q_lists[i]:
                if c not in has_conflict[i]:
                    fixed_color[i] = c
                    break

    # 3. Primary variable allocation + ALO/AMO + conflict-free units
    cnf = _CNF()
    lits: list[dict[int, int]] = [{} for _ in range(m)]
    v_info: list[list] = []
    for i in range(m):
        lst = q_lists[i]
        k = len(lst)
        if k == 1:
            var = cnf.new_var()
            lits[i][lst[0]] = var
            cnf.clauses.append([var])
            v_info.append([1, lst[0]])
        elif k == 2:
            var = cnf.new_var()
            lits[i][lst[0]] = -var
            lits[i][lst[1]] = var
            v_info.append([2, lst[0], lst[1], var])
        else:
            vs = [cnf.new_var() for _ in range(k)]
            for c, var in zip(lst, vs):
                lits[i][c] = var
            cnf.clauses.append(vs)
            cnf.amo(vs)
            v_info.append([3, lst, vs])
        if i in fixed_color:
            cnf.clauses.append([lits[i][fixed_color[i]]])

    unfixed = [i for i in range(m) if i not in fixed_color]
    unfixed_set = set(unfixed)
    u_adj_sets: list[set[int]] = [set() for _ in range(m)]
    for u, v in q_edges:
        if u in unfixed_set and v in unfixed_set:
            u_adj_sets[u].add(v)
            u_adj_sets[v].add(u)

    # 4. Global color equivalence-class value symmetry breaking on unfixed vertices
    color_support: dict[int, list[int]] = defaultdict(list)
    for i in unfixed:
        for c in q_lists[i]:
            color_support[c].append(i)
    supp_classes: dict[tuple[int, ...], list[int]] = defaultdict(list)
    for c in sorted(color_support):
        supp_classes[tuple(color_support[c])].append(c)

    sym_classes = [(cols, verts) for verts, cols in supp_classes.items() if len(cols) >= 2]
    sym_classes.sort(key=lambda item: (-len(item[0]), -len(item[1]), item[0][0]))
    prec_budget = 2500

    for cols, verts in sym_classes:
        t = len(cols)
        vset = set(verts)
        deg_in = {v: len(u_adj_sets[v] & vset) for v in verts}
        starts = sorted(verts, key=lambda v: (len(q_lists[v]) != t, -deg_in[v], v))[:12]
        best_q: list[int] = []
        best_score = (-1, -1)
        for s in starts:
            cq = [s]
            cand = u_adj_sets[s] & vset
            while cand:
                if len(cand) <= 60:
                    w = min(cand, key=lambda x: (len(q_lists[x]) != t, -len(u_adj_sets[x] & cand), -deg_in[x], x))
                else:
                    w = min(cand, key=lambda x: (len(q_lists[x]) != t, -deg_in[x], x))
                cq.append(w)
                cand &= u_adj_sets[w]
            exact_cnt = sum(1 for x in cq if len(q_lists[x]) == t)
            sc = (min(exact_cnt, t), len(cq))
            if sc > best_score:
                best_score = sc
                best_q = cq

        best_q.sort(key=lambda x: (len(q_lists[x]) != t, len(q_lists[x]), -deg_in[x], x))
        k_fix = 0
        while k_fix < len(best_q) and k_fix < t and len(q_lists[best_q[k_fix]]) == t:
            k_fix += 1

        w_order = list(best_q)
        w_target = min(len(verts), max(len(w_order), min(t + 16, 48), 2 * t if t <= 24 else t))
        if len(w_order) < w_target:
            in_w = set(w_order)
            rem = vset - in_w
            nbr_cnt = {v: len(u_adj_sets[v] & in_w) for v in rem}
            while len(w_order) < w_target and rem:
                nxt = min(rem, key=lambda x: (-nbr_cnt[x], len(q_lists[x]), -deg_in[x], x))
                w_order.append(nxt)
                rem.remove(nxt)
                for nb in u_adj_sets[nxt]:
                    if nb in rem:
                        nbr_cnt[nb] += 1

        w_len = len(w_order)
        for r in range(k_fix):
            cnf.clauses.append([lits[w_order[r]][cols[r]]])
        for r in range(k_fix, min(t - 1, w_len)):
            wr = w_order[r]
            for j in range(r + 1, t):
                cnf.clauses.append([-lits[wr][cols[j]]])

        t_eff = min(t, w_len)
        if prec_budget > 0 and t_eff > k_fix + 1 and w_len > k_fix + 1:
            max_r = min(w_len, k_fix + 2 + prec_budget // max(1, t_eff - k_fix - 1))
            t_prec = min(t, max_r)
            if t_prec > k_fix + 1:
                p_vars: dict[tuple[int, int], int] = {}
                for j in range(k_fix, t_prec - 1):
                    p_vars[(j, j)] = lits[w_order[j]][cols[j]]
                    for r in range(j + 1, max_r - 1):
                        pv = cnf.new_var()
                        prec_budget -= 1
                        p_vars[(r, j)] = pv
                        cnf.clauses.append([-pv, p_vars[(r - 1, j)], lits[w_order[r]][cols[j]]])
                        if j > k_fix:
                            cnf.clauses.append([-pv, p_vars[(r - 1, j - 1)]])
                for j in range(k_fix + 1, t_prec):
                    for r in range(j, max_r):
                        cnf.clauses.append([-lits[w_order[r]][cols[j]], p_vars[(r - 1, j - 1)]])

    # 5. Tight clique extraction & Hall/pigeonhole clique-cover constraints (slack 0, 1, 2)
    def grow_clique(seed: list[int]) -> tuple[list[int], list[list[int]]]:
        cq = list(seed)
        cset: set[int] = set()
        for v in cq:
            cset |= q_list_sets[v]
        cand = set(u_adj_sets[cq[0]])
        for v in cq[1:]:
            cand &= u_adj_sets[v]
        s0_hits: list[list[int]] = []
        if len(cq) >= 3 and len(cset) == len(cq):
            s0_hits.append(list(cq))
        while cand:
            if len(cand) <= 40:
                w = min(cand, key=lambda x: (len(q_list_sets[x] - cset), -len(u_adj_sets[x] & cand), len(q_lists[x]), x))
            else:
                w = min(cand, key=lambda x: (len(q_list_sets[x] - cset), -len(u_adj_sets[x]), len(q_lists[x]), x))
            if len(cset) + len(q_list_sets[w] - cset) < len(cq) + 1:
                break
            cq.append(w)
            cset |= q_list_sets[w]
            cand &= u_adj_sets[w]
            if len(cq) >= 3 and len(cset) == len(cq):
                s0_hits.append(list(cq))
        return cq, s0_hits

    seen_cliques: set[tuple[int, ...]] = set()
    slack_cliques: dict[int, list[tuple[int, ...]]] = {0: [], 1: [], 2: []}
    large_cliques: list[tuple[int, ...]] = []
    clique_covered_edges: set[tuple[int, int]] = set()

    def record_clique(cq: list[int]) -> None:
        if len(cq) < 3:
            return
        key = tuple(sorted(cq))
        if key in seen_cliques:
            return
        seen_cliques.add(key)
        cset: set[int] = set()
        for v in key:
            cset |= q_list_sets[v]
        sl = len(cset) - len(key)
        if sl in slack_cliques:
            slack_cliques[sl].append(key)
        if len(key) >= 12:
            large_cliques.append(key)
        if len(key) <= 48:
            for a_i in range(len(key)):
                va = key[a_i]
                for b_i in range(a_i + 1, len(key)):
                    clique_covered_edges.add((va, key[b_i]))

    v_seeds = sorted(
        (v for v in unfixed if len(u_adj_sets[v]) >= 2),
        key=lambda v: (len(q_lists[v]) / len(u_adj_sets[v]), len(q_lists[v]), -len(u_adj_sets[v]), v),
    )[:300]
    for v in v_seeds:
        cq, s0s = grow_clique([v])
        for h in s0s:
            record_clique(h)
        record_clique(cq)

    u_edges = [(u, v) for u, v in q_edges if u in unfixed_set and v in unfixed_set and (u, v) not in clique_covered_edges]
    u_edges.sort(key=lambda e: (len(q_list_sets[e[0]] | q_list_sets[e[1]]), -(len(u_adj_sets[e[0]]) + len(u_adj_sets[e[1]])), e[0], e[1]))
    e_tries = 0
    for u, v in u_edges:
        if e_tries >= 300:
            break
        if (u, v) in clique_covered_edges or u_adj_sets[u].isdisjoint(u_adj_sets[v]):
            continue
        e_tries += 1
        cq, s0s = grow_clique([u, v])
        for h in s0s:
            record_clique(h)
        record_clique(cq)

    s0_sets: list[set[int]] = []
    for cq in sorted(slack_cliques[0], key=lambda x: (len(x), x))[:500]:
        s0_sets.append(set(cq))
        cset = sorted(set().union(*(q_list_sets[v] for v in cq)))
        for c in cset:
            cnf.clauses.append([lits[v][c] for v in cq if c in lits[v]])

    s1_sets: list[set[int]] = []
    for cq in sorted(slack_cliques[1], key=lambda x: (len(x), x)):
        if len(s1_sets) >= 120:
            break
        qset = set(cq)
        if any(s0.issubset(qset) for s0 in s0_sets):
            continue
        s1_sets.append(qset)
        cset = sorted(set().union(*(q_list_sets[v] for v in cq)))
        u_lits: list[int] = []
        for c in cset:
            qc = [v for v in cq if c in lits[v]]
            if len(qc) == 1:
                u_lits.append(lits[qc[0]][c])
            else:
                uv = cnf.new_var()
                cnf.clauses.append([-uv] + [lits[v][c] for v in qc])
                u_lits.append(uv)
        cnf.amo([-u for u in u_lits])

    s2_emitted = 0
    for cq in sorted(slack_cliques[2], key=lambda x: (len(x), x)):
        if s2_emitted >= 40:
            break
        if len(cq) < 4:
            continue
        qset = set(cq)
        if any(s0.issubset(qset) for s0 in s0_sets) or any(s1.issubset(qset) for s1 in s1_sets):
            continue
        cset = sorted(set().union(*(q_list_sets[v] for v in cq)))
        if len(cset) > 14:
            continue
        s2_emitted += 1
        u_lits = []
        for c in cset:
            qc = [v for v in cq if c in lits[v]]
            if len(qc) == 1:
                u_lits.append(lits[qc[0]][c])
            else:
                uv = cnf.new_var()
                cnf.clauses.append([-uv] + [lits[v][c] for v in qc])
                u_lits.append(uv)
        cnf.amk([-u for u in u_lits], 2)

    # 6. Edge conflict clauses (large-clique Product AMO + exact biclique factorization + pairwise)
    large_cliques.sort(key=lambda x: (-len(x), x))
    for c in sorted(edges_by_color):
        edges_c = edges_by_color[c]
        covered: set[tuple[int, int]] = set()

        for cq in large_cliques:
            qc = [v for v in cq if c in lits[v]]
            if len(qc) < 12:
                continue
            uncov = 0
            for a_i in range(len(qc)):
                va = qc[a_i]
                for b_i in range(a_i + 1, len(qc)):
                    if (va, qc[b_i]) not in covered:
                        uncov += 1
            if uncov > 3 * len(qc):
                cnf.amo([lits[v][c] for v in qc])
                for a_i in range(len(qc)):
                    va = qc[a_i]
                    for b_i in range(a_i + 1, len(qc)):
                        covered.add((va, qc[b_i]))

        rem_edges = [e for e in edges_c if e not in covered]
        if len(rem_edges) >= 9:
            adj_c: dict[int, list[int]] = defaultdict(list)
            for u, v in rem_edges:
                adj_c[u].append(v)
                adj_c[v].append(u)
            by_sig: dict[tuple[int, ...], list[int]] = defaultdict(list)
            for v in sorted(adj_c):
                if len(adj_c[v]) >= 3:
                    by_sig[tuple(sorted(adj_c[v]))].append(v)
            bicliques = [(sig, grp) for sig, grp in by_sig.items() if len(grp) >= 3]
            bicliques.sort(key=lambda item: (-(len(item[1]) * len(item[0])), item[1][0], item[0]))
            for sig, grp in bicliques:
                uncov = 0
                for a in grp:
                    for b in sig:
                        if ((a, b) if a < b else (b, a)) not in covered:
                            uncov += 1
                if uncov > len(grp) + len(sig) + 2:
                    z = cnf.new_var()
                    for a in grp:
                        cnf.clauses.append([-lits[a][c], z])
                    for b in sig:
                        cnf.clauses.append([-lits[b][c], -z])
                    for a in grp:
                        for b in sig:
                            covered.add((a, b) if a < b else (b, a))

        for u, v in edges_c:
            if (u, v) not in covered:
                cnf.clauses.append([-lits[u][c], -lits[v][c]])

    if not cnf.clauses:
        if cnf.nvars == 0:
            cnf.new_var()
        cnf.clauses.append([1])

    return cnf.nvars, cnf.clauses, {"n": n, "rep": rep, "v_info": v_info}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    n = meta["n"]
    if n == 0:
        return {"coloring": []}
    pos = {lit for lit in model_lits if lit > 0}
    rep = meta["rep"]
    v_info = meta["v_info"]
    q_color = [0] * len(v_info)
    for i, info in enumerate(v_info):
        kind = info[0]
        if kind == 1:
            q_color[i] = info[1]
        elif kind == 2:
            q_color[i] = info[2] if info[3] in pos else info[1]
        else:
            colors, vs = info[1], info[2]
            chosen = colors[0]
            for c, var in zip(colors, vs):
                if var in pos:
                    chosen = c
                    break
            q_color[i] = chosen
    return {"coloring": [q_color[rep[v]] for v in range(n)]}
