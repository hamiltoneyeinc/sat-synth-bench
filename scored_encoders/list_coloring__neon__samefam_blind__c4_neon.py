import math
from collections import defaultdict
from itertools import islice

def _bits(m: int):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def _bfs(start: int, adj_m: list[int], allowed: int, vis: int):
    vs, cm, stk = [], 1 << start, [start]
    vis |= cm
    while stk:
        vs.append(u := stk.pop())
        for w in _bits(adj_m[u] & allowed & ~vis):
            vis |= (b := 1 << w)
            cm |= b
            stk.append(w)
    return sorted(vs), cm, vis

def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = int(instance["n"])
    if n <= 0:
        return 1, [[1]], {"n": 0, "rep_of": [], "rep_info": []}
    orig_lists = [sorted({int(c) for c in instance["lists"][v]}) for v in range(n)]
    if any(not lst for lst in orig_lists):
        return 1, [[1], [-1]], {"n": n, "rep_of": [], "rep_info": []}
    lsets = [set(lst) for lst in orig_lists]
    eff_adj: list[set[int]] = [set() for _ in range(n)]
    for u, v in ((int(e[0]), int(e[1])) for e in instance["edges"]):
        if u == v:
            return 1, [[1], [-1]], {"n": n, "rep_of": [], "rep_info": []}
        if not lsets[u].isdisjoint(lsets[v]):
            eff_adj[u].add(v)
            eff_adj[v].add(u)
    ft_map: dict[tuple[tuple[int, ...], tuple[int, ...]], list[int]] = defaultdict(list)
    for v in range(n):
        ft_map[(tuple(orig_lists[v]), tuple(sorted(eff_adj[v])))].append(v)
    grp_vs = sorted(ft_map.values(), key=lambda g: (len(orig_lists[g[0]]), -len(eff_adj[g[0]]), g[0]))
    m, rep_of = len(grp_vs), [0] * n
    for r, gv in enumerate(grp_vs):
        for v in gv:
            rep_of[v] = r
    rep_orig = [orig_lists[gv[0]] for gv in grp_vs]
    c_to_i = {c: i for i, c in enumerate(sorted({c for lst in rep_orig for c in lst}))}
    L = [[c_to_i[c] for c in lst] for lst in rep_orig]
    adj_mask, list_mask, color_mask, q_edges = [0] * m, [0] * m, [0] * len(c_to_i), []
    for r, gv in enumerate(grp_vs):
        am = 0
        for nb in eff_adj[gv[0]]:
            if (nr := rep_of[nb]) != r and not ((am >> nr) & 1):
                am |= 1 << nr
                if r < nr:
                    q_edges.append((r, nr))
        adj_mask[r], list_mask[r] = am, sum(1 << ci for ci in L[r])
        for ci in L[r]:
            color_mask[ci] |= 1 << r
    q_edges.sort()
    nvars, clauses, unit_seen, cover_seen = 0, [], set(), set()
    def new_var() -> int:
        nonlocal nvars
        nvars += 1
        return nvars
    def add_unit(lit: int) -> None:
        if lit not in unit_seen:
            unit_seen.add(lit)
            clauses.append([lit])
    def add_cover(lits: list[int]) -> None:
        if len(lits) == 1:
            add_unit(lits[0])
        elif (key := tuple(sorted(lits))) not in cover_seen:
            cover_seen.add(key)
            clauses.append(lits)
    def add_amo(lits: list[int]) -> None:
        if (k := len(lits)) <= 6:
            for i in range(k):
                for j in range(i + 1, k):
                    if lits[i] != -lits[j]:
                        clauses.append([-lits[i]] if lits[i] == lits[j] else [-lits[i], -lits[j]])
            return
        p, q = (p0 := math.isqrt(k)), (k + p0 - 1) // p0
        cvs = [new_var() for _ in range(q)]
        rvs = [new_var()] if p == 2 else [new_var() for _ in range(p)]
        for idx, lit in enumerate(lits):
            ri, ci = divmod(idx, q)
            clauses.extend(([-lit, (rvs[0] if ri == 0 else -rvs[0]) if p == 2 else rvs[ri]], [-lit, cvs[ci]]))
        if p > 2:
            add_amo(rvs)
        add_amo(cvs)
    lit_of, rep_info = [], []
    for cl, orig in zip(L, rep_orig):
        if len(cl) == 1:
            add_unit(v := new_var())
            lit_of.append({cl[0]: v})
            rep_info.append([1, orig[0]])
        elif len(cl) == 2:
            lit_of.append({cl[0]: (v := new_var()), cl[1]: -v})
            rep_info.append([2, orig[0], orig[1], v])
        else:
            vs = [new_var() for _ in cl]
            lit_of.append(dict(zip(cl, vs)))
            clauses.append(vs[:])
            add_amo(vs)
            rep_info.append([3, orig, vs])
    active_mask, peel_q = (1 << m) - 1, []
    def peel(r: int, ci: int) -> None:
        nonlocal active_mask
        add_unit(lit_of[r][ci])
        active_mask ^= (bit := 1 << r)
        for cj in L[r]:
            color_mask[cj] ^= bit
        peel_q.append(r)
    for r in range(m):
        for ci in L[r]:
            if (color_mask[ci] & adj_mask[r]) == 0:
                peel(r, ci)
                break
    for r in peel_q:
        for ci in L[r]:
            for w in _bits(adj_mask[r] & color_mask[ci]):
                if (color_mask[ci] & adj_mask[w]) == 0:
                    peel(w, ci)
    act_adj = [adj_mask[r] & active_mask if (active_mask >> r) & 1 else 0 for r in range(m)]
    deg_act = [a.bit_count() for a in act_adj]
    ord_key = [(deg_act[r], -len(L[r]), -r) for r in range(m)]
    vis_all, prec_budget = 0, 2500
    for start in _bits(active_mask):
        if not ((vis_all >> start) & 1):
            comp, comp_mask, vis_all = _bfs(start, act_adj, active_mask, vis_all)
            sup_groups: dict[int, list[int]] = defaultdict(list)
            for ci, cm in enumerate(color_mask):
                if (sm := cm & comp_mask):
                    sup_groups[sm].append(ci)
            sym_cmask = sum(1 << ci for cols in sup_groups.values() if len(cols) >= 2 for ci in cols)
            tt_groups: dict[tuple[int, int], list[int]] = defaultdict(list)
            for v in comp:
                if (list_mask[v] & sym_cmask) == 0:
                    tt_groups[(act_adj[v] | (1 << v), list_mask[v])].append(v)
            twin_verts: set[int] = set()
            for twins in tt_groups.values():
                q, c_idxs = len(twins), L[twins[0]]
                if 2 <= q <= (k := len(c_idxs)):
                    twin_verts.update(twins)
                    for i, v in enumerate(twins):
                        for r in (*range(i), *range(k - q + i + 1, k)):
                            add_unit(-lit_of[v][c_idxs[r]])
                    for i in range(q - 1 if k > q else 0):
                        lu, lv, hi = lit_of[twins[i]], lit_of[twins[i + 1]], k - q + i
                        pg = lu[c_idxs[i]]
                        for r in range(i + 1, hi + 1):
                            clauses.append([-lv[c_idxs[r]], pg])
                            if r < hi:
                                cg = new_var()
                                clauses.append([-cg, pg, lu[c_idxs[r]]])
                                pg = cg
            for v in comp:
                if v not in twin_verts and deg_act[bw := min(_bits(am_v := act_adj[v]), key=deg_act.__getitem__)] <= 256:
                    kv, lm_v = ord_key[v], list_mask[v]
                    for u in _bits(act_adj[bw] & ~(am_v | (1 << v))):
                        if ord_key[u] > kv and (am_v & ~act_adj[u]) == 0 and (list_mask[u] & ~lm_v) == 0:
                            lu, lv = lit_of[u], lit_of[v]
                            clauses.extend([-lu[ci], lv[ci]] for ci in L[u])
                            for ci in _bits(lm_v & ~list_mask[u]):
                                add_unit(-lv[ci])
                            break
            for cols, s_mask in sorted(((c, s) for s, c in sup_groups.items() if len(c) >= 2), key=lambda x: (-len(x[0]), -x[1].bit_count(), x[0][0])):
                t, vis_s = len(cols), 0
                for sv in _bits(s_mask):
                    if not ((vis_s >> sv) & 1):
                        k_verts, k_mask, vis_s = _bfs(sv, act_adj, s_mask, vis_s)
                        deg_k = {v: (act_adj[v] & k_mask).bit_count() for v in k_verts}
                        cq, cand = [s0 := min(k_verts, key=lambda v: (len(L[v]) != t, -deg_k[v], v))], act_adj[s0] & k_mask
                        while cand:
                            cq.append(bw := min(islice(_bits(cand), 64), key=lambda w: (len(L[w]) != t, -(cand & act_adj[w]).bit_count(), -deg_k[w], w)))
                            cand &= act_adj[bw]
                        cq.sort(key=lambda v: (len(L[v]) != t, len(L[v]), -deg_k[v], v))
                        k_fix = next((i for i, v in enumerate(cq[:t]) if len(L[v]) != t), min(len(cq), t))
                        w_target = min(len(k_verts), max(len(cq), min(max(t + 16, 2 * t), 64)))
                        w_order, chosen = list(cq), sum(1 << v for v in cq)
                        while len(w_order) < w_target and (rem := k_mask & ~chosen):
                            w_order.append(nxt := min(_bits(rem), key=lambda v: (-(act_adj[v] & chosen).bit_count(), len(L[v]), -deg_k[v], v)))
                            chosen |= 1 << nxt
                        for r in range(k_fix):
                            add_unit(lit_of[w_order[r]][cols[r]])
                        for r in range(k_fix, min(t - 1, len(w_order))):
                            for j in range(r + 1, t):
                                add_unit(-lit_of[w_order[r]][cols[j]])
                        if prec_budget > 0 and (t_eff := min(t, len(w_order))) > k_fix + 1:
                            max_r = min(len(w_order), k_fix + 2 + prec_budget // (t_eff - k_fix - 1))
                            pv_m: dict[tuple[int, int], int] = {}
                            for j in range(k_fix, min(t, max_r) - 1):
                                pv_m[(j, j)] = lit_of[w_order[j]][cols[j]]
                                for r in range(j + 1, max_r):
                                    clauses.append([-lit_of[w_order[r]][cols[j + 1]], pv_m[(r - 1, j)]])
                                    if r + 1 < max_r:
                                        pv_m[(r, j)] = (pv := new_var())
                                        prec_budget -= 1
                                        clauses.append([-pv, pv_m[(r - 1, j)], lit_of[w_order[r]][cols[j]]])
                                        if j > k_fix:
                                            clauses.append([-pv, pv_m[(r - 1, j - 1)]])
    tight_seen, tight_masks, slack1, large_cliques = set(), [], {}, {}
    def emit_tight(clq: list[int], um: int) -> None:
        if (cm := sum(1 << v for v in clq)) in tight_seen:
            return
        tight_seen.add(cm)
        if um.bit_count() < len(clq):
            once = twice = 0
            for v in clq:
                twice, once = twice | (once & list_mask[v]), once | list_mask[v]
            vd = next(v for v in clq if (list_mask[v] & ~twice) == 0)
            clq, cm = [x for x in clq if x != vd], cm ^ (1 << vd)
        tight_masks.append(cm)
        for ci in _bits(um):
            if (cc := [v for v in clq if (list_mask[v] >> ci) & 1]):
                add_cover([lit_of[v][ci] for v in cc])
                common = color_mask[ci] & ~cm
                for v in cc:
                    common &= act_adj[v]
                for w in _bits(common):
                    add_unit(-lit_of[w][ci])
    act_edges = [(u, v) for u, v in q_edges if (active_mask >> u) & 1 and (active_mask >> v) & 1]
    for u, v in act_edges:
        if (um := list_mask[u] | list_mask[v]).bit_count() <= 2:
            emit_tight([u, v], um)
    covered_adj, ops = [0] * m, 0
    def grow(seed: list[int]) -> None:
        nonlocal ops
        clq, um, cand = list(seed), 0, act_adj[seed[0]]
        for v in clq:
            um, cand = um | list_mask[v], cand & act_adj[v]
        while cand and ops < 150_000:
            cs = list(islice(_bits(cand), 48))
            ops += len(cs)
            clq.append(bw := min(cs, key=lambda w: ((um | list_mask[w]).bit_count(), -(cand & act_adj[w]).bit_count(), len(L[w]), w)))
            um, cand = um | list_mask[bw], cand & act_adj[bw]
            if um.bit_count() <= len(clq):
                emit_tight(list(clq), um)
                if um.bit_count() < len(clq):
                    break
        cm = sum(1 << v for v in clq)
        for v in clq:
            covered_adj[v] |= cm
        if len(clq) >= 14 and cm not in large_cliques:
            large_cliques[cm] = sorted(clq)
        if len(clq) >= 3:
            if (sl := um.bit_count() - len(clq)) == 1:
                slack1[cm] = (clq, um)
            elif sl > 0:
                sub, su = [v0 := min(clq, key=lambda x: (len(L[x]), x))], list_mask[v0]
                rem = [x for x in clq if x != v0]
                while rem:
                    sub.append(nxt := min(rem, key=lambda x: ((su | list_mask[x]).bit_count(), len(L[x]), x)))
                    su |= list_mask[nxt]
                    rem.remove(nxt)
                    if su.bit_count() <= len(sub):
                        emit_tight(list(sub), su)
    for v in sorted((v for v in _bits(active_mask) if deg_act[v] >= 2), key=lambda v: (len(L[v]) / deg_act[v], len(L[v]), -deg_act[v], v))[:250]:
        if ops < 150_000:
            grow([v])
    for u, v in islice((e for e in sorted(act_edges, key=lambda e: ((list_mask[e[0]] | list_mask[e[1]]).bit_count(), -(act_adj[e[0]] & act_adj[e[1]]).bit_count(), e[0], e[1])) if not ((covered_adj[e[0]] >> e[1]) & 1) and (act_adj[e[0]] & act_adj[e[1]])), 300):
        if ops < 150_000:
            grow([u, v])
    for cm, (clq, um) in islice(((cm, val) for cm, val in sorted(slack1.items(), key=lambda it: (len(it[1][0]), sorted(it[1][0]))) if not any((tm & ~cm) == 0 for tm in tight_masks)), 80):
        ys = []
        for ci in _bits(um):
            cc = [lit_of[v][ci] for v in clq if (list_mask[v] >> ci) & 1]
            if len(cc) > 1:
                clauses.append([-(y := new_var())] + cc)
                cc = [y]
            ys.append(-cc[0])
        add_amo(ys)
    edges_by_c: dict[int, list[tuple[int, int]]] = defaultdict(list)
    for u, v in q_edges:
        for ci in _bits(list_mask[u] & list_mask[v]):
            edges_by_c[ci].append((u, v))
    top_large = sorted(large_cliques.values(), key=len, reverse=True)[:60]
    for ci in sorted(edges_by_c):
        covered: set[tuple[int, int]] = set()
        for q in top_large:
            qc = [v for v in q if (list_mask[v] >> ci) & 1]
            if (k := len(qc)) >= 14 and sum(1 for i in range(k) for j in range(i + 1, k) if (qc[i], qc[j]) not in covered) > 3 * k:
                add_amo([lit_of[v][ci] for v in qc])
                covered.update((qc[i], qc[j]) for i in range(k) for j in range(i + 1, k))
        clauses.extend([-lit_of[u][ci], -lit_of[v][ci]] for u, v in edges_by_c[ci] if (u, v) not in covered)
    if not clauses:
        clauses.append([new_var()])
    return nvars, clauses, {"n": n, "rep_of": rep_of, "rep_info": rep_info}

def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    if meta["n"] == 0:
        return {"coloring": []}
    pos = {lit for lit in model_lits if lit > 0}
    rc = [info[1] if info[0] == 1 else ((info[1] if info[3] in pos else info[2]) if info[0] == 2 else next((c for c, v in zip(info[1], info[2]) if v in pos), info[1][0])) for info in meta["rep_info"]]
    return {"coloring": [rc[r] for r in meta["rep_of"]]}
