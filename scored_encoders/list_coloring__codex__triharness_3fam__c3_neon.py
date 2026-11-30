_HAS_BIT_COUNT = hasattr(int, "bit_count")


def _pc(x: int) -> int:
    return x.bit_count() if _HAS_BIT_COUNT else bin(x).count("1")


def _iter_bits(mask: int):
    while mask:
        lsb = mask & -mask
        yield lsb.bit_length() - 1
        mask ^= lsb


def _add_amo(lits: list[int], clauses: list[list[int]], next_var: int) -> int:
    k = len(lits)
    if k <= 1:
        return next_var
    if k <= 6:
        for i in range(k):
            li = -lits[i]
            for j in range(i + 1, k):
                clauses.append([li, -lits[j]])
        return next_var
    prev = lits[0]
    for i in range(1, k - 1):
        nv = next_var
        next_var += 1
        li = lits[i]
        clauses.append([-li, nv])
        clauses.append([-prev, nv])
        clauses.append([-prev, -li])
        prev = nv
    clauses.append([-prev, -lits[-1]])
    return next_var


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = int(instance["n"])
    if n == 0:
        return 0, [], {"n": 0, "unsat": False}

    raw_lists = instance["lists"]
    if len(raw_lists) != n:
        return 1, [[1], [-1]], {"n": n, "unsat": True}
    norm_lists = [sorted(set(lst)) for lst in raw_lists]
    for lst in norm_lists:
        if not lst:
            return 1, [[1], [-1]], {"n": n, "unsat": True}

    adj_mask = [0] * n
    for edge in instance["edges"]:
        u, v = int(edge[0]), int(edge[1])
        if u == v:
            return 1, [[1], [-1]], {"n": n, "unsat": True}
        adj_mask[u] |= 1 << v
        adj_mask[v] |= 1 << u

    adj = [list(_iter_bits(adj_mask[v])) for v in range(n)]
    used_colors = sorted({c for lst in norm_lists for c in lst})
    c2i = {c: i for i, c in enumerate(used_colors)}
    num_colors = len(used_colors)
    clists = [[c2i[c] for c in lst] for lst in norm_lists]
    list_mask = [0] * n
    for v in range(n):
        m = 0
        for c in clists[v]:
            m |= 1 << c
        list_mask[v] = m

    # 1. Provably sound iterative private-color dominance fixing (capped rounds)
    eff_mask = list(list_mask)
    fixed: dict[int, int] = {}
    dirty = list(range(n))
    for _ in range(8):
        if not dirty:
            break
        next_dirty = set()
        for v in dirty:
            if v in fixed:
                continue
            nb_u = 0
            for u in adj[v]:
                nb_u |= eff_mask[u]
            priv = list_mask[v] & ~nb_u
            if priv:
                c = (priv & -priv).bit_length() - 1
                fixed[v] = c
                eff_mask[v] = 1 << c
                for u in adj[v]:
                    if u not in fixed:
                        next_dirty.add(u)
        dirty = sorted(next_dirty)

    # 2. Exact false-twin quotient on active vertices (invariant under all color permutations)
    active = [v for v in range(n) if v not in fixed]
    active_mask = 0
    for v in active:
        active_mask |= 1 << v
    twin_groups: dict[tuple[int, int], int] = {}
    twin_of: dict[int, int] = {}
    reps: list[int] = []
    for v in active:
        key = (adj_mask[v] & active_mask, list_mask[v])
        rep = twin_groups.get(key)
        if rep is None:
            twin_groups[key] = v
            reps.append(v)
        else:
            twin_of[v] = rep

    rep_mask = 0
    for v in reps:
        rep_mask |= 1 << v
    adj_rep = [0] * n
    deg_rep = [0] * n
    for v in reps:
        ar = adj_mask[v] & rep_mask
        adj_rep[v] = ar
        deg_rep[v] = _pc(ar)

    # 3. Variable allocation: 1 var for |L|<=2 (exact 2-SAT for |L|=2), direct + binary AMO for |L|>=3
    next_var = 1
    clauses: list[list[int]] = []
    for _ in sorted(fixed):
        clauses.append([next_var])
        next_var += 1

    v_lits: dict[int, dict[int, int]] = {}
    var_meta: list[list] = []
    for v in reps:
        lst = clists[v]
        ln = len(lst)
        if ln == 1:
            var = next_var
            next_var += 1
            v_lits[v] = {lst[0]: var}
            var_meta.append([v, 1, var, lst[0]])
            clauses.append([var])
        elif ln == 2:
            var = next_var
            next_var += 1
            v_lits[v] = {lst[0]: -var, lst[1]: var}
            var_meta.append([v, 2, var, lst[0], lst[1]])
        else:
            d = {}
            pairs = []
            alo = []
            for c in lst:
                var = next_var
                next_var += 1
                d[c] = var
                pairs.append([c, var])
                alo.append(var)
            v_lits[v] = d
            var_meta.append([v, 3, pairs])
            clauses.append(alo)
            next_var = _add_amo(alo, clauses, next_var)

    # 4. Polynomial-time clique discovery (uncovered-edge greedy + directed tight triangles)
    uncov = [0] * n
    for v in reps:
        uncov[v] = adj_rep[v] & ~((1 << (v + 1)) - 1)
    rep_order = sorted(reps, key=lambda v: (len(clists[v]), -deg_rep[v], v))
    cliques: list[tuple[list[int], int]] = []
    tight_cliques: list[tuple[tuple[int, ...], int]] = []
    seen_tight: set[tuple[int, ...]] = set()
    work = 0
    for u in rep_order:
        while uncov[u] and len(cliques) < 4000 and work < 250000:
            v = (uncov[u] & -uncov[u]).bit_length() - 1
            k_list = [u, v]
            k_mask = (1 << u) | (1 << v)
            u_mask = list_mask[u] | list_mask[v]
            cand = adj_rep[u] & adj_rep[v]
            while cand and work < 250000:
                best_w = -1
                best_key = None
                use_cd = _pc(cand) <= 64
                cnt = 0
                for w in _iter_bits(cand):
                    work += 1
                    cd = _pc(cand & adj_rep[w]) if use_cd else deg_rep[w]
                    key = (_pc(u_mask | list_mask[w]), len(clists[w]), -cd, w)
                    if best_key is None or key < best_key:
                        best_key = key
                        best_w = w
                    cnt += 1
                    if cnt >= 64:
                        break
                k_list.append(best_w)
                k_mask |= 1 << best_w
                u_mask |= list_mask[best_w]
                cand &= adj_rep[best_w]
                if len(k_list) >= 3 and _pc(u_mask) == len(k_list):
                    kt = tuple(sorted(k_list))
                    if kt not in seen_tight:
                        seen_tight.add(kt)
                        tight_cliques.append((kt, u_mask))
            cliques.append((k_list, k_mask))
            inv_k = ~k_mask
            for a in k_list:
                uncov[a] &= inv_k

    rep_edges = sum(deg_rep[v] for v in reps) >> 1
    if len(reps) <= 4000 and rep_edges <= 30000 and len(tight_cliques) < 4000:
        out_mask = [0] * n
        for u in reps:
            ku = (deg_rep[u], u)
            for v in _iter_bits(adj_rep[u]):
                if ku < (deg_rep[v], v):
                    out_mask[u] |= 1 << v
        tri_checks = 0
        for u in reps:
            if tri_checks >= 100000 or len(tight_cliques) >= 4000:
                break
            om_u = out_mask[u]
            if not om_u:
                continue
            for v in _iter_bits(om_u):
                common = om_u & out_mask[v]
                if not common:
                    continue
                uv_mask = list_mask[u] | list_mask[v]
                if _pc(uv_mask) > 3:
                    continue
                for w in _iter_bits(common):
                    tri_checks += 1
                    tri_u = uv_mask | list_mask[w]
                    if _pc(tri_u) == 3:
                        kt = tuple(sorted((u, v, w)))
                        if kt not in seen_tight:
                            seen_tight.add(kt)
                            tight_cliques.append((kt, tri_u))
                            if len(tight_cliques) >= 4000:
                                break
                    if tri_checks >= 100000:
                        break

    # 5. Edge conflict clauses with Sinz AMO compression on large cliques (|K_c| >= 10)
    uncmp = [0] * n
    for v in reps:
        uncmp[v] = adj_rep[v] & ~((1 << (v + 1)) - 1)
    large_cliques = [ck for ck in cliques if len(ck[0]) >= 10]
    large_cliques.sort(key=lambda ck: -len(ck[0]))
    for k_list, k_mask in large_cliques:
        if sum(_pc(uncmp[a] & k_mask) for a in k_list) < 3 * len(k_list):
            continue
        by_c: dict[int, list[int]] = {}
        for a in k_list:
            for c in clists[a]:
                by_c.setdefault(c, []).append(a)
        for c, verts in sorted(by_c.items()):
            if len(verts) >= 10:
                next_var = _add_amo([v_lits[a][c] for a in verts], clauses, next_var)
            elif len(verts) >= 2:
                verts.sort()
                for i in range(len(verts)):
                    a = verts[i]
                    la = -v_lits[a][c]
                    ua = uncmp[a]
                    for j in range(i + 1, len(verts)):
                        b = verts[j]
                        if (ua >> b) & 1:
                            clauses.append([la, -v_lits[b][c]])
        inv_k = ~k_mask
        for a in k_list:
            uncmp[a] &= inv_k

    for u in reps:
        rem = uncmp[u]
        if not rem:
            continue
        lm_u = list_mask[u]
        vl_u = v_lits[u]
        for v in _iter_bits(rem):
            shared = lm_u & list_mask[v]
            if not shared:
                continue
            vl_v = v_lits[v]
            for c in _iter_bits(shared):
                clauses.append([-vl_u[c], -vl_v[c]])

    # 6. Logically entailed tight-clique color-coverage clauses C(K, c)
    seen_tc: set[tuple[int, ...]] = set()
    for kt, u_mask in tight_cliques:
        for c in _iter_bits(u_mask):
            cl = tuple(sorted(v_lits[v][c] for v in kt if (list_mask[v] >> c) & 1))
            if cl not in seen_tc:
                seen_tc.add(cl)
                clauses.append(list(cl))
        if len(seen_tc) >= 12000:
            break

    # 7. Exact color-equivalence-class symmetry breaking (clique pinning + value precedence)
    supp = [0] * num_colors
    for v in reps:
        bit = 1 << v
        for c in clists[v]:
            supp[c] |= bit
    eq_classes: dict[int, list[int]] = {}
    for c in range(num_colors):
        if supp[c]:
            eq_classes.setdefault(supp[c], []).append(c)

    for s_mask, cj in sorted(eq_classes.items(), key=lambda kv: kv[1][0]):
        r = len(cj)
        if r < 2:
            continue
        cj_mask = 0
        for c in cj:
            cj_mask |= 1 << c
        vj = list(_iter_bits(s_mask))
        v_pure_mask = 0
        for v in vj:
            if list_mask[v] == cj_mask:
                v_pure_mask |= 1 << v

        best_pure = 0
        best_pure_sz = 0
        if v_pure_mask:
            for _, km in cliques:
                sub = km & v_pure_mask
                sz = _pc(sub)
                if sz > best_pure_sz:
                    best_pure_sz = sz
                    best_pure = sub
            vp_list = list(_iter_bits(v_pure_mask))
            vp_deg = {v: _pc(adj_rep[v] & v_pure_mask) for v in vp_list}
            for s0 in sorted(vp_list, key=lambda v: (-vp_deg[v], v))[:4]:
                if vp_deg[s0] + 1 <= best_pure_sz:
                    break
                cur = 1 << s0
                cur_sz = 1
                cand = adj_rep[s0] & v_pure_mask
                while cand and cur_sz + _pc(cand) > best_pure_sz:
                    bw, bd, cnt = -1, -1, 0
                    for w in _iter_bits(cand):
                        d = _pc(cand & adj_rep[w])
                        if d > bd:
                            bd, bw = d, w
                        cnt += 1
                        if cnt >= 64:
                            break
                    cur |= 1 << bw
                    cur_sz += 1
                    cand &= adj_rep[bw]
                if cur_sz > best_pure_sz:
                    best_pure_sz = cur_sz
                    best_pure = cur

        k_pure = sorted(_iter_bits(best_pure), key=lambda v: (-deg_rep[v], v))
        p = min(len(k_pure), r)
        for i in range(p):
            clauses.append([v_lits[k_pure[i]][cj[i]]])

        if p < r - 1:
            kp_slice = k_pure[:p]
            kp_mask = 0
            for v in kp_slice:
                kp_mask |= 1 << v
            order = list(kp_slice)
            M = min(len(vj), max(p + 64, 8000 // r))
            rest_mask = s_mask & ~kp_mask
            if rest_mask and len(order) < M:
                rest_list = list(_iter_bits(rest_mask))
                conn = {v: _pc(adj_rep[v] & kp_mask) for v in rest_list}
                deg_vj = {v: _pc(adj_rep[v] & s_mask) for v in rest_list}
                rest_set = set(rest_list)
                greedy_lim = min(M, p + 64)
                while rest_set and len(order) < greedy_lim:
                    best = max(rest_set, key=lambda v: (conn[v], -len(clists[v]), deg_vj[v], -v))
                    rest_set.remove(best)
                    rest_mask ^= 1 << best
                    order.append(best)
                    for w in _iter_bits(adj_rep[best] & rest_mask):
                        conn[w] += 1
                if rest_set and len(order) < M:
                    tail = sorted(rest_set, key=lambda v: (-conn[v], len(clists[v]), -deg_vj[v], v))
                    order.extend(tail[: M - len(order)])

            for s in range(p, r - 1):
                t = s + 1
                c_prev, c_curr = cj[s], cj[t]
                for i in range(p, min(t, M)):
                    clauses.append([-v_lits[order[i]][c_curr]])
                if t >= M:
                    continue
                prev_seen = v_lits[order[s]][c_prev]
                clauses.append([-v_lits[order[t]][c_curr], prev_seen])
                for i in range(t + 1, M):
                    nv = next_var
                    next_var += 1
                    clauses.append([-nv, prev_seen, v_lits[order[i - 1]][c_prev]])
                    clauses.append([-v_lits[order[i]][c_curr], nv])
                    prev_seen = nv

    meta = {
        "n": n,
        "unsat": False,
        "used_colors": used_colors,
        "fixed": [[v, c] for v, c in sorted(fixed.items())],
        "twin_of": [[v, rep] for v, rep in sorted(twin_of.items())],
        "var_meta": var_meta,
    }
    return next_var - 1, clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    n = meta["n"]
    if n == 0:
        return {"coloring": []}
    val = {}
    for lit in model_lits:
        if lit > 0:
            val[lit] = True
        elif lit < 0:
            val[-lit] = False
    used_colors = meta["used_colors"]
    coloring = [0] * n
    for v, cidx in meta["fixed"]:
        coloring[v] = used_colors[cidx]
    for info in meta["var_meta"]:
        v, kind = info[0], info[1]
        if kind == 1:
            coloring[v] = used_colors[info[3]]
        elif kind == 2:
            coloring[v] = used_colors[info[4] if val.get(info[2], False) else info[3]]
        else:
            pairs = info[2]
            chosen = pairs[0][0]
            for cidx, var in pairs:
                if val.get(var, False):
                    chosen = cidx
                    break
            coloring[v] = used_colors[chosen]
    for v, rep in meta["twin_of"]:
        coloring[v] = coloring[rep]
    return {"coloring": coloring}
