import itertools
import math

_popcount = int.bit_count if hasattr(int, "bit_count") else lambda x: bin(x).count("1")


def _johnson(n: int, w: int, t: int) -> int:
    if w == 0:
        return 1
    if n < w:
        return 0
    if t >= w:
        return math.comb(n, w)
    if t == 0:
        return n // w
    cur_n = n - t
    cur_w = w - t
    if cur_n < cur_w:
        return 0
    val = cur_n // cur_w
    for _ in range(t):
        cur_n += 1
        cur_w += 1
        val = (cur_n * val) // cur_w
    return val


def _canonical_comp(nodes: list[int], adj: dict[int, set[int]]) -> tuple[object, list[int]]:
    s = len(nodes)
    snodes = sorted(nodes)
    if all(len(adj[u]) == s - 1 for u in snodes):
        return (("K", s), snodes)
    if 3 <= s <= 5:
        best_sig = None
        best_perm = None
        for perm in itertools.permutations(snodes):
            sig = tuple(1 if perm[j] in adj[perm[i]] else 0 for i in range(s) for j in range(i + 1, s))
            if best_sig is None or sig < best_sig:
                best_sig = sig
                best_perm = list(perm)
        return (("G", s, best_sig), best_perm)
    return (None, sorted(snodes, key=lambda v: (-len(adj[v]), v)))


def _greedy_clique_partition(active: list[int], adj: dict[int, set[int]]) -> list[list[int]]:
    unassigned = set(active)
    cliques: list[list[int]] = []
    while unassigned:
        v = min(unassigned, key=lambda u: (-len(adj[u] & unassigned), u))
        clique = [v]
        cand = adj[v] & unassigned
        while cand:
            u = min(cand, key=lambda z: (-len(adj[z] & cand), z))
            clique.append(u)
            cand = cand & adj[u]
        clique.sort()
        cliques.append(clique)
        unassigned.difference_update(clique)
    return cliques


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    N = int(instance["N"])
    w = int(instance["w"])
    d_min = int(instance["d_min"])
    M = int(instance["M"])
    forbid_pairs = instance.get("forbid_pairs", [])
    meta = {"M": M, "N": N}

    if M < 0 or N < 0:
        return (1, [[1], [-1]], meta)
    if M == 0:
        return (1, [[1]], {"M": 0, "N": N, "empty_cw": True})
    if w < 0 or w > N or (M >= 2 and d_min > 2 * w):
        return (1, [[1], [-1]], meta)
    if N == 0:
        return (1, [[1]], {"M": M, "N": 0, "empty_cw": True})

    nvars = M * N
    clauses: list[list[int]] = []

    def x(k: int, i: int) -> int:
        return k * N + i + 1

    def new_var() -> int:
        nonlocal nvars
        nvars += 1
        return nvars

    def add_amo(lits: list[int]) -> None:
        n = len(lits)
        if n <= 1:
            return
        if n <= 7:
            for i in range(n):
                li = -lits[i]
                for j in range(i + 1, n):
                    clauses.append([li, -lits[j]])
            return
        r_cnt = math.isqrt(n)
        c_cnt = (n + r_cnt - 1) // r_cnt
        rows = [new_var() for _ in range(r_cnt)]
        cols = [new_var() for _ in range(c_cnt)]
        for idx, lit in enumerate(lits):
            r, c = divmod(idx, c_cnt)
            clauses.append([-lit, rows[r]])
            clauses.append([-lit, cols[c]])
        add_amo(rows)
        add_amo(cols)

    def add_at_most(lits: list[int], k: int) -> None:
        n = len(lits)
        if k < 0:
            clauses.append([1])
            clauses.append([-1])
            return
        if k >= n:
            return
        if k == 0:
            for lit in lits:
                clauses.append([-lit])
            return
        if k == 1:
            add_amo(lits)
            return
        if k == n - 1:
            clauses.append([-lit for lit in lits])
            return

        def build(sub: list[int], is_root: bool) -> list[int]:
            m = len(sub)
            if m == 1:
                return sub
            mid = m // 2
            left = build(sub[:mid], False)
            right = build(sub[mid:], False)
            la, lb = len(left), len(right)
            if is_root:
                for i in range(max(1, k + 1 - lb), min(la, k) + 1):
                    clauses.append([-left[i - 1], -right[k - i]])
                return []
            lc = min(la + lb, k)
            out = [new_var() for _ in range(lc)]
            for i in range(la + 1):
                for j in range(lb + 1):
                    s = i + j
                    if 1 <= s <= lc:
                        cl = []
                        if i > 0:
                            cl.append(-left[i - 1])
                        if j > 0:
                            cl.append(-right[j - 1])
                        cl.append(out[s - 1])
                        clauses.append(cl)
                    elif s == k + 1:
                        clauses.append([-left[i - 1], -right[j - 1]])
            return out

        build(lits, True)

    def add_exact(lits: list[int], k: int) -> None:
        n = len(lits)
        if k < 0 or k > n:
            clauses.append([1])
            clauses.append([-1])
            return
        if k == 0:
            for lit in lits:
                clauses.append([-lit])
            return
        if k == n:
            for lit in lits:
                clauses.append([lit])
            return
        if k > n - k:
            lits = [-lit for lit in lits]
            k = n - k
        if k == 1:
            clauses.append(list(lits))
            add_amo(lits)
            return

        def build(sub: list[int], is_root: bool) -> list[int]:
            m = len(sub)
            if m == 1:
                return sub
            mid = m // 2
            left = build(sub[:mid], False)
            right = build(sub[mid:], False)
            la, lb = len(left), len(right)
            if is_root:
                for i in range(max(1, k + 1 - lb), min(la, k) + 1):
                    clauses.append([-left[i - 1], -right[k - i]])
                for i in range(max(0, k - 1 - lb), min(la, k - 1) + 1):
                    j = k - 1 - i
                    cl = []
                    if i < la:
                        cl.append(left[i])
                    if j < lb:
                        cl.append(right[j])
                    if cl:
                        clauses.append(cl)
                return []
            lc = min(la + lb, k)
            out = [new_var() for _ in range(lc)]
            for i in range(la + 1):
                for j in range(lb + 1):
                    s = i + j
                    if 1 <= s <= lc:
                        cl = []
                        if i > 0:
                            cl.append(-left[i - 1])
                        if j > 0:
                            cl.append(-right[j - 1])
                        cl.append(out[s - 1])
                        clauses.append(cl)
                    elif s == k + 1:
                        clauses.append([-left[i - 1], -right[j - 1]])
                    if s < lc:
                        cl = []
                        if i < la:
                            cl.append(left[i])
                        if j < lb:
                            cl.append(right[j])
                        cl.append(-out[s])
                        clauses.append(cl)
            return out

        build(lits, True)

    def add_lex(vec_a: list[int], vec_b: list[int], strict: bool) -> None:
        pairs = [(a, b) for a, b in zip(vec_a, vec_b) if a != b]
        length = len(pairs)
        if length == 0:
            if strict:
                clauses.append([1])
                clauses.append([-1])
            return
        a0, b0 = pairs[0]
        if length == 1:
            if strict:
                clauses.append([a0])
                clauses.append([-b0])
            else:
                clauses.append([-b0, a0])
            return
        clauses.append([-b0, a0])
        eq = new_var()
        clauses.append([a0, eq])
        clauses.append([-b0, eq])
        for idx in range(1, length - 1):
            aj, bj = pairs[idx]
            clauses.append([-eq, -bj, aj])
            neq = new_var()
            clauses.append([-eq, aj, neq])
            clauses.append([-eq, -bj, neq])
            eq = neq
        al, bl = pairs[length - 1]
        if strict:
            clauses.append([-eq, al])
            clauses.append([-eq, -bl])
        else:
            clauses.append([-eq, -bl, al])

    if w == 0:
        for k in range(M):
            for i in range(N):
                clauses.append([-x(k, i)])
        return (nvars, clauses, meta)

    t = (2 * w - d_min) // 2 if M >= 2 else w
    self_forbid: set[int] = set()
    raw_adj: list[set[int]] = [set() for _ in range(N)]
    for pair in forbid_pairs:
        u, v = int(pair[0]), int(pair[1])
        if 0 <= u < N and 0 <= v < N:
            if u == v:
                self_forbid.add(u)
            else:
                raw_adj[u].add(v)
                raw_adj[v].add(u)

    active_set = {i for i in range(N) if i not in self_forbid}
    col_bound: dict[int, int] = {}
    while active_set and w >= 2:
        act_mask = 0
        for u in active_set:
            act_mask |= 1 << u
        non_nbr: dict[int, int] = {}
        for u in active_set:
            fmask = 1 << u
            for v in raw_adj[u]:
                fmask |= 1 << v
            non_nbr[u] = act_mask & ~fmask
        dead: list[int] = []
        col_bound.clear()
        for u in active_set:
            nu = non_nbr[u]
            cnt_u = _popcount(nu)
            if cnt_u < w - 1:
                dead.append(u)
                continue
            if M >= 2 and 1 <= t <= w - 1:
                if t == 1:
                    bu = cnt_u // (w - 1)
                else:
                    total = 0
                    tmp = nu
                    while tmp:
                        lsb = tmp & -tmp
                        v = lsb.bit_length() - 1
                        total += _johnson(_popcount(nu & non_nbr[v]), w - 2, t - 2)
                        tmp ^= lsb
                    bu = total // (w - 1)
                col_bound[u] = bu
                if bu == 0:
                    dead.append(u)
            elif w >= 3:
                good = 0
                tmp = nu
                while tmp:
                    lsb = tmp & -tmp
                    v = lsb.bit_length() - 1
                    if _popcount(nu & non_nbr[v]) >= w - 2:
                        good += 1
                    tmp ^= lsb
                if good < w - 1:
                    dead.append(u)
        if not dead:
            break
        active_set.difference_update(dead)

    for i in range(N):
        if i not in active_set:
            for k in range(M):
                clauses.append([-x(k, i)])

    active = sorted(active_set)
    if len(active) < w:
        clauses.append([1])
        clauses.append([-1])
        return (nvars, clauses, meta)

    act_adj = {u: (raw_adj[u] & active_set) for u in active}
    cliques = _greedy_clique_partition(active, act_adj)
    if len(cliques) < w:
        clauses.append([1])
        clauses.append([-1])
        return (nvars, clauses, meta)

    clique_of = {u: r for r, clq in enumerate(cliques) for u in clq}
    cross_edges = [(u, v) for u in active for v in sorted(act_adj[u]) if u < v and clique_of[u] != clique_of[v]]

    for k in range(M):
        y_vars: list[int] = []
        for clq in cliques:
            cs = len(clq)
            if cs == 1:
                y_vars.append(x(k, clq[0]))
            elif cs <= 10:
                for i in range(cs):
                    xi = -x(k, clq[i])
                    for j in range(i + 1, cs):
                        clauses.append([xi, -x(k, clq[j])])
                yv = new_var()
                for u in clq:
                    clauses.append([-x(k, u), yv])
                clauses.append([-yv] + [x(k, u) for u in clq])
                y_vars.append(yv)
            else:
                prev = x(k, clq[0])
                for u in clq[1:]:
                    xu = x(k, u)
                    cur = new_var()
                    clauses.append([-prev, -xu])
                    clauses.append([-prev, cur])
                    clauses.append([-xu, cur])
                    clauses.append([-cur, prev, xu])
                    prev = cur
                y_vars.append(prev)
        for u, v in cross_edges:
            clauses.append([-x(k, u), -x(k, v)])
        add_exact(y_vars, w)

    # Components & canonical column order pi
    visited: set[int] = set()
    iso_groups: dict[object, list[list[int]]] = {}
    other_comps: list[list[int]] = []
    isolated: list[int] = []
    for u in active:
        if u in visited:
            continue
        if not act_adj[u]:
            visited.add(u)
            isolated.append(u)
            continue
        comp = [u]
        visited.add(u)
        qi = 0
        while qi < len(comp):
            cur = comp[qi]
            qi += 1
            for nb in sorted(act_adj[cur]):
                if nb not in visited:
                    visited.add(nb)
                    comp.append(nb)
        sig, ordered = _canonical_comp(comp, act_adj)
        if sig is not None:
            iso_groups.setdefault(sig, []).append(ordered)
        else:
            other_comps.append(ordered)

    pi: list[int] = []
    iso_blocks: list[list[list[int]]] = []
    for sig in sorted(iso_groups, key=lambda s: (-len(iso_groups[s][0]), -len(iso_groups[s]), iso_groups[s][0][0])):
        grp = sorted(iso_groups[sig], key=lambda c: c[0])
        if len(grp) >= 2:
            iso_blocks.append(grp)
            for blk in grp:
                pi.extend(blk)
        else:
            other_comps.append(grp[0])
    for comp in sorted(other_comps, key=lambda c: (-len(c), c[0])):
        pi.extend(comp)
    pi.extend(isolated)
    pos_pi = {v: idx for idx, v in enumerate(pi)}
    all_false_twins = all(not act_adj[u] for u in active)

    # Pairwise distance / overlap constraints
    if M >= 2 and t < w - 1:
        if t == 0:
            for u in active:
                add_amo([x(k, u) for k in range(M)])
        elif len(cliques) > t:
            p = len(cliques)
            r_cnt = math.isqrt(p)
            c_cnt = (p + r_cnt - 1) // r_cnt
            for a in range(M):
                for b in range(a + 1, M):
                    if a == 0 and all_false_twins:
                        add_at_most([x(b, pi[j]) for j in range(w)], t)
                    elif t == 1 and p >= 8:
                        rows = [new_var() for _ in range(r_cnt)]
                        cols = [new_var() for _ in range(c_cnt)]
                        for r_idx, clq in enumerate(cliques):
                            rr, cc = divmod(r_idx, c_cnt)
                            if len(clq) <= 2:
                                for u in clq:
                                    xa, xb = -x(a, u), -x(b, u)
                                    clauses.append([xa, xb, rows[rr]])
                                    clauses.append([xa, xb, cols[cc]])
                            else:
                                ov = new_var()
                                for u in clq:
                                    clauses.append([-x(a, u), -x(b, u), ov])
                                clauses.append([-ov, rows[rr]])
                                clauses.append([-ov, cols[cc]])
                        add_amo(rows)
                        add_amo(cols)
                    else:
                        ov_vars = []
                        for clq in cliques:
                            ov = new_var()
                            for u in clq:
                                clauses.append([-x(a, u), -x(b, u), ov])
                            ov_vars.append(ov)
                        add_at_most(ov_vars, t)

    # Johnson column-sum bounds
    if M >= 2 and 1 <= t <= w - 1:
        for u in active:
            bu = col_bound.get(u, M)
            if 1 <= bu < M and (bu <= 12 or bu == M - 1):
                add_at_most([x(k, u) for k in range(M)], bu)

    # Symmetry breaking (all consequences of S_pi(A*)-maximality)
    if M >= 2:
        strict_row = d_min >= 1
        for k in range(M - 1):
            add_lex([x(k, v) for v in pi], [x(k + 1, v) for v in pi], strict_row)

    if all_false_twins:
        for j in range(w):
            clauses.append([x(0, pi[j])])
        for j in range(w, len(pi)):
            clauses.append([-x(0, pi[j])])

    false_twins: dict[tuple[int, ...], list[int]] = {}
    true_twins: dict[tuple[int, ...], list[int]] = {}
    for u in active:
        false_twins.setdefault(tuple(sorted(act_adj[u])), []).append(u)
        true_twins.setdefault(tuple(sorted(act_adj[u] | {u})), []).append(u)
    for twin_map in (false_twins, true_twins):
        for grp in sorted(twin_map.values(), key=lambda g: pos_pi[g[0]]):
            if len(grp) >= 2:
                ordered = sorted(grp, key=lambda v: pos_pi[v])
                for idx in range(len(ordered) - 1):
                    u, v = ordered[idx], ordered[idx + 1]
                    add_lex([x(k, u) for k in range(M)], [x(k, v) for k in range(M)], False)

    for grp in iso_blocks:
        for idx in range(len(grp) - 1):
            a_vec = [x(k, u) for k in range(M) for u in grp[idx]]
            b_vec = [x(k, v) for k in range(M) for v in grp[idx + 1]]
            add_lex(a_vec, b_vec, False)

    if not all_false_twins and 2 <= len(active) <= 64:
        L = len(active)

        def is_aut(perm: dict[int, int]) -> bool:
            for u in active:
                nbrs = act_adj[u]
                pnbrs = act_adj[perm[u]]
                if len(nbrs) != len(pnbrs):
                    return False
                for v in nbrs:
                    if perm[v] not in pnbrs:
                        return False
            return True

        row0 = [x(0, v) for v in pi]
        shifts = [{active[j]: active[(j + s) % L] for j in range(L)} for s in range(1, L)]
        if all(is_aut(p) for p in shifts):
            clauses.append([x(0, pi[0])])
            for perm in shifts[:32]:
                add_lex(row0, [x(0, perm[v]) for v in pi], False)
        seen: set[tuple[int, ...]] = set()
        for perm in (
            {active[j]: active[(-j) % L] for j in range(L)},
            {active[j]: active[L - 1 - j] for j in range(L)},
        ):
            key = tuple(perm[u] for u in active)
            if key not in seen and any(perm[u] != u for u in active) and is_aut(perm):
                seen.add(key)
                add_lex(row0, [x(0, perm[v]) for v in pi], False)

    if not clauses:
        clauses.append([new_var()])
    return (nvars, clauses, meta)


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    M = int(meta.get("M", instance["M"]))
    N = int(meta.get("N", instance["N"]))
    if meta.get("empty_cw") or M <= 0 or N <= 0:
        return {"codewords": [[] for _ in range(max(0, M))]}
    pos = {lit for lit in model_lits if lit > 0}
    return {"codewords": [[1 if (k * N + i + 1) in pos else 0 for i in range(N)] for k in range(M)]}
