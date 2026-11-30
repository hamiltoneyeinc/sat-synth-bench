import math


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = int(instance["n"])
    span = int(instance["span"])
    if n == 0:
        return 1, [[1]], {"n": 0, "L": 0}
    if span < 0:
        return 1, [[1], [-1]], {"n": n, "L": 0}

    L = span + 1
    adj = [0] * n
    for e in instance.get("edges", []):
        u, v = int(e[0]), int(e[1])
        if u != v:
            adj[u] |= 1 << v
            adj[v] |= 1 << u

    def mask_to_verts(m: int) -> list[int]:
        res: list[int] = []
        while m:
            lsb = m & -m
            res.append(lsb.bit_length() - 1)
            m ^= lsb
        return res

    nbrs = [mask_to_verts(m) for m in adj]
    deg = [len(a) for a in nbrs]
    closed_adj = [adj[v] | (1 << v) for v in range(n)]
    adj2 = [0] * n
    for v in range(n):
        m2 = adj[v]
        for u in nbrs[v]:
            m2 |= adj[u]
        adj2[v] = m2 & ~(1 << v)
    deg2 = [m.bit_count() for m in adj2]

    x = [[v * L + c + 1 for c in range(L)] for v in range(n)]
    nvars = n * L
    clauses: list[list[int]] = []
    covered = [0] * n

    def new_var() -> int:
        nonlocal nvars
        nvars += 1
        return nvars

    def count_uncov(cm: int, verts: list[int]) -> int:
        total = 0
        for u in verts:
            total += (cm & ~covered[u] & ~((1 << (u + 1)) - 1)).bit_count()
        return total

    def emit_d1(a: list[int], b: list[int], skip_eq: bool = False) -> None:
        for c in range(L):
            ac = -a[c]
            if not skip_eq:
                clauses.append([ac, -b[c]])
            if c + 1 < L:
                clauses.append([ac, -b[c + 1]])
                clauses.append([-a[c + 1], -b[c]])

    def encode_amo(lits: list[int]) -> None:
        m = len(lits)
        if m <= 1:
            return
        if m <= 6:
            for i in range(m):
                li = -lits[i]
                for j in range(i + 1, m):
                    clauses.append([li, -lits[j]])
            return
        if m <= 11:
            prev = lits[0]
            for i in range(1, m - 1):
                r = new_var()
                li = lits[i]
                clauses.append([-li, r])
                clauses.append([-prev, r])
                clauses.append([-prev, -li])
                prev = r
            clauses.append([-prev, -lits[-1]])
            return
        p = math.isqrt(m)
        if p * p < m:
            p += 1
        q = (m + p - 1) // p
        rows = [new_var() for _ in range(p)]
        cols = [new_var() for _ in range(q)]
        for idx, lit in enumerate(lits):
            r, c_idx = divmod(idx, q)
            clauses.append([-lit, rows[r]])
            clauses.append([-lit, cols[c_idx]])
        encode_amo(rows)
        encode_amo(cols)

    def encode_amo_with_or(lits: list[int]) -> int:
        prev = lits[0]
        for i in range(1, len(lits) - 1):
            r = new_var()
            li = lits[i]
            clauses.append([-li, r])
            clauses.append([-prev, r])
            clauses.append([-prev, -li])
            prev = r
        s = new_var()
        last = lits[-1]
        clauses.append([-last, s])
        clauses.append([-prev, s])
        clauses.append([-prev, -last])
        return s

    def encode_occ(verts: list[int], cm: int, need_rev: bool) -> list[int]:
        d = len(verts)
        use_amo = d >= 6 and count_uncov(cm, verts) > 2 * d
        occ: list[int] = []
        for c in range(L):
            lits = [x[u][c] for u in verts]
            if use_amo:
                sv = encode_amo_with_or(lits)
            else:
                sv = new_var()
                for lit in lits:
                    clauses.append([-lit, sv])
            if need_rev:
                clauses.append([-sv] + lits)
            occ.append(sv)
        if use_amo:
            for u in verts:
                covered[u] |= cm & ~(1 << u)
        return occ

    def est_amk_vars(m: int, k: int) -> int:
        if k <= 0 or k >= m:
            return 0
        if k == 1:
            return 0 if m <= 6 else (m - 2 if m <= 11 else 2 * math.isqrt(m) + 2)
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
        prev_row: dict[int, int] = {1: lits[0]}
        for i in range(1, m):
            li = lits[i]
            if k in prev_row:
                clauses.append([-li, -prev_row[k]])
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
                        clauses.append([-li, t])
                    else:
                        clauses.append([-li, -prev_row[j - 1], t])
                prev_row = cur_row

    # Connected components (non-isolated) and disjoint twin classes
    seen = [False] * n
    comps: list[list[int]] = []
    for start in range(n):
        if deg[start] == 0 or seen[start]:
            continue
        comp = [start]
        seen[start] = True
        head = 0
        while head < len(comp):
            u = comp[head]
            head += 1
            for w in nbrs[u]:
                if not seen[w]:
                    seen[w] = True
                    comp.append(w)
        comp.sort()
        comps.append(comp)

    false_groups: dict[int, list[int]] = {}
    true_groups: dict[int, list[int]] = {}
    for v in range(n):
        if deg[v] > 0:
            false_groups.setdefault(adj[v], []).append(v)
            true_groups.setdefault(closed_adj[v], []).append(v)

    twin_classes: list[tuple[list[int], int]] = []
    twin_info: dict[int, tuple[list[int], int]] = {}
    for grp in false_groups.values():
        if len(grp) >= 2:
            twin_classes.append((grp, 1))
            for v in grp:
                twin_info[v] = (grp, 1)
    for grp in true_groups.values():
        if len(grp) >= 2:
            twin_classes.append((grp, 2))
            for v in grp:
                twin_info[v] = (grp, 2)

    # Vertex domain constraints (ALO + AMO / order channelling + degree pruning)
    ge: dict[int, list[int]] = {}
    for v in range(n):
        d = deg[v]
        if d == 0:
            clauses.append([x[v][0]])
            for c in range(1, L):
                clauses.append([-x[v][c]])
            continue
        if v in twin_info and span >= 2:
            gv = [0] * L
            gv[1] = -x[v][0]
            gv[span] = x[v][span]
            for c in range(2, span):
                gv[c] = new_var()
            for c in range(1, span):
                clauses.append([-gv[c + 1], gv[c]])
                clauses.append([-x[v][c], gv[c]])
                clauses.append([-x[v][c], -gv[c + 1]])
                clauses.append([-gv[c], gv[c + 1], x[v][c]])
            ge[v] = gv
            if span >= 3:
                clauses.append(x[v][:])
        else:
            clauses.append(x[v][:])
            encode_amo(x[v])
            if v in twin_info and span == 1:
                ge[v] = [0, x[v][1]]
        for c in range(L):
            forb = 1 + (1 if c > 0 else 0) + (1 if c < span else 0)
            if d > L - forb:
                clauses.append([-x[v][c]])

    # Sound symmetry breaking: ascending twin order + per-component label reversal
    for grp, gap in twin_classes:
        t = len(grp)
        for j, u in enumerate(grp):
            lo = gap * j
            hi = span - gap * (t - 1 - j)
            for c in range(min(lo, L)):
                clauses.append([-x[u][c]])
            for c in range(max(hi + 1, 0), L):
                clauses.append([-x[u][c]])
        if span >= 2:
            for j in range(t - 1):
                gu, gw = ge[grp[j]], ge[grp[j + 1]]
                for c in range(1, L - gap):
                    clauses.append([-gu[c], gw[c + gap]])

    for comp in comps:
        v0 = max(comp, key=lambda v: (deg[v], deg2[v], -v))
        grp0, gap0 = twin_info.get(v0, ([v0], 1))
        u0, t0 = grp0[0], len(grp0)
        max_v0 = (span - gap0 * (t0 - 1)) // 2
        for c in range(max(max_v0 + 1, 0), L):
            clauses.append([-x[u0][c]])
        if t0 >= 2 and span >= 2:
            gu0, gul = ge[u0], ge[grp0[-1]]
            for c in range(1, max_v0 + 1):
                clauses.append([-gu0[c], -gul[span + 1 - c]])
        elif t0 == 1 and span >= 2 and span % 2 == 0:
            mid = span // 2
            w = max(nbrs[v0], key=lambda u: (deg[u], deg2[u], -u))
            grp1, gap1 = twin_info.get(w, ([w], 1))
            u1 = grp1[0]
            ub1 = (span - gap1 * (len(grp1) - 1)) // 2
            xv0 = -x[v0][mid]
            for c in range(max(ub1 + 1, 0), L):
                clauses.append([xv0, -x[u1][c]])

    # Deduplicated star neighborhoods (AMO + dist-1 compression + AMK)
    AMK_VAR_BUDGET = 25000
    star_groups: dict[int, list[int]] = {}
    for v in range(n):
        if deg[v] >= 2:
            star_groups.setdefault(adj[v], []).append(v)

    high_keys = {m for m in star_groups if m.bit_count() >= 6}
    shared_keys = {
        m for m, owners in star_groups.items()
        if len(owners) >= 2 and (m.bit_count() >= 3 or len(owners) >= 3)
    }
    tight_keys: set[int] = set()
    amk_cands: list[tuple[int, int, int]] = []
    for m in star_groups:
        d = m.bit_count()
        slack = L - d
        if slack == 2:
            tight_keys.add(m)
        elif 3 <= slack <= 6:
            amk_cands.append((slack, -d, m))
    amk_cands.sort()
    amk_used = 0
    for slack, _, m in amk_cands:
        est = est_amk_vars(L, slack)
        if amk_used + est <= AMK_VAR_BUDGET:
            tight_keys.add(m)
            amk_used += est

    s_keys = high_keys | shared_keys | tight_keys
    s_vars: dict[int, list[int]] = {}
    s_verts: dict[int, list[int]] = {}
    for m in sorted(s_keys):
        verts = nbrs[star_groups[m][0]]
        s_verts[m] = verts
        s_vars[m] = encode_occ(verts, m, m in tight_keys)

    has_s = [False] * n
    conn_pairs: set[tuple[int, int]] = set()
    for m in sorted(s_keys):
        owners = star_groups[m]
        sv = s_vars[m]
        om = 0
        for w in owners:
            om |= 1 << w
            has_s[w] = True
            covered[w] |= m
        for u in s_verts[m]:
            covered[u] |= om
        if om in s_keys:
            pair = (m, om) if m < om else (om, m)
            if pair not in conn_pairs:
                conn_pairs.add(pair)
                emit_d1(s_vars[om], sv)
        elif len(owners) >= 3:
            ov = [new_var() for _ in range(L)]
            for c in range(L):
                oc = ov[c]
                for w in owners:
                    clauses.append([-x[w][c], oc])
            emit_d1(ov, sv)
        else:
            for w in owners:
                emit_d1(x[w], sv)
        if m in tight_keys:
            slack = L - len(s_verts[m])
            if slack == 2:
                for c in range(2, span - 1):
                    clauses.append([sv[c]])
                for w in owners:
                    clauses.append([-x[w][0], sv[span - 1]])
                    clauses.append([-x[w][0], sv[span]])
                    clauses.append([-x[w][span], sv[0]])
                    clauses.append([-x[w][span], sv[1]])
            elif slack >= 3:
                encode_amk([-v_lit for v_lit in sv], slack)

    # Polynomial-time G^2-cliques for non-star cardinality & compact AMO
    if L >= 3 and n >= 4:
        order_g2 = sorted(range(n), key=lambda v: (-deg2[v], -deg[v], v))

        def extend_clique(cm: int, cand: int) -> int:
            while cand:
                if cand.bit_count() <= 64:
                    best_u, best_key = -1, (-1, -1, 0)
                    tmp = cand
                    while tmp:
                        lsb = tmp & -tmp
                        u = lsb.bit_length() - 1
                        tmp ^= lsb
                        key = ((cand & adj2[u]).bit_count(), deg2[u], -u)
                        if key > best_key:
                            best_key, best_u = key, u
                else:
                    best_u = next(u for u in order_g2 if (cand >> u) & 1)
                cm |= 1 << best_u
                cand &= adj2[best_u]
            return cm

        raw_cliques: set[int] = set()
        for comp in comps:
            if len(comp) >= 4:
                cm = 0
                for v in comp:
                    cm |= 1 << v
                if all((adj2[v] | (1 << v)) == cm for v in comp):
                    raw_cliques.add(cm)
        for v in order_g2[:48]:
            if deg2[v] >= 3:
                raw_cliques.add(extend_clique(1 << v, adj2[v]))
        seen_closed: set[int] = set()
        for v in order_g2[:128]:
            if deg[v] >= 2 and closed_adj[v] not in seen_closed:
                seen_closed.add(closed_adj[v])
                common = adj2[v]
                for u in nbrs[v]:
                    common &= adj2[u]
                    if not common:
                        break
                if common:
                    raw_cliques.add(extend_clique(closed_adj[v], common))

        kept_masks: list[int] = []
        over_L_done = False
        q_amk_cnt = 0
        for cm in sorted(raw_cliques, key=lambda m: (-m.bit_count(), m)):
            if any((km & cm) == cm for km in kept_masks):
                continue
            kept_masks.append(cm)
            verts = mask_to_verts(cm)
            sz = len(verts)
            common_nbr = adj[verts[0]]
            for u in verts[1:]:
                common_nbr &= adj[u]
                if not common_nbr:
                    break
            in_star = (common_nbr != 0) or any((cm & closed_adj[u]) == cm for u in verts)
            did_occ = False
            if not in_star:
                if sz > L and not over_L_done:
                    over_L_done = True
                    did_occ = True
                    sub = verts[:L]
                    sm = 0
                    for u in sub:
                        sm |= 1 << u
                    occ_q = encode_occ(sub, sm, True)
                    extra = x[verts[L]]
                    for c in range(L):
                        clauses.append([occ_q[c]])
                        clauses.append([-occ_q[c], -extra[c]])
                elif 4 <= sz <= L and L - sz <= 5 and q_amk_cnt < 16:
                    slack = L - sz
                    est = est_amk_vars(L, slack)
                    if slack <= 1 or amk_used + est <= AMK_VAR_BUDGET:
                        amk_used += est
                        q_amk_cnt += 1
                        did_occ = True
                        occ_q = encode_occ(verts, cm, True)
                        encode_amk([-oc for oc in occ_q], slack)
            if not did_occ and sz >= 8 and count_uncov(cm, verts) > 3 * sz:
                for c in range(L):
                    encode_amo([x[u][c] for u in verts])
                for u in verts:
                    covered[u] |= cm & ~(1 << u)

    # Remaining distance-1 edges and uncovered distance-2 pairs
    for u in range(n):
        if not has_s[u]:
            for v in nbrs[u]:
                if v > u and not has_s[v]:
                    eq_done = bool((covered[u] >> v) & 1)
                    emit_d1(x[u], x[v], skip_eq=eq_done)
                    if not eq_done:
                        covered[u] |= 1 << v
                        covered[v] |= 1 << u

    for u in range(n):
        rem = adj2[u] & ~covered[u] & ~((1 << (u + 1)) - 1)
        xu = x[u]
        while rem:
            lsb = rem & -rem
            v = lsb.bit_length() - 1
            rem ^= lsb
            xv = x[v]
            for c in range(L):
                clauses.append([-xu[c], -xv[c]])

    return nvars, clauses, {"n": n, "L": L}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    n = int(meta["n"])
    L = int(meta["L"])
    if n == 0 or L == 0:
        return {"labeling": []}
    pos = {lit for lit in model_lits if lit > 0}
    labeling = [0] * n
    for v in range(n):
        base = v * L + 1
        for c in range(L):
            if (base + c) in pos:
                labeling[v] = c
                break
    return {"labeling": labeling}
