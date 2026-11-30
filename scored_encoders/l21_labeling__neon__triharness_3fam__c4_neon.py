"""Sound SAT encoder and decoder for Graph L(2,1)-Labeling (`l21_labeling`)."""

from __future__ import annotations

from bisect import bisect_right

_popcount = (
    int.bit_count
    if hasattr(int, "bit_count")
    else (lambda m: bin(m).count("1"))
)
_T = 10**9
_F = -_T


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    """Encode L(2,1)-labeling as an equisatisfiable CNF."""
    n = int(instance.get("n", 0) or 0)
    span = int(instance.get("span", -1))
    if n <= 0:
        return 1, [[1]], {"n": 0, "rows": []}
    if span < 0:
        return 1, [[1], [-1]], {"n": n, "rows": []}

    adj_sets = [set() for _ in range(n)]
    for e in instance.get("edges") or ():
        u, v = int(e[0]), int(e[1])
        if u != v and 0 <= u < n and 0 <= v < n:
            adj_sets[u].add(v)
            adj_sets[v].add(u)
    adj = [sorted(s) for s in adj_sets]
    deg = [len(a) for a in adj]

    nvars = 0
    clauses: list[list[int]] = []

    def new_var() -> int:
        nonlocal nvars
        nvars += 1
        return nvars

    def emit(lits) -> None:
        out: list[int] = []
        seen: set[int] = set()
        for lit in lits:
            if lit == _T:
                return
            if lit == _F:
                continue
            if -lit in seen:
                return
            if lit not in seen:
                seen.add(lit)
                out.append(lit)
        if out:
            clauses.append(out)
        else:
            v = new_var()
            clauses.append([v])
            clauses.append([-v])

    def encode_amo(lits: list[int]) -> None:
        m = len(lits)
        if m <= 1:
            return
        if m <= 6:
            for i in range(m):
                li = lits[i]
                for j in range(i + 1, m):
                    emit([-li, -lits[j]])
            return
        prev = lits[0]
        for i in range(1, m - 1):
            cur = new_var()
            li = lits[i]
            emit([-li, -prev])
            emit([-li, cur])
            emit([-prev, cur])
            prev = cur
        emit([-lits[m - 1], -prev])

    def encode_amk(lits: list[int], bound: int) -> None:
        filt = []
        for lit in lits:
            if lit == _T:
                bound -= 1
            elif lit != _F:
                filt.append(lit)
        m = len(filt)
        if bound < 0:
            emit(())
            return
        if bound >= m:
            return
        if bound == 0:
            for lit in filt:
                emit([-lit])
            return
        if bound == 1:
            encode_amo(filt)
            return
        prev = [filt[0]]
        for i in range(1, m - 1):
            lim = i + 1 if i + 1 < bound else bound
            curr = [new_var() for _ in range(lim)]
            li = filt[i]
            emit([-li, curr[0]])
            emit([-prev[0], curr[0]])
            for j in range(1, lim):
                if j < len(prev):
                    emit([-prev[j], curr[j]])
                emit([-li, -prev[j - 1], curr[j]])
            if len(prev) == bound:
                emit([-li, -prev[bound - 1]])
            prev = curr
        emit([-filt[m - 1], -prev[bound - 1]])

    def encode_tree_amo_or(lits: list[int], root: int) -> None:
        cur = list(lits)
        while len(cur) > 2:
            nxt = []
            i = 0
            m = len(cur)
            while i + 1 < m:
                a, b = cur[i], cur[i + 1]
                p = new_var()
                emit([-a, p])
                emit([-b, p])
                emit([-a, -b])
                emit([-p, a, b])
                nxt.append(p)
                i += 2
            if i < m:
                nxt.append(cur[i])
            cur = nxt
        a, b = cur[0], cur[1]
        emit([-a, root])
        emit([-b, root])
        emit([-a, -b])
        emit([-root, a, b])

    rows: list[list] = [[0, [0]] for _ in range(n)]
    visited = bytearray(n)
    amk_budget = 12000

    for start in range(n):
        if visited[start]:
            continue
        comp = [start]
        visited[start] = 1
        qi = 0
        while qi < len(comp):
            u = comp[qi]
            qi += 1
            for v in adj[u]:
                if not visited[v]:
                    visited[v] = 1
                    comp.append(v)
        comp.sort()
        m = len(comp)
        if m == 1:
            v = comp[0]
            xv = new_var()
            emit([xv])
            rows[v] = [xv, [0]]
            continue

        delta = max(deg[v] for v in comp)
        s = min(span, 2 * (m - 1), delta * (delta + 2))
        k = s + 1
        pos_in_comp = {v: i for i, v in enumerate(comp)}

        loc_adj = [0] * m
        for i, u in enumerate(comp):
            mask = 0
            for v in adj[u]:
                mask |= 1 << pos_in_comp[v]
            loc_adj[i] = mask
        loc_g2 = [0] * m
        for i, u in enumerate(comp):
            acc = loc_adj[i]
            for v in adj[u]:
                acc |= loc_adj[pos_in_comp[v]]
            loc_g2[i] = acc & ~(1 << i)
        g2_deg = {comp[i]: _popcount(loc_g2[i]) for i in range(m)}

        false_groups: dict[tuple[int, ...], list[int]] = {}
        true_groups: dict[tuple[int, ...], list[int]] = {}
        for v in comp:
            false_groups.setdefault(tuple(adj[v]), []).append(v)
            true_groups.setdefault(tuple(sorted(adj[v] + [v])), []).append(v)
        twin_classes: list[tuple[list[int], bool]] = []
        twin_id = {v: v for v in comp}
        twin_meta = {v: (0, 1, False) for v in comp}
        for grp in false_groups.values():
            if len(grp) >= 2:
                twin_classes.append((grp, False))
                for rk, v in enumerate(grp):
                    twin_id[v] = grp[0]
                    twin_meta[v] = (rk, len(grp), False)
        for grp in true_groups.values():
            if len(grp) >= 2:
                twin_classes.append((grp, True))
                for rk, v in enumerate(grp):
                    twin_id[v] = grp[0]
                    twin_meta[v] = (rk, len(grp), True)

        pivot = min(comp, key=lambda v: (-deg[v], -twin_meta[v][1], -g2_deg[v], v))
        _, psize, ptrue = twin_meta[pivot]
        pgap = 2 if ptrue else 1
        pbound = (s - pgap * (psize - 1)) // 2

        x: dict[int, list[int]] = {}
        o: dict[int, list[int]] = {}
        doms: dict[int, list[int]] = {}
        empty_dom: set[int] = set()
        for v in comp:
            d = deg[v]
            if d > s - 1:
                allowed: list[int] = []
            elif d == s - 1:
                allowed = [0, s]
            else:
                allowed = list(range(k))
            rk, tsz, is_true = twin_meta[v]
            if tsz > 1:
                if is_true:
                    lo = 2 * rk
                    hi = s - 2 * (tsz - 1 - rk)
                    allowed = [c for c in allowed if lo <= c <= hi]
                elif len(allowed) >= tsz:
                    allowed = allowed[rk : len(allowed) - tsz + rk + 1]
                else:
                    allowed = []
            if v == pivot:
                allowed = [c for c in allowed if c <= pbound]

            if not allowed:
                empty_dom.add(v)
                fv = new_var()
                emit([fv])
                emit([-fv])
                dom = [0]
                xv = [fv]
            else:
                dom = allowed
                xv = [new_var() for _ in dom]

            rows[v] = [xv[0], dom]
            doms[v] = dom
            xrow = [_F] * k
            for lit, c in zip(xv, dom):
                xrow[c] = lit
            x[v] = xrow

            dm = len(dom)
            if dm == 1:
                emit([xv[0]])
                p: list[int] = []
            elif dm == 2:
                emit([xv[0], xv[1]])
                emit([-xv[0], -xv[1]])
                p = [xv[0]]
            else:
                p = [xv[0]] + [new_var() for _ in range(dm - 3)] + [-xv[dm - 1]]
                for i in range(1, dm - 1):
                    emit([-p[i - 1], p[i]])
                    emit([-xv[i], p[i]])
                    emit([-xv[i], -p[i - 1]])
                    emit([-p[i], p[i - 1], xv[i]])
            orow = []
            for c in range(s):
                idx = bisect_right(dom, c) - 1
                orow.append(_F if idx < 0 else (_T if idx >= dm - 1 else p[idx]))
            o[v] = orow

        emit([x[v][0] for v in comp])
        if s >= 4 and s % 2 == 0 and psize == 1:
            half = s // 2
            if x[pivot][half] != _F:
                v1 = min(adj[pivot], key=lambda v: (-deg[v], -g2_deg[v], v))
                emit([-x[pivot][half], o[v1][half - 2]])

        for grp, is_true in twin_classes:
            gap = 2 if is_true else 1
            if s < gap:
                continue
            for i in range(len(grp) - 1):
                ou, ov = o[grp[i]], o[grp[i + 1]]
                for c in range(gap):
                    emit([-ov[c]])
                for c in range(gap, s):
                    emit([-ov[c], ou[c - gap]])
                emit([ou[s - gap]])

        if m == 2:
            xu, xv = x[comp[0]], x[comp[1]]
            for c in range(k):
                emit([-xu[c], -xv[c]])
                if c < s:
                    emit([-xu[c], -xv[c + 1]])
                    emit([-xu[c + 1], -xv[c]])
            continue

        d2_pairs: set[tuple[int, int]] = set()
        for hood, centers in false_groups.items():
            d = len(hood)
            if d < 2:
                continue
            y_hood = [_F] * k
            for c in range(k):
                col = [x[u][c] for u in hood if x[u][c] != _F]
                if len(col) == 1:
                    y_hood[c] = col[0]
                elif len(col) >= 2:
                    yc = new_var()
                    y_hood[c] = yc
                    if d <= 6:
                        for lit in col:
                            emit([-lit, yc])
                        emit([-yc, *col])
                    else:
                        encode_tree_amo_or(col, yc)
            if d <= 6:
                for i in range(d):
                    u = hood[i]
                    for j in range(i + 1, d):
                        v = hood[j]
                        if twin_id[u] != twin_id[v]:
                            d2_pairs.add((u, v))

            for w in centers:
                xw = x[w]
                for c in range(k):
                    yc = y_hood[c]
                    if yc == _F:
                        continue
                    emit([-xw[c], -yc])
                    if c > 0:
                        emit([-xw[c - 1], -yc])
                    if c < s:
                        emit([-xw[c + 1], -yc])
                if s >= 2:
                    ow = o[w]
                    emit([-ow[1], -y_hood[0]])
                    emit([-ow[1], -y_hood[1]])
                    emit([ow[s - 2], -y_hood[s - 1]])
                    emit([ow[s - 2], -y_hood[s]])
                    for c in range(1, s - 1):
                        emit([-ow[c + 1], ow[c - 1], -y_hood[c]])
                        emit([-ow[c + 1], ow[c - 1], -y_hood[c + 1]])

                if w not in empty_dom and s - 3 <= d <= s - 1:
                    one_spare: list[int] = []
                    loose_set: set[int] = set()
                    loose_lits: list[int] = []
                    tight_exists = False
                    for a in doms[w]:
                        sp = s - (a > 0) - (a < s) - d
                        if sp == 0:
                            tight_exists = True
                        elif sp == 1:
                            one_spare.append(xw[a])
                        else:
                            loose_set.add(a)
                            loose_lits.append(xw[a])
                    if len(loose_lits) < len(doms[w]):
                        missing: list[int] = []
                        for a in range(k):
                            cov = [y_hood[a], *loose_lits]
                            for b in (a - 1, a, a + 1):
                                if 0 <= b <= s and b not in loose_set:
                                    cov.append(xw[b])
                            if one_spare:
                                z = new_var()
                                missing.append(z)
                                cov.append(z)
                                if tight_exists:
                                    emit([-z, *one_spare])
                            emit(cov)
                        encode_amo(missing)

            if d == s - 4 and d >= 4 and 5 * k <= 120 and 5 * (k - 1) <= amk_budget:
                encode_amk([-yc for yc in y_hood], k - d)
                amk_budget -= 5 * (k - 1)

        for u, v in sorted(d2_pairs):
            xu, xv = x[u], x[v]
            for c in range(k):
                emit([-xu[c], -xv[c]])

        if m >= max(4, k - 3) and s >= 2:
            nw_masks = {loc_adj[i] | (1 << i) for i in range(m) if deg[comp[i]] >= 2}
            order = sorted(range(m), key=lambda i: (-g2_deg[comp[i]], -deg[comp[i]], comp[i]))
            found: set[int] = set()
            for i in order[: min(m, 140)]:
                if deg[comp[i]] >= 2:
                    cm = loc_adj[i] | (1 << i)
                    cand = loc_g2[i] & ~cm
                    for u in adj[comp[i]]:
                        cand &= loc_g2[pos_in_comp[u]]
                        if not cand:
                            break
                    if cand:
                        for j in order:
                            if (cand >> j) & 1:
                                cm |= 1 << j
                                cand &= loc_g2[j]
                                if not cand:
                                    break
                        if cm not in nw_masks:
                            found.add(cm)
                if g2_deg[comp[i]] >= 3:
                    cm = 1 << i
                    cand = loc_g2[i]
                    for j in order:
                        if (cand >> j) & 1:
                            cm |= 1 << j
                            cand &= loc_g2[j]
                            if not cand:
                                break
                    if cm not in nw_masks:
                        found.add(cm)

            cliques = []
            for cm in found:
                vs = []
                tmp = cm
                while tmp:
                    lsb = tmp & -tmp
                    vs.append(comp[lsb.bit_length() - 1])
                    tmp ^= lsb
                cliques.append((len(vs), vs, cm))
            cliques.sort(key=lambda t: (-t[0], t[1]))

            kept: list[int] = []
            gt_done = False
            eq_cnt = 0
            tight_cnt = 0
            for sz, vs, cm in cliques:
                if any((cm & km) == cm for km in kept):
                    continue
                if sz > k:
                    if gt_done:
                        continue
                    gt_done = True
                    kept.append(cm)
                    c_prime, v_star = vs[:k], vs[k]
                    for c in range(k):
                        emit([x[u][c] for u in c_prime])
                        for u in c_prime:
                            emit([-x[v_star][c], -x[u][c]])
                elif sz == k and eq_cnt < 25:
                    eq_cnt += 1
                    kept.append(cm)
                    for c in range(k):
                        emit([x[u][c] for u in vs])
                elif sz >= 4 and 1 <= k - sz <= 3 and sz <= 48 and tight_cnt < 24:
                    if any((cm & nwm) == cm for nwm in nw_masks):
                        continue
                    b = k - sz
                    est = b * (k - 1)
                    if est <= amk_budget:
                        tight_cnt += 1
                        kept.append(cm)
                        z_lits: list[int] = []
                        fixed_miss = 0
                        for c in range(k):
                            col = [x[u][c] for u in vs if x[u][c] != _F]
                            if not col:
                                fixed_miss += 1
                            else:
                                z = new_var()
                                emit([z, *col])
                                z_lits.append(z)
                        encode_amk(z_lits, b - fixed_miss)
                        amk_budget -= est

    return nvars, clauses, {"n": n, "rows": rows}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    """Decode a SAT model into an L(2,1)-labeling witness."""
    if meta["n"] <= 0:
        return {"labeling": []}
    pos = {lit for lit in model_lits if lit > 0}
    labeling = []
    for start, dom in meta["rows"]:
        val = dom[0]
        for i, c in enumerate(dom):
            if start + i in pos:
                val = c
                break
        labeling.append(val)
    return {"labeling": labeling}
