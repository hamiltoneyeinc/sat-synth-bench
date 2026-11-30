"""Sound SAT encoder for synth_css_dist (CSS code minimum distance), stdlib only."""
from collections import deque
import heapq
from itertools import combinations
from math import comb


def _bits(m: int) -> list[int]:
    out = []
    while m:
        lsb = m & -m
        out.append(lsb.bit_length() - 1)
        m ^= lsb
    return out


def _rows_to_masks(rows: list[list[int]], n: int) -> list[int]:
    out = []
    seen = set()
    for row in rows:
        m = 0
        for q in row:
            if 0 <= q < n:
                m ^= 1 << q
        if m and m not in seen:
            seen.add(m)
            out.append(m)
    return out


def _insert_ech(ech: dict[int, int], m: int) -> bool:
    while m:
        p = m & -m
        b = ech.get(p)
        if b is None:
            ech[p] = m
            return True
        m ^= b
    return False


def _rref(masks: list[int]) -> dict[int, int]:
    basis: dict[int, int] = {}
    for m in masks:
        _insert_ech(basis, m)
    pivs = sum(basis)
    for p in sorted(basis, reverse=True):
        r = basis[p]
        rem = r & (pivs ^ p)
        while rem:
            q = rem & -rem
            r ^= basis[q]
            rem ^= q
        basis[p] = r
    return basis


def _reduce_rows(masks: list[int], passes: int = 4) -> list[int]:
    rows = list(dict.fromkeys(m for m in masks if m))
    if len(rows) <= 1 or len(rows) > 300:
        return rows
    for _ in range(passes):
        changed = False
        rows.sort(key=lambda m: (m.bit_count(), m))
        for i in range(len(rows) - 1, -1, -1):
            ri = rows[i]
            best, best_w = ri, ri.bit_count()
            for j, rj in enumerate(rows):
                if i != j:
                    c = ri ^ rj
                    cw = c.bit_count()
                    if 0 < cw < best_w:
                        best, best_w = c, cw
            if best != ri:
                rows[i] = best
                changed = True
        rows = list(dict.fromkeys(rows))
        if not changed:
            break
    return rows


def _bfs_order(n: int, masks: list[int]) -> list[int]:
    adj = [set() for _ in range(n)]
    for cap in (16, n):
        has_edge = False
        for m in masks:
            if 2 <= m.bit_count() <= cap:
                qs = _bits(m)
                for a in qs:
                    adj[a].update(qs)
                has_edge = True
        if has_edge:
            break
    for q in range(n):
        adj[q].discard(q)
    seen = [False] * n
    order = []
    for start in sorted(range(n), key=lambda q: (len(adj[q]), q)):
        if seen[start]:
            continue
        seen[start] = True
        dq = deque([start])
        while dq:
            u = dq.popleft()
            order.append(u)
            for w in sorted(adj[u], key=lambda q: (len(adj[q]), q)):
                if not seen[w]:
                    seen[w] = True
                    dq.append(w)
    return order


def _emit_small_xor(lits: list[int], parity: int, add_cl) -> None:
    ln = len(lits)
    for mask in range(1 << ln):
        if (mask.bit_count() & 1) != parity:
            add_cl([-lits[i] if (mask >> i) & 1 else lits[i] for i in range(ln)])


def _run_cse(xors: list[list], add_cl, new_var, max_cse: int = 400) -> None:
    var_xors: dict[int, set[int]] = {}
    pair_cnt: dict[tuple[int, int], int] = {}
    for idx, (vs, _) in enumerate(xors):
        if 3 <= len(vs) <= 32:
            sv = sorted(vs)
            for v in sv:
                var_xors.setdefault(v, set()).add(idx)
            for i in range(len(sv)):
                u = sv[i]
                for j in range(i + 1, len(sv)):
                    p = (u, sv[j])
                    pair_cnt[p] = pair_cnt.get(p, 0) + 1
    heap = [(-c, u, v) for (u, v), c in pair_cnt.items() if c >= 2]
    heapq.heapify(heap)
    added = 0
    while heap and added < max_cse:
        neg_c, u, v = heapq.heappop(heap)
        cur_c = pair_cnt.get((u, v), 0)
        if cur_c < 2 or cur_c > -neg_c:
            continue
        if cur_c < -neg_c:
            heapq.heappush(heap, (-cur_c, u, v))
            continue
        idxs = [i for i in sorted(var_xors.get(u, ()) & var_xors.get(v, ()))
                if 3 <= len(xors[i][0]) <= 32]
        if len(idxs) < 2:
            pair_cnt[(u, v)] = len(idxs)
            continue
        t = new_var()
        added += 1
        _emit_small_xor([u, v, t], 0, add_cl)
        vt = var_xors.setdefault(t, set())
        vu, vv = var_xors[u], var_xors[v]
        for idx in idxs:
            vs = xors[idx][0]
            vs.remove(u)
            vs.remove(v)
            vu.discard(idx)
            vv.discard(idx)
            pair_cnt[(u, v)] = pair_cnt.get((u, v), 0) - 1
            for w in vs:
                pu = (u, w) if u < w else (w, u)
                pv = (v, w) if v < w else (w, v)
                pair_cnt[pu] = pair_cnt.get(pu, 0) - 1
                pair_cnt[pv] = pair_cnt.get(pv, 0) - 1
            vs.add(t)
            if len(vs) >= 3:
                vt.add(idx)
                for w in vs:
                    if w != t:
                        pt = (w, t) if w < t else (t, w)
                        nc = pair_cnt.get(pt, 0) + 1
                        pair_cnt[pt] = nc
                        if nc >= 2:
                            heapq.heappush(heap, (-nc, pt[0], pt[1]))
            else:
                for w in vs:
                    if w != t:
                        var_xors[w].discard(idx)


def _at_most(items: list[tuple[int, int]], bound: int, guard: list[int],
             add_cl, new_var, need_out: bool = False) -> list[int]:
    if bound < 0:
        if guard:
            add_cl(list(guard))
        else:
            v = new_var()
            add_cl([v])
            add_cl([-v])
        return []
    kept = []
    for v, m in items:
        if m > bound:
            add_cl(guard + [-v])
        else:
            kept.append((v, m))
    size = sum(m for _, m in kept)
    if size <= bound:
        return []
    if not need_out:
        if bound == size - 1:
            add_cl(guard + [-v for v, _ in kept])
            return []
        if len(kept) == size and size <= 12 and comb(size, bound + 1) <= 20:
            vs = [v for v, _ in kept]
            for sub in combinations(vs, bound + 1):
                add_cl(guard + [-v for v in sub])
            return []
    lower = (not need_out) and (size - bound < bound + 1)
    target = size - bound if lower else bound + 1
    cap = target if lower else bound
    offset = 1 if lower else 0
    pref = [0]
    for _, m in kept:
        pref.append(pref[-1] + m)

    def merge(s: int, e: int, root: bool = False) -> list[int]:
        if e - s == 1:
            v, m = kept[s]
            return [-v if lower else v] * min(m, cap)
        mid = (s + e) // 2
        left = merge(s, mid)
        right = merge(mid, e)
        w = pref[e] - pref[s]
        left = left + [0] if lower else [0] + [-x for x in left]
        right = right + [0] if lower else [0] + [-x for x in right]
        out = []
        if not root:
            cnt = min(w, cap)
            out = [new_var() for _ in range(cnt)]
            for c in range(1, cnt):
                add_cl([-out[c], out[c - 1]])
        top = min(w, target)
        bot = target if root else 1
        for i, a in enumerate(left):
            lo = max(0, bot - i - offset)
            hi = min(len(right) - 1, top - i - offset)
            for j in range(lo, hi + 1):
                b = right[j]
                lvl = i + j + offset
                cl = [a] if a else []
                if b:
                    cl.append(b)
                if root or lvl > cap:
                    add_cl(guard + cl)
                else:
                    cl.append(-out[lvl - 1] if lower else out[lvl - 1])
                    add_cl(cl)
        return out

    return merge(0, len(kept), root=not need_out)


def _group_vars(qs: list[int], rep: dict[int, int], rep_var: dict[int, int]) -> list[tuple[int, int]]:
    counts: dict[int, int] = {}
    for q in qs:
        v = rep_var[rep[q]]
        counts[v] = counts.get(v, 0) + 1
    return list(counts.items())


def _encode_branch(
    n: int, w_bound: int, stab_masks: list[int], stab_rref: dict[int, int],
    check_masks: list[int], check_rref: dict[int, int], sel_guard: int,
    add_cl, new_var,
) -> list[list[int]]:
    order = _bfs_order(n, check_masks + stab_masks)
    rank = [0] * n
    for pos, q in enumerate(order):
        rank[q] = pos
    forced_zero: set[int] = set()
    stab_groups: dict[int, list[int]] = {}
    for q in range(n):
        bit = 1 << q
        img = stab_rref.get(bit, 0) ^ bit
        if img == 0:
            forced_zero.add(q)
        else:
            stab_groups.setdefault(img, []).append(q)
    for grp in stab_groups.values():
        if len(grp) >= 2:
            grp.sort(key=rank.__getitem__)
            forced_zero.update(grp[:-1])

    active_reps = [q for q in order if q not in forced_zero]
    rep = {q: q for q in active_reps}
    groups = {q: [q] for q in active_reps}

    def collapse(m: int) -> int:
        out = 0
        for q in _bits(m):
            r = rep.get(q)
            if r is not None:
                out ^= 1 << r
        return out

    while True:
        c_rref = _rref([c for c in (collapse(m) for m in check_masks) if c])
        changed = False
        cg: dict[int, list[int]] = {}
        for r in active_reps:
            bit = 1 << r
            img = c_rref.get(bit, 0) ^ bit
            if img == 0:
                for q in groups.pop(r):
                    del rep[q]
                changed = True
            else:
                cg.setdefault(img, []).append(r)
        for rgrp in cg.values():
            if len(rgrp) >= 2:
                rgrp.sort(key=rank.__getitem__)
                keep = rgrp[0]
                for r2 in rgrp[1:]:
                    for q in groups.pop(r2):
                        rep[q] = keep
                        groups[keep].append(q)
                changed = True
        if not changed:
            break
        active_reps = [r for r in active_reps if r in groups]

    orig_c = sorted({c for c in (collapse(m) for m in check_masks) if c},
                    key=lambda m: (m.bit_count(), m))
    rref_c = sorted({c for c in c_rref.values() if c},
                    key=lambda m: (m.bit_count(), m))
    pool = sorted(set(orig_c) | set(_reduce_rows(orig_c)) | set(_reduce_rows(rref_c)),
                  key=lambda m: (m.bit_count(), m))
    ech: dict[int, int] = {}
    checks: set[int] = set()
    for m in pool:
        if _insert_ech(ech, m):
            checks.add(m)
    checks.update(m for m in ech.values() if m.bit_count() <= 3)
    extra_orig = [m for m in orig_c if m.bit_count() <= 6 and m not in checks]
    checks.update(extra_orig[:min(len(checks) + 16, 120)])
    extra_pool = [m for m in pool if m.bit_count() <= 4 and m not in checks]
    checks.update(extra_pool[:40])

    stab_pivs = sum(stab_rref)
    free_bits = [q for q in range(n) if not ((stab_pivs >> q) & 1)]
    forms = {q: 1 << q for q in free_bits}
    for p_bit, row in stab_rref.items():
        for q in _bits(row ^ p_bit):
            forms[q] |= p_bit
    free_mask = sum(1 << q for q in free_bits)
    columns = {q: 0 for q in free_bits}
    for idx, row in enumerate(check_rref.values()):
        for q in _bits(row & free_mask):
            columns[q] |= 1 << idx
    cforms = {q: collapse(m) for q, m in forms.items()}
    col_pivs: dict[int, int] = {}
    logs = []
    for q in sorted(free_bits, key=lambda q: (-cforms[q].bit_count(), q)):
        if not _insert_ech(col_pivs, columns[q]):
            logs.append(cforms[q])
    reducers = sorted(checks | set(rref_c), key=lambda m: (m.bit_count(), m))
    passes = 12 if len(logs) * (len(logs) + len(reducers)) <= 150000 else 3
    for _ in range(passes):
        changed = False
        for i in range(len(logs)):
            li = logs[i]
            if not li:
                continue
            wi = li.bit_count()
            for r in reducers:
                c = li ^ r
                cw = c.bit_count()
                if cw < wi:
                    li, wi, changed = c, cw, True
                    if wi == 0:
                        break
            if wi:
                for j in range(len(logs)):
                    if j != i and logs[j]:
                        c = li ^ logs[j]
                        cw = c.bit_count()
                        if cw < wi:
                            li, wi, changed = c, cw, True
                            if wi == 0:
                                break
            logs[i] = li
        if not changed:
            break
    logs = sorted({m for m in logs if m}, key=lambda m: (m.bit_count(), m))
    if not logs:
        if sel_guard:
            add_cl([sel_guard])
        else:
            v = new_var()
            add_cl([v])
            add_cl([-v])
        return []

    rep_var = {r: new_var() for r in active_reps}
    var_rank = {rep_var[r]: rank[r] for r in active_reps}
    if sel_guard:
        for r in active_reps:
            add_cl([-sel_guard, -rep_var[r]])

    raw_xors: dict[tuple[frozenset[int], int], None] = {}
    for m in sorted(checks, key=lambda x: (x.bit_count(), x)):
        raw_xors[(frozenset(rep_var[r] for r in _bits(m)), 0)] = None
    if len(logs) == 1:
        vs = {rep_var[r] for r in _bits(logs[0])}
        if sel_guard == 0:
            raw_xors[(frozenset(vs), 1)] = None
        else:
            raw_xors[(frozenset(vs | {abs(sel_guard)}), 1 if sel_guard > 0 else 0)] = None
    else:
        y_lits = []
        for lm in logs:
            vs = {rep_var[r] for r in _bits(lm)}
            if len(vs) == 1:
                y_lits.append(next(iter(vs)))
            else:
                y = new_var()
                y_lits.append(y)
                raw_xors[(frozenset(vs | {y}), 0)] = None
                if sel_guard:
                    add_cl([-sel_guard, -y])
        add_cl(([sel_guard] if sel_guard else []) + y_lits)

    xors = [[set(fs), p] for fs, p in raw_xors]
    _run_cse(xors, add_cl, new_var)
    seen_xors = set()
    for vs, parity in xors:
        key = (frozenset(vs), parity)
        if key in seen_xors:
            continue
        seen_xors.add(key)
        lits = sorted(vs, key=lambda v: var_rank.get(v, n + v))
        while len(lits) > 4:
            nxt, i, ln = [], 0, len(lits)
            while i + 1 < ln:
                aux = new_var()
                _emit_small_xor([lits[i], lits[i + 1], aux], 0, add_cl)
                nxt.append(aux)
                i += 2
            if i < ln:
                nxt.append(lits[i])
            lits = nxt
        if lits:
            _emit_small_xor(lits, parity, add_cl)

    max_sw = min(2 * w_bound, 14)
    st_pool = stab_masks + _reduce_rows(stab_masks) + _reduce_rows(list(stab_rref.values()))
    base_st = list(dict.fromkeys(m for m in st_pool if 3 <= m.bit_count() <= max_sw))
    seen_st = set(base_st)
    pair_cap = min(8, 2 * w_bound)
    small_st = sorted((m for m in base_st if m.bit_count() <= 10),
                      key=lambda m: (m.bit_count(), m))[:200]
    extra_st = []
    for i in range(len(small_st)):
        g1 = small_st[i]
        for j in range(i + 1, len(small_st)):
            g2 = small_st[j]
            if g1 & g2:
                g = g1 ^ g2
                if 3 <= g.bit_count() <= pair_cap and g not in seen_st:
                    seen_st.add(g)
                    extra_st.append(g)
    extra_st.sort(key=lambda m: (m.bit_count(), m))
    for g in base_st + extra_st[:250]:
        w = g.bit_count()
        half = w // 2
        supp = _bits(g)
        i_min = min(supp, key=rank.__getitem__)
        s_act = [q for q in supp if q in rep]
        if w % 2 == 0 and i_min in rep:
            vmin = rep_var[rep[i_min]]
            rem_qs = [q for q in s_act if q != i_min]
            rem_all = _group_vars(rem_qs, rep, rep_var)
            m_same = 0
            rem_other = []
            for v, m in rem_all:
                if v == vmin:
                    m_same = m
                else:
                    rem_other.append((v, m))
            if (w >= 8 and w_bound > half and len(rem_qs) > half
                    and m_same == 0 and all(m <= half for _, m in rem_other)):
                out = _at_most(rem_other, half, [], add_cl, new_var, need_out=True)
                add_cl([-vmin, -out[half - 2]])
            else:
                if w_bound >= half:
                    _at_most(rem_other, half - 2 - m_same, [-vmin], add_cl, new_var)
                if w_bound > half and len(rem_qs) > half:
                    _at_most(rem_all, half, [], add_cl, new_var)
        elif w_bound > half and len(s_act) > half:
            _at_most(_group_vars(s_act, rep, rep_var), half, [], add_cl, new_var)

    _at_most([(rep_var[r], len(groups[r])) for r in active_reps],
             w_bound, [], add_cl, new_var)
    return [[q, rep_var[r]] for q, r in sorted(rep.items())]


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = int(instance.get("n", 0) or 0)
    w_bound = int(instance.get("max_weight", 0) or 0)
    k_in = int(instance.get("k", 0) or 0)
    triv = (1, [[1], [-1]], {"self_dual": True, "sel": 0, "branches": []})
    if n <= 0 or w_bound < 1 or k_in <= 0:
        return triv
    hx = _rows_to_masks(instance.get("HX") or [], n)
    hz = _rows_to_masks(instance.get("HZ") or [], n)
    rref_x, rref_z = _rref(hx), _rref(hz)
    if n - len(rref_x) - len(rref_z) <= 0:
        return triv
    self_dual = rref_x == rref_z
    nvars = 0
    clauses: list[list[int]] = []
    seen_short: set[tuple[int, ...]] = set()

    def new_var() -> int:
        nonlocal nvars
        nvars += 1
        return nvars

    def add_cl(cl: list[int]) -> None:
        if len(cl) <= 3:
            key = tuple(sorted(cl))
            if key in seen_short:
                return
            seen_short.add(key)
        clauses.append(cl)

    sel = 0 if self_dual else new_var()
    branches = [
        ["X", _encode_branch(n, w_bound, hx, rref_x, hz, rref_z, sel, add_cl, new_var)]
    ]
    if not self_dual:
        branches.append(
            ["Z", _encode_branch(n, w_bound, hz, rref_z, hx, rref_x, -sel, add_cl, new_var)]
        )
    if nvars == 0 or not clauses:
        return triv
    return nvars, clauses, {"self_dual": self_dual, "sel": sel, "branches": branches}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    pos = {lit for lit in model_lits if lit > 0}
    branches = meta.get("branches") or []
    if not branches:
        return {"type": "X", "support": []}
    idx = 0 if meta["self_dual"] or meta["sel"] not in pos else 1
    typ, q_vars = branches[idx]
    return {"type": typ, "support": sorted(q for q, v in q_vars if v in pos)}
