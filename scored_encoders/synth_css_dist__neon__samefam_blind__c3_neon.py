from collections import deque
from itertools import combinations
import random

_popcount = int.bit_count if hasattr(int, "bit_count") else lambda x: bin(x).count("1")


def _rev_mask(m, n):
    out = 0
    while m:
        lsb = m & -m
        out |= 1 << (n - 1 - (lsb.bit_length() - 1))
        m ^= lsb
    return out


def _rref_insert(pivots, x):
    while x:
        b = x.bit_length() - 1
        if b in pivots:
            x ^= pivots[b]
        else:
            for pb in list(pivots):
                if (x >> pb) & 1:
                    x ^= pivots[pb]
            for pb in pivots:
                if (pivots[pb] >> b) & 1:
                    pivots[pb] ^= x
            pivots[b] = x
            return True
    return False


def _rref(masks):
    pivots = {}
    for m in masks:
        _rref_insert(pivots, m)
    return pivots


def _reduce(x, pivots):
    for pb in pivots:
        if (x >> pb) & 1:
            x ^= pivots[pb]
    return x


def _nullspace_with_perm(masks, n, perm):
    inv = [0] * n
    for pos, q in enumerate(perm):
        inv[q] = pos
    pmasks = []
    for m in masks:
        pm = 0
        t = m
        while t:
            lsb = t & -t
            pm |= 1 << inv[lsb.bit_length() - 1]
            t ^= lsb
        pmasks.append(pm)
    pivots = _rref(pmasks)
    basis = []
    for f in range(n):
        if f in pivots:
            continue
        kv = 1 << perm[f]
        for pb, prow in pivots.items():
            if (prow >> f) & 1:
                kv |= 1 << perm[pb]
        basis.append(kv)
    return basis


def _shorten_basis(masks):
    pivots = {}
    basis = []
    for m in sorted(set(masks), key=lambda x: (_popcount(x), x)):
        if m and _rref_insert(pivots, m):
            basis.append(m)
    for _ in range(15):
        changed = False
        for i in range(len(basis)):
            bi = basis[i]
            wi = _popcount(bi)
            for j in range(len(basis)):
                if i != j:
                    cand = bi ^ basis[j]
                    wc = _popcount(cand)
                    if wc < wi:
                        bi, wi = cand, wc
                        basis[i] = bi
                        changed = True
        if not changed:
            break
    return basis


def _greedy_reduce_vec(v, pool):
    w = _popcount(v)
    while True:
        improved = False
        for h in pool:
            cand = v ^ h
            wc = _popcount(cand)
            if wc < w:
                v, w = cand, wc
                improved = True
        if not improved:
            return v


def _sparse_logicals(hx_masks, hz_masks, hz_short, rref_hz, n, k):
    deg = [0] * n
    for m in hx_masks:
        t = m
        while t:
            lsb = t & -t
            deg[lsb.bit_length() - 1] += 1
            t ^= lsb
    perms = [
        list(range(n)),
        list(range(n - 1, -1, -1)),
        sorted(range(n), key=lambda q: (deg[q], q)),
        sorted(range(n), key=lambda q: (-deg[q], q)),
    ]
    rng = random.Random(42)
    for _ in range(6 if n <= 250 else 2):
        p = list(range(n))
        rng.shuffle(p)
        perms.append(p)
    pool = sorted(
        {m for m in (set(hz_masks) | set(hz_short)) if m},
        key=lambda x: (_popcount(x), x),
    )
    cands = set()
    for p in perms:
        for v in _nullspace_with_perm(hx_masks, n, p):
            if _reduce(v, rref_hz) != 0:
                cands.add(_greedy_reduce_vec(v, pool))
    aug = dict(rref_hz)
    logs = []
    for v in sorted(cands, key=lambda x: (_popcount(x), x)):
        if _rref_insert(aug, v):
            logs.append(v)
            if len(logs) == k:
                break
    for _ in range(5):
        changed = False
        for i in range(len(logs)):
            for j in range(len(logs)):
                if i != j:
                    cand = _greedy_reduce_vec(logs[i] ^ logs[j], pool)
                    if _popcount(cand) < _popcount(logs[i]):
                        logs[i] = cand
                        changed = True
        if not changed:
            break
    return logs


def _emit_small_xor(vs, rhs, clauses):
    m = len(vs)
    for mask in range(1 << m):
        if (_popcount(mask) & 1) != rhs:
            clauses.append([(-vs[i] if (mask >> i) & 1 else vs[i]) for i in range(m)])


def _encode_xors(raw_xors, alloc, clauses):
    xors = []
    seen = set()
    for s, rhs in raw_xors:
        key = (frozenset(s), rhs)
        if key not in seen:
            seen.add(key)
            xors.append([set(s), rhs])
    for _ in range(250):
        counts = {}
        for s, _ in xors:
            if len(s) < 3:
                continue
            vs = sorted(s)
            lim = min(len(vs), 24)
            for i in range(lim):
                a = vs[i]
                for j in range(i + 1, lim):
                    p = (a, vs[j])
                    counts[p] = counts.get(p, 0) + 1
        if not counts:
            break
        best = min(counts, key=lambda p: (-counts[p], p))
        if counts[best] < 2:
            break
        a, b = best
        u = alloc()
        _emit_small_xor([a, b, u], 0, clauses)
        for s, _ in xors:
            if a in s and b in s:
                s.remove(a)
                s.remove(b)
                s.add(u)
    emitted = set()
    for s, rhs in xors:
        key = (frozenset(s), rhs)
        if key in emitted:
            continue
        emitted.add(key)
        vs = sorted(s)
        if not vs:
            if rhs:
                u = alloc()
                clauses.append([u])
                clauses.append([-u])
            continue
        while len(vs) > 4:
            nxt = []
            i = 0
            while i + 1 < len(vs):
                u = alloc()
                _emit_small_xor([vs[i], vs[i + 1], u], 0, clauses)
                nxt.append(u)
                i += 2
            if i < len(vs):
                nxt.append(vs[i])
            vs = nxt
        _emit_small_xor(vs, rhs, clauses)


def _emit_sinz(lits, k_cap, alloc, clauses, enforce_ub=True, need_last=False):
    n = len(lits)
    prev = [lits[0]]
    for i in range(1, n):
        if enforce_ub and i >= k_cap:
            clauses.append(sorted({-lits[i], -prev[k_cap - 1]}))
        if i == n - 1 and not need_last:
            break
        w = min(i + 1, k_cap)
        cur = [alloc() for _ in range(w)]
        clauses.append(sorted({-lits[i], cur[0]}))
        clauses.append(sorted({-prev[0], cur[0]}))
        for j in range(1, w):
            clauses.append(sorted({-lits[i], -prev[j - 1], cur[j]}))
            if j < len(prev):
                clauses.append(sorted({-prev[j], cur[j]}))
        prev = cur
    return prev


def _emit_totalizer(leaves, w_cap, alloc, clauses):
    def rec(nodes, is_root):
        if len(nodes) == 1:
            return nodes[0]
        mid = len(nodes) // 2
        left = rec(nodes[:mid], False)
        right = rec(nodes[mid:], False)
        a, b = len(left), len(right)
        c = min(a + b, w_cap)
        out = [] if is_root else [alloc() for _ in range(c)]
        for k in range(1, len(out)):
            clauses.append([-out[k], out[k - 1]])
        for i in range(a + 1):
            for j in range(b + 1):
                s = i + j
                if s == 0:
                    continue
                if s <= c and not is_root:
                    if i == 0:
                        clauses.append([-right[j - 1], out[s - 1]])
                    elif j == 0:
                        clauses.append([-left[i - 1], out[s - 1]])
                    else:
                        clauses.append([-left[i - 1], -right[j - 1], out[s - 1]])
                elif s == w_cap + 1:
                    clauses.append([-left[i - 1], -right[j - 1]])
        return out
    rec(leaves, True)


def _emit_coset_minimality(stab_masks, stab_short, q_to_var, n, w_cap, alloc, clauses):
    base = sorted(
        {m for m in (set(stab_masks) | set(stab_short)) if 3 <= _popcount(m) <= min(10, 2 * w_cap + 1)},
        key=lambda x: (_popcount(x), x),
    )
    stab_set = set(base)
    low = [m for m in base if _popcount(m) <= 6][:120]
    extra = []
    for i in range(len(low)):
        mi = low[i]
        for j in range(i + 1, len(low)):
            if _popcount(mi & low[j]) >= 2:
                c = mi ^ low[j]
                wc = _popcount(c)
                if 3 <= wc <= min(4, 2 * w_cap + 1) and c not in stab_set:
                    stab_set.add(c)
                    extra.append(c)
                    if len(extra) >= 200:
                        break
        if len(extra) >= 200:
            break
    for h in base + extra:
        qs = [q for q in range(n) if (h >> q) & 1]
        w = len(qs)
        m = w // 2
        if w & 1:
            lits = [q_to_var[q] for q in qs if q_to_var[q]]
            if len(lits) <= m:
                continue
            if w <= 5:
                for comb in combinations(lits, m + 1):
                    clauses.append(sorted({-v for v in comb}))
            else:
                _emit_sinz(lits, m, alloc, clauses, enforce_ub=True)
        else:
            v0 = q_to_var[qs[0]]
            rest = [q_to_var[q] for q in qs[1:] if q_to_var[q]]
            if w == 4:
                if v0:
                    for v in rest:
                        clauses.append(sorted({-v0, -v}))
                if len(rest) >= 3:
                    clauses.append(sorted({-v for v in rest}))
            elif w == 6:
                if v0 and len(rest) >= 2:
                    for a, b in combinations(rest, 2):
                        clauses.append(sorted({-v0, -a, -b}))
                if len(rest) >= 4:
                    for comb in combinations(rest, 4):
                        clauses.append(sorted({-v for v in comb}))
            else:
                sub1 = len(rest) > m
                sub2 = bool(v0) and len(rest) >= m - 1
                if sub1 or sub2:
                    last = _emit_sinz(rest, m if sub1 else m - 1, alloc, clauses, enforce_ub=sub1, need_last=sub2)
                    if sub2:
                        clauses.append(sorted({-v0, -last[m - 2]}))


def _col_sigs(rows, n):
    sigs = [0] * n
    for r_idx, row in enumerate(rows):
        bit = 1 << r_idx
        m = row
        while m:
            lsb = m & -m
            sigs[lsb.bit_length() - 1] |= bit
            m ^= lsb
    return sigs


def _prep_side(g_primal, g_dual, log_masks, n, w_cap, uneliminated=False):
    col_p = _col_sigs(g_primal, n)
    col_d = _col_sigs(g_dual, n)
    forced_zero = {q for q in range(n) if col_p[q] == 0 or col_d[q] == 0}
    d_groups = {}
    for q in range(n):
        if col_d[q]:
            d_groups.setdefault(col_d[q], []).append(q)
    for qs in d_groups.values():
        if len(qs) >= 2:
            forced_zero.update(qs[:-1])
    p_groups = {}
    for q in range(n):
        if col_p[q]:
            p_groups.setdefault(col_p[q], []).append(q)
    classes, forced_flags = [], []
    for sig in sorted(p_groups, key=lambda s: p_groups[s][0]):
        qs = p_groups[sig]
        is_dead = bool(forced_zero.intersection(qs)) or len(qs) > w_cap
        if not is_dead or uneliminated:
            classes.append(qs)
            forced_flags.append(is_dead)
    q_to_ci = [-1] * n
    for ci, qs in enumerate(classes):
        for q in qs:
            q_to_ci[q] = ci
    dead_side = True
    for lm in log_masks:
        s = set()
        m = lm
        while m:
            lsb = m & -m
            ci = q_to_ci[lsb.bit_length() - 1]
            m ^= lsb
            if ci >= 0 and not forced_flags[ci]:
                s.symmetric_difference_update((ci,))
        if s:
            dead_side = False
            break
    return classes, forced_flags, dead_side


def _encode_side(classes, forced_flags, check_masks, check_short, stab_masks, stab_short, log_masks, n, w_cap, sel_lit, alloc, clauses):
    nc = len(classes)
    q_to_ci = [-1] * n
    for ci, qs in enumerate(classes):
        for q in qs:
            q_to_ci[q] = ci
    adj = [set() for _ in range(nc)]
    for m in set(check_short) | set(stab_short) | {x for x in check_masks if _popcount(x) <= 8}:
        cis = set()
        t = m
        while t:
            lsb = t & -t
            ci = q_to_ci[lsb.bit_length() - 1]
            t ^= lsb
            if ci >= 0:
                cis.add(ci)
        if 2 <= len(cis) <= 8:
            for a in cis:
                adj[a].update(cis)
                adj[a].discard(a)
    order, seen = [], [False] * nc
    q_bfs = deque()
    for lm in sorted(log_masks, key=lambda x: (_popcount(x), x)):
        t = lm
        while t:
            lsb = t & -t
            ci = q_to_ci[lsb.bit_length() - 1]
            t ^= lsb
            if ci >= 0 and not seen[ci]:
                seen[ci] = True
                q_bfs.append(ci)
    for start in range(nc):
        while q_bfs:
            u = q_bfs.popleft()
            order.append(u)
            for nb in sorted(adj[u]):
                if not seen[nb]:
                    seen[nb] = True
                    q_bfs.append(nb)
        if not seen[start]:
            seen[start] = True
            q_bfs.append(start)
    ci_to_var = [0] * nc
    q_to_var = [0] * n
    leaves = []
    vmap = []
    for ci in order:
        v = alloc()
        ci_to_var[ci] = v
        for q in classes[ci]:
            q_to_var[q] = v
            vmap.append([q, v])
        if forced_flags[ci]:
            clauses.append([-v])
        else:
            if sel_lit is not None:
                clauses.append([sel_lit, -v])
            leaves.append([v] * len(classes[ci]))

    def mask_vars(mask):
        s = set()
        t = mask
        while t:
            lsb = t & -t
            v = q_to_var[lsb.bit_length() - 1]
            t ^= lsb
            if v:
                s.symmetric_difference_update((v,))
        return s

    xors = []
    for m in set(check_short) | {x for x in check_masks if _popcount(x) <= 6}:
        s = mask_vars(m)
        if s:
            xors.append((s, 0))
    log_sets = [s for s in (mask_vars(m) for m in log_masks) if s]
    if len(log_sets) == 1:
        s = log_sets[0]
        if sel_lit is None:
            xors.append((s, 1))
            if len(s) >= 3:
                clauses.append(sorted(s))
        else:
            t_var = abs(sel_lit)
            xors.append((s | {t_var}, 0 if sel_lit > 0 else 1))
            if len(s) >= 2:
                clauses.append([-sel_lit] + sorted(s))
    else:
        p_vars, union_s = [], set()
        for s in log_sets:
            union_s.update(s)
            if len(s) == 1:
                p_vars.append(next(iter(s)))
            else:
                p = alloc()
                p_vars.append(p)
                xors.append((s | {p}, 0))
                if len(s) >= 3:
                    clauses.append([-p] + sorted(s))
        clauses.append(p_vars if sel_lit is None else ([-sel_lit] + p_vars))
        if 2 <= len(union_s) <= 32:
            clauses.append(sorted(union_s) if sel_lit is None else ([-sel_lit] + sorted(union_s)))
    _encode_xors(xors, alloc, clauses)
    if sum(len(lf) for lf in leaves) > w_cap:
        _emit_totalizer(leaves, w_cap, alloc, clauses)
    _emit_coset_minimality(stab_masks, stab_short, q_to_var, n, w_cap, alloc, clauses)
    return vmap


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = int(instance["n"])
    w_cap = int(instance["max_weight"])
    if n <= 0 or w_cap <= 0:
        return 1, [[1], [-1]], {"unsat": True}
    hx_masks = []
    for row in instance["HX"]:
        m = 0
        for q in row:
            m |= 1 << q
        if m:
            hx_masks.append(m)
    hz_masks = []
    for row in instance["HZ"]:
        m = 0
        for q in row:
            m |= 1 << q
        if m:
            hz_masks.append(m)
    rref_hx, rref_hz = _rref(hx_masks), _rref(hz_masks)
    k = n - len(rref_hx) - len(rref_hz)
    if k <= 0:
        return 1, [[1], [-1]], {"unsat": True}
    exact_dual = rref_hx == rref_hz
    same_side = exact_dual
    if not same_side and len(rref_hx) == len(rref_hz):
        if _rref([_rev_mask(m, n) for m in rref_hx.values()]) == rref_hz and _rref([_rev_mask(m, n) for m in rref_hz.values()]) == rref_hx:
            same_side = True
    hx_short = _shorten_basis(hx_masks)
    hz_short = hx_short if exact_dual else _shorten_basis(hz_masks)
    lz = _sparse_logicals(hx_masks, hz_masks, hz_short, rref_hz, n, k)
    lx = lz if exact_dual else _sparse_logicals(hz_masks, hx_masks, hx_short, rref_hx, n, k)
    g_x = list(rref_hx.values()) + lx
    g_z = list(rref_hz.values()) + lz
    xc, xf, x_dead = _prep_side(g_x, g_z, lz, n, w_cap)
    if same_side:
        if x_dead:
            xc, xf, _ = _prep_side(g_x, g_z, lz, n, w_cap, uneliminated=True)
        use_x, use_z = True, False
    else:
        zc, zf, z_dead = _prep_side(g_z, g_x, lx, n, w_cap)
        if x_dead and z_dead:
            xc, xf, _ = _prep_side(g_x, g_z, lz, n, w_cap, uneliminated=True)
            zc, zf, _ = _prep_side(g_z, g_x, lx, n, w_cap, uneliminated=True)
            use_x, use_z = True, True
        else:
            use_x, use_z = not x_dead, not z_dead
    nvars, clauses = 0, []

    def alloc():
        nonlocal nvars
        nvars += 1
        return nvars

    sel = alloc() if (use_x and use_z) else None
    x_map = _encode_side(xc, xf, hz_masks, hz_short, hx_masks, hx_short, lz, n, w_cap, sel if sel else None, alloc, clauses) if use_x else []
    z_map = _encode_side(zc, zf, hx_masks, hx_short, hz_masks, hz_short, lx, n, w_cap, -sel if sel else None, alloc, clauses) if use_z else []
    meta = {"selector": sel, "single_type": None if sel else ("X" if use_x else "Z"), "x_map": x_map, "z_map": z_map}
    return nvars, clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    if meta.get("unsat"):
        return {"type": "X", "support": []}
    pos = {lit for lit in model_lits if lit > 0}
    sel = meta.get("selector")
    typ = ("X" if sel in pos else "Z") if sel is not None else meta["single_type"]
    vmap = meta["x_map"] if typ == "X" else meta["z_map"]
    return {"type": typ, "support": sorted(q for q, v in vmap if v in pos)}
