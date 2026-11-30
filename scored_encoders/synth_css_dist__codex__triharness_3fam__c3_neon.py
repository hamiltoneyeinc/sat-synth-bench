from collections import deque
from itertools import combinations


def _insert_pivot(pivots: dict[int, int], r: int) -> int:
    x = r
    for c, p in pivots.items():
        if (x >> c) & 1:
            x ^= p
    if not x:
        return 0
    col = (x & -x).bit_length() - 1
    for c in pivots:
        if (pivots[c] >> col) & 1:
            pivots[c] ^= x
    pivots[col] = x
    return x


def rref(masks: list[int]) -> dict[int, int]:
    pivots: dict[int, int] = {}
    for m in masks:
        if m:
            _insert_pivot(pivots, m)
    return pivots


def nullspace(pivots: dict[int, int], n: int) -> list[int]:
    basis = []
    for j in range(n):
        if j in pivots:
            continue
        v = 1 << j
        for c, row in pivots.items():
            if (row >> j) & 1:
                v |= 1 << c
        basis.append(v)
    return basis


def col_sigs(basis: list[int], n: int) -> list[int]:
    sigs = [0] * n
    for idx, v in enumerate(basis):
        bit = 1 << idx
        m = v
        while m:
            lsb = m & -m
            sigs[lsb.bit_length() - 1] |= bit
            m ^= lsb
    return sigs


def logical_basis(ker_other: list[int], piv_self: dict[int, int]) -> list[int]:
    piv = dict(piv_self)
    res = []
    for v in ker_other:
        x = _insert_pivot(piv, v)
        if x:
            res.append(x if x.bit_count() < v.bit_count() else v)
    return res


def mask_to_bits(m: int) -> list[int]:
    bits = []
    while m:
        lsb = m & -m
        bits.append(lsb.bit_length() - 1)
        m ^= lsb
    return bits


def sparsify_vec(v: int, pool: list[int], passes: int = 4) -> int:
    cur = v
    w = cur.bit_count()
    for _ in range(passes):
        changed = False
        for r in pool:
            cand = cur ^ r
            wc = cand.bit_count()
            if wc < w:
                cur, w, changed = cand, wc, True
        if not changed:
            break
    return cur


def reduce_basis(raw_masks: list[int], n: int) -> tuple[list[int], list[int]]:
    uniq = sorted({m for m in raw_masks if m}, key=lambda m: (m.bit_count(), m))
    piv: dict[int, int] = {}
    basis, extra = [], []
    for m in uniq:
        if _insert_pivot(piv, m):
            basis.append(m)
        elif m.bit_count() <= 6 and len(extra) < n:
            extra.append(m)
    for _ in range(3):
        changed = False
        for i in range(len(basis)):
            bi = basis[i]
            wi = bi.bit_count()
            for j in range(len(basis)):
                if i != j:
                    cand = bi ^ basis[j]
                    wc = cand.bit_count()
                    if wc < wi:
                        bi, wi, changed = cand, wc, True
            basis[i] = bi
        if not changed:
            break
    return basis, extra


def _elim_on_mask(rows: list[int], mask: int) -> tuple[dict[int, int], list[int]]:
    piv: dict[int, int] = {}
    free: list[int] = []
    for r in rows:
        x = r
        m = x & mask
        while m:
            lsb = m & -m
            p = piv.get(lsb)
            if p is None:
                piv[lsb] = x
                x = 0
                break
            x ^= p
            m = x & mask
        if x:
            free.append(x)
    return piv, free


def _reduce_by_piv(vec: int, mask: int, piv: dict[int, int]) -> int:
    cur = vec
    m = cur & mask
    while m:
        lsb = m & -m
        p = piv.get(lsb)
        if p is None:
            return 0
        cur ^= p
        m = cur & mask
    return cur


def find_disjoint_reps(l_vec: int, check_basis: list[int], sparse_check: list[int], max_reps: int) -> list[int]:
    best = sparsify_vec(l_vec, sparse_check)
    piv0, _ = _elim_on_mask(check_basis, best)
    alt = _reduce_by_piv(best, best, piv0)
    if alt:
        alt = sparsify_vec(alt, sparse_check)
        if alt.bit_count() < best.bit_count():
            best = alt
    reps = [best]
    if max_reps <= 1:
        return reps
    used = best
    free_rows = list(check_basis)
    while len(reps) < max_reps:
        last = reps[-1]
        piv_r, free_rows = _elim_on_mask(free_rows, last)
        nxt = _reduce_by_piv(last, last, piv_r)
        if not nxt:
            break
        pool = [r for r in sparse_check if (r & used) == 0]
        if free_rows:
            pool.extend(free_rows)
        nxt = sparsify_vec(nxt, pool)
        reps.append(nxt)
        used |= nxt
    return reps


def find_extra_reps(rep0: int, sparse_check: list[int], seen: set[int], limit: int = 4) -> list[int]:
    w0 = rep0.bit_count()
    if w0 > 12:
        return []
    max_w = min(2 * w0, 12)
    out = []
    for b in mask_to_bits(rep0)[:limit]:
        bit = 1 << b
        for r in sparse_check:
            if r & bit:
                cand = sparsify_vec(rep0 ^ r, sparse_check, passes=2)
                if cand and cand not in seen and cand.bit_count() <= max_w:
                    seen.add(cand)
                    out.append(cand)
                break
    return out


class CNF:
    def __init__(self) -> None:
        self.nvars = 0
        self.clauses: list[list[int]] = []

    def new_var(self, track: list[int] | None = None) -> int:
        self.nvars += 1
        if track is not None:
            track.append(self.nvars)
        return self.nvars

    def add_xor_direct(self, lits: list[int]) -> None:
        m = len(lits)
        for mask in range(1 << m):
            if mask.bit_count() & 1:
                self.clauses.append([(-lits[i] if (mask >> i) & 1 else lits[i]) for i in range(m)])

    def add_xors_with_cse(self, xor_lists: list[list[int]], track: list[int]) -> None:
        xors = [list(x) for x in xor_lists if x]
        for _ in range(120):
            counts: dict[tuple[int, int], int] = {}
            for x in xors:
                lx = len(x)
                if 3 <= lx <= 32:
                    for i in range(lx):
                        u = x[i]
                        for j in range(i + 1, lx):
                            v = x[j]
                            pair = (u, v) if u < v else (v, u)
                            counts[pair] = counts.get(pair, 0) + 1
            if not counts:
                break
            best_pair, best_cnt = max(counts.items(), key=lambda kv: (kv[1], -kv[0][0], -kv[0][1]))
            if best_cnt < 2:
                break
            u, v = best_pair
            a = self.new_var(track)
            self.add_xor_direct([a, u, v])
            for x in xors:
                if u in x and v in x:
                    x.remove(u)
                    x.remove(v)
                    x.append(a)
        for x in xors:
            q = deque(x)
            while len(q) > 4:
                if len(q) == 5:
                    u, v = q.popleft(), q.popleft()
                    a = self.new_var(track)
                    self.add_xor_direct([a, u, v])
                else:
                    u, v, w = q.popleft(), q.popleft(), q.popleft()
                    a = self.new_var(track)
                    self.add_xor_direct([a, u, v, w])
                q.append(a)
            if q:
                self.add_xor_direct(list(q))

    def add_sinz(self, lits: list[int], k: int, track: list[int]) -> None:
        m = len(lits)
        if k >= m or k <= 0:
            return
        s = [[self.new_var(track) for _ in range(min(i + 1, k))] for i in range(m - 1)]
        self.clauses.append([-lits[0], s[0][0]])
        for i in range(1, m - 1):
            li = lits[i]
            self.clauses.append([-li, s[i][0]])
            for j in range(min(i, k)):
                self.clauses.append([-s[i - 1][j], s[i][j]])
            for j in range(1, min(i + 1, k)):
                self.clauses.append([-li, -s[i - 1][j - 1], s[i][j]])
            if i >= k:
                self.clauses.append([-li, -s[i - 1][k - 1]])
        self.clauses.append([-lits[m - 1], -s[m - 2][k - 1]])

    def add_totalizer(self, groups: list[list[int]], rest: list[int], w: int, track: list[int]) -> list[int]:
        def merge(left: list[int], right: list[int], is_root: bool) -> list[int]:
            a, b = len(left), len(right)
            if is_root:
                for i in range(a):
                    j = w - 1 - i
                    if 0 <= j < b:
                        self.clauses.append([-left[i], -right[j]])
                return []
            c = min(a + b, w)
            out = [self.new_var(track) for _ in range(c)]
            for i in range(a):
                self.clauses.append([-left[i], out[i]])
            for j in range(b):
                self.clauses.append([-right[j], out[j]])
            for i in range(a):
                for j in range(b):
                    idx = i + j + 1
                    if idx < w:
                        self.clauses.append([-left[i], -right[j], out[idx]])
                    elif idx == w:
                        self.clauses.append([-left[i], -right[j]])
            return out

        def reduce_nodes(nodes: list[list[int]], root_at_end: bool) -> list[int]:
            cur = list(nodes)
            while len(cur) > 1:
                nxt = []
                for i in range(0, len(cur), 2):
                    if i + 1 < len(cur):
                        nxt.append(merge(cur[i], cur[i + 1], root_at_end and len(cur) == 2))
                    else:
                        nxt.append(cur[i])
                cur = nxt
            return cur[0]

        g_nodes = [reduce_nodes([[v] for v in g], False) for g in groups if g]
        heads = [gn[0] for gn in g_nodes]
        r_nodes = [[v] for v in rest]
        if g_nodes and r_nodes:
            merge(reduce_nodes(g_nodes, False), reduce_nodes(r_nodes, False), True)
        elif g_nodes:
            reduce_nodes(g_nodes, True)
        elif r_nodes:
            reduce_nodes(r_nodes, True)
        return heads


def _add_stab_minimality(cnf: CNF, q_vars: list[int], stab_raw: list[int], n: int, w: int, track: list[int]) -> None:
    s_basis, s_extra = reduce_basis(stab_raw, n)
    stab_set = set(s_basis) | set(s_extra)
    by_q: list[list[int]] = [[] for _ in range(n)]
    base_list = sorted(stab_set, key=lambda m: (m.bit_count(), m))
    for idx, m in enumerate(base_list):
        for b in mask_to_bits(m):
            by_q[b].append(idx)
    checked_pairs: set[tuple[int, int]] = set()
    added = 0
    for rows in by_q:
        for i in range(len(rows)):
            a = rows[i]
            for j in range(i + 1, len(rows)):
                b = rows[j]
                pair = (a, b) if a < b else (b, a)
                if pair in checked_pairs:
                    continue
                checked_pairs.add(pair)
                xor_m = base_list[a] ^ base_list[b]
                if 3 <= xor_m.bit_count() <= 4 and xor_m not in stab_set:
                    stab_set.add(xor_m)
                    added += 1
                    if added >= 2 * n:
                        break
                if len(checked_pairs) >= 2000:
                    break
            if added >= 2 * n or len(checked_pairs) >= 2000:
                break
        if added >= 2 * n or len(checked_pairs) >= 2000:
            break
    for m in sorted(stab_set, key=lambda x: (x.bit_count(), x)):
        bits = mask_to_bits(m)
        wt = len(bits)
        if wt <= 2:
            continue
        lits = [q_vars[b] for b in bits]
        if wt == 3 and w >= 2:
            for a, b in combinations(lits, 2):
                cnf.clauses.append([-a, -b])
        elif wt == 4 and w >= 2:
            p, r = lits[0], lits[1:]
            for x in r:
                cnf.clauses.append([-p, -x])
            if w >= 3:
                cnf.clauses.append([-r[0], -r[1], -r[2]])
        elif wt == 5 and w >= 3:
            for tri in combinations(lits, 3):
                cnf.clauses.append([-x for x in tri])
        elif wt == 6 and w >= 3:
            p, r = lits[0], lits[1:]
            for a, b in combinations(r, 2):
                cnf.clauses.append([-p, -a, -b])
            if w >= 4:
                for quad in combinations(r, 4):
                    cnf.clauses.append([-x for x in quad])
        elif 7 <= wt <= 14:
            t = wt // 2
            if wt & 1:
                if t < w:
                    cnf.add_sinz(lits, t, track)
            elif t - 1 < w:
                cnf.add_sinz([lits[0], lits[0]] + lits[1:], t, track)


def encode_side(
    cnf: CNF,
    n: int,
    w: int,
    check_raw: list[int],
    stab_raw: list[int],
    piv_check: dict[int, int],
    ker_check: list[int],
    ker_stab: list[int],
    sel_guard: int,
) -> list[int]:
    track: list[int] = []
    q_vars = [cnf.new_var(track) for _ in range(n)]
    fixed_zero: set[int] = set()
    grp_c: dict[int, list[int]] = {}
    for i, s in enumerate(col_sigs(ker_check, n)):
        if s == 0:
            fixed_zero.add(i)
        else:
            grp_c.setdefault(s, []).append(i)
    for cls in grp_c.values():
        if len(cls) > w:
            fixed_zero.update(cls)
        elif len(cls) >= 2:
            for t in range(len(cls) - 1):
                u, v = q_vars[cls[t]], q_vars[cls[t + 1]]
                cnf.clauses.append([-u, v])
                cnf.clauses.append([u, -v])
    grp_s: dict[int, list[int]] = {}
    for i, s in enumerate(col_sigs(ker_stab, n)):
        if s == 0:
            fixed_zero.add(i)
        else:
            grp_s.setdefault(s, []).append(i)
    for cls in grp_s.values():
        if len(cls) >= 2:
            fixed_zero.update(cls[:-1])
    for i in sorted(fixed_zero):
        cnf.clauses.append([-q_vars[i]])

    c_basis, c_extra = reduce_basis(check_raw, n)
    sparse_check = sorted(set(c_basis) | set(c_extra), key=lambda m: (m.bit_count(), m))
    logicals = logical_basis(ker_stab, piv_check)
    for _ in range(2):
        logicals = [sparsify_vec(v, sparse_check) for v in logicals]
        for i in range(len(logicals)):
            li, wi = logicals[i], logicals[i].bit_count()
            for j in range(len(logicals)):
                if i != j:
                    cand = li ^ logicals[j]
                    wc = cand.bit_count()
                    if wc < wi:
                        li, wi = cand, wc
            logicals[i] = sparsify_vec(li, sparse_check)

    order = sorted(range(len(logicals)), key=lambda j: (logicals[j].bit_count(), logicals[j]))
    max_reps = 1 if w >= n else min(w + 1, n)
    reps_all: list[list[int]] = [[] for _ in range(len(logicals))]
    for rank_idx, j in enumerate(order):
        reps = find_disjoint_reps(logicals[j], c_basis, sparse_check, max_reps if rank_idx < 32 else 1)
        reps_all[j] = reps
        logicals[j] = reps[0]

    s_vars: list[int] = []
    xor_lists = [[q_vars[b] for b in mask_to_bits(m)] for m in sparse_check]
    for m in logicals:
        bits = mask_to_bits(m)
        if len(bits) == 1:
            s_vars.append(q_vars[bits[0]])
        else:
            sv = cnf.new_var(track)
            s_vars.append(sv)
            xor_lists.append([sv] + [q_vars[b] for b in bits])
    cnf.clauses.append(([sel_guard] + s_vars) if sel_guard else list(s_vars))
    cnf.add_xors_with_cse(xor_lists, track)

    best_j = max(
        range(len(logicals)),
        key=lambda j: (len(reps_all[j]), -sum(r.bit_count() for r in reps_all[j]), -j),
    )
    for j, reps in enumerate(reps_all):
        sv = s_vars[j]
        for r in reps:
            if r.bit_count() > 1:
                cnf.clauses.append([-sv] + [q_vars[b] for b in mask_to_bits(r)])
        if len(reps) < w + 1 and j in order[:16]:
            for r in find_extra_reps(reps[0], sparse_check, set(reps)):
                cnf.clauses.append([-sv] + [q_vars[b] for b in mask_to_bits(r)])
        if j != best_j and len(reps) >= w + 1:
            ys = []
            for r in reps[: w + 1]:
                y = cnf.new_var(track)
                ys.append(y)
                rlits = [q_vars[b] for b in mask_to_bits(r)]
                for x in rlits:
                    cnf.clauses.append([-x, y])
                cnf.clauses.append([-y] + rlits)
                cnf.clauses.append([-sv, y])
            cnf.clauses.append([-y for y in ys])

    groups, used_q = [], set()
    for r in reps_all[best_j]:
        g = [q_vars[b] for b in mask_to_bits(r) if b not in fixed_zero]
        if g:
            groups.append(g)
            used_q.update(g)
    rest = [q_vars[i] for i in range(n) if i not in fixed_zero and q_vars[i] not in used_q]
    if sum(len(g) for g in groups) + len(rest) > w:
        heads = cnf.add_totalizer(groups, rest, w, track)
        sv_best = s_vars[best_j]
        for h in heads:
            if h != sv_best:
                cnf.clauses.append([-sv_best, h])

    _add_stab_minimality(cnf, q_vars, stab_raw, n, w, track)
    if sel_guard:
        for v in track:
            cnf.clauses.append([-sel_guard, -v])
    return q_vars


def _rows_to_masks(rows: list[list[int]]) -> list[int]:
    out = []
    for row in rows:
        m = 0
        for q in row:
            m |= 1 << q
        if m:
            out.append(m)
    return out


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n, k, w = int(instance["n"]), int(instance["k"]), int(instance["max_weight"])
    if n <= 0 or k <= 0 or w <= 0:
        return 1, [[1], [-1]], {"unsat": True}
    hx_raw, hz_raw = _rows_to_masks(instance["HX"]), _rows_to_masks(instance["HZ"])
    piv_hx, piv_hz = rref(hx_raw), rref(hz_raw)
    if n - len(piv_hx) - len(piv_hz) <= 0:
        return 1, [[1], [-1]], {"unsat": True}
    ker_hx, ker_hz = nullspace(piv_hx, n), nullspace(piv_hz, n)
    cnf = CNF()
    if piv_hx == piv_hz:
        x_vars = encode_side(cnf, n, w, hz_raw, hx_raw, piv_hz, ker_hz, ker_hx, 0)
        return cnf.nvars, cnf.clauses, {"self_dual": True, "x_vars": x_vars}
    sel = cnf.new_var()
    x_vars = encode_side(cnf, n, w, hz_raw, hx_raw, piv_hz, ker_hz, ker_hx, sel)
    z_vars = encode_side(cnf, n, w, hx_raw, hz_raw, piv_hx, ker_hx, ker_hz, -sel)
    return cnf.nvars, cnf.clauses, {"self_dual": False, "sel": sel, "x_vars": x_vars, "z_vars": z_vars}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    true_vars = {lit for lit in model_lits if lit > 0}
    if meta.get("self_dual"):
        return {"type": "X", "support": [i for i, v in enumerate(meta["x_vars"]) if v in true_vars]}
    if meta["sel"] not in true_vars:
        supp = [i for i, v in enumerate(meta["x_vars"]) if v in true_vars]
        if supp:
            return {"type": "X", "support": supp}
    return {"type": "Z", "support": [i for i, v in enumerate(meta["z_vars"]) if v in true_vars]}
