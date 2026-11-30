"""High-performance sound SAT encoder for synth_css_dist."""

from collections import Counter, deque
from itertools import combinations
import random

_popcount = int.bit_count if hasattr(int, "bit_count") else (lambda x: bin(x).count("1"))


def _rows_to_masks(rows: list[list[int]]) -> list[int]:
    out = set()
    for row in rows:
        m = 0
        for q in row:
            m |= 1 << q
        if m:
            out.add(m)
    return sorted(out)


def _mask_to_qubits(mask: int) -> list[int]:
    out = []
    while mask:
        lsb = mask & -mask
        out.append(lsb.bit_length() - 1)
        mask ^= lsb
    return out


def _rref_basis(masks: list[int]) -> list[tuple[int, int]]:
    basis: dict[int, int] = {}
    for m in masks:
        x = m
        for p, row in basis.items():
            if (x >> p) & 1:
                x ^= row
        if x:
            p = (x & -x).bit_length() - 1
            for q in basis:
                if (basis[q] >> p) & 1:
                    basis[q] ^= x
            basis[p] = x
    return sorted(basis.items())


def _reduce_mask(x: int, rref: list[tuple[int, int]]) -> int:
    for p, row in rref:
        if (x >> p) & 1:
            x ^= row
    return x


def _apply_perm(masks: list[int], perm: list[int]) -> list[int]:
    out = []
    for m in masks:
        nm = 0
        x = m
        while x:
            lsb = x & -x
            nm |= 1 << perm[lsb.bit_length() - 1]
            x ^= lsb
        out.append(nm)
    return out


def _greedy_reduce_vec(x: int, basis_rows: list[int], max_passes: int = 3) -> int:
    w = _popcount(x)
    for _ in range(max_passes):
        improved = False
        for h in basis_rows:
            if x & h:
                cand = x ^ h
                cw = _popcount(cand)
                if cw < w:
                    x, w = cand, cw
                    improved = True
        if not improved:
            break
    return x


def _sparsify_rows(masks: list[int], rref: list[tuple[int, int]]) -> list[int]:
    if len(masks) > 2 * len(rref) + 32:
        rows = sorted(set(masks), key=lambda m: (_popcount(m), m))[: 2 * len(rref) + 32]
    else:
        rows = list(masks)
    if len(rows) <= 220:
        for _ in range(4):
            changed = False
            rows.sort(key=lambda m: (_popcount(m), m))
            for i in range(len(rows)):
                ri = rows[i]
                wi = _popcount(ri)
                if wi <= 2:
                    continue
                for j in range(len(rows)):
                    if i == j:
                        continue
                    rj = rows[j]
                    if ri & rj:
                        c = ri ^ rj
                        if c and _popcount(c) < wi:
                            ri, wi = c, _popcount(c)
                            changed = True
                rows[i] = ri
            rows = sorted(set(m for m in rows if m))
            if not changed:
                break
    # Ensure full rowspace coverage (in case truncation happened)
    cur_rref = _rref_basis(rows)
    if len(cur_rref) < len(rref):
        for _, row in rref:
            if _reduce_mask(row, cur_rref):
                rows.append(row)
                cur_rref = _rref_basis(rows)
    return sorted(set(rows), key=lambda m: (_popcount(m), m))


def _collect_low_weight_stabs(sparse_rows: list[int], max_w: int) -> list[int]:
    stabs = {m for m in sparse_rows if 1 <= _popcount(m) <= min(8, 2 * max_w)}
    small = [m for m in sparse_rows if _popcount(m) <= 6][:160]
    for i in range(len(small)):
        ri = small[i]
        for j in range(i + 1, len(small)):
            rj = small[j]
            if ri & rj:
                c = ri ^ rj
                if 1 <= _popcount(c) <= min(4, 2 * max_w):
                    stabs.add(c)
    return sorted(stabs, key=lambda m: (_popcount(m), m))


def _find_sparse_logical_basis(
    n: int,
    rref_orth: list[tuple[int, int]],
    rref_stab: list[tuple[int, int]],
    stab_sparse: list[int],
    k: int,
    seed: int,
) -> list[int]:
    orth_rows = [row for _, row in rref_orth]
    rng = random.Random(seed)
    n_trials = 10 if n <= 180 else 4
    base_cands: set[int] = set()
    extra_cands: set[int] = set()
    for t in range(n_trials + 1):
        perm = list(range(n))
        if t > 0:
            rng.shuffle(perm)
        inv = [0] * n
        for q, pos in enumerate(perm):
            inv[pos] = q
        p_rref = rref_orth if t == 0 else _rref_basis(_apply_perm(orth_rows, perm))
        pivots = {p for p, _ in p_rref}
        for f in range(n):
            if f in pivots:
                continue
            kv = 1 << f
            for p, row in p_rref:
                if (row >> f) & 1:
                    kv |= 1 << p
            vec = kv if t == 0 else _apply_perm([kv], inv)[0]
            if _reduce_mask(vec, rref_stab):
                if t == 0:
                    base_cands.add(vec)
                else:
                    extra_cands.add(vec)
    red_basis = stab_sparse[:160]
    ordered_extra = sorted(extra_cands - base_cands, key=lambda m: (_popcount(m), m))[: max(8 * k, 80)]
    pool = set()
    for vec in sorted(base_cands) + ordered_extra:
        pool.add(_greedy_reduce_vec(vec, red_basis, 3))
    ranked = sorted(pool, key=lambda m: (_popcount(m), m))
    comb = dict(rref_stab)
    logicals: list[int] = []
    for vec in ranked:
        x = vec
        for p, row in comb.items():
            if (x >> p) & 1:
                x ^= row
        if x:
            p = (x & -x).bit_length() - 1
            for q in comb:
                if (comb[q] >> p) & 1:
                    comb[q] ^= x
            comb[p] = x
            logicals.append(vec)
            if len(logicals) == k:
                break
    for _ in range(2):
        changed = False
        for i in range(len(logicals)):
            best = logicals[i]
            bw = _popcount(best)
            for j in range(len(logicals)):
                if i == j:
                    continue
                c = _greedy_reduce_vec(best ^ logicals[j], red_basis, 2)
                if _popcount(c) < bw:
                    best, bw = c, _popcount(c)
                    changed = True
            logicals[i] = best
        if not changed:
            break
    logicals.sort(key=lambda m: (_popcount(m), m))
    return logicals


def _bfs_qubit_order(n: int, checks: list[int], seed_masks: list[int]) -> list[int]:
    q_to_c: list[list[int]] = [[] for _ in range(n)]
    c_list = [_mask_to_qubits(m) for m in checks if 2 <= _popcount(m) <= 20]
    for ci, qs in enumerate(c_list):
        for q in qs:
            q_to_c[q].append(ci)
    visited = [False] * n
    c_vis = [False] * len(c_list)
    order: list[int] = []
    dq: deque[int] = deque()
    starts = _mask_to_qubits(seed_masks[0]) if seed_masks else []
    for q in starts:
        if not visited[q]:
            visited[q] = True
            dq.append(q)
    for fallback in range(n):
        if not dq and not visited[fallback]:
            visited[fallback] = True
            dq.append(fallback)
        while dq:
            u = dq.popleft()
            order.append(u)
            for ci in q_to_c[u]:
                if not c_vis[ci]:
                    c_vis[ci] = True
                    for v in c_list[ci]:
                        if not visited[v]:
                            visited[v] = True
                            dq.append(v)
    return order


def _has_xz_involution(n: int, rref_hx: list[tuple[int, int]], rref_hz: list[tuple[int, int]]) -> bool:
    if len(rref_hx) != len(rref_hz):
        return False
    if rref_hx == rref_hz:
        return True
    hx_rows = [r for _, r in rref_hx]
    rev = [n - 1 - i for i in range(n)]
    if _rref_basis(_apply_perm(hx_rows, rev)) == rref_hz:
        return True
    if n % 2 == 0:
        half = n // 2
        swap = [(i + half) % n for i in range(n)]
        if _rref_basis(_apply_perm(hx_rows, swap)) == rref_hz:
            return True
    return False


class _Builder:
    def __init__(self, nvars: int) -> None:
        self.nvars = nvars
        self.clauses: list[list[int]] = []

    def new_var(self) -> int:
        self.nvars += 1
        return self.nvars

    def add_small_xor(self, lits: list[int], parity: int, guard: list[int]) -> None:
        m = len(lits)
        for mask in range(1 << m):
            if (_popcount(mask) & 1) != parity:
                cl = list(guard)
                for i in range(m):
                    cl.append(-lits[i] if (mask >> i) & 1 else lits[i])
                self.clauses.append(cl)

    def add_xors_cse(self, xors: list[tuple[list[int], int]], guard: list[int]) -> None:
        work: list[tuple[set[int], int]] = [(set(vs), p) for vs, p in xors if vs]
        pair_cache: dict[tuple[int, int], int] = {}
        for _ in range(6):
            counts: Counter[tuple[int, int]] = Counter()
            for vs, _ in work:
                if 3 <= len(vs) <= 16:
                    sv = sorted(vs)
                    for i in range(len(sv)):
                        ui = sv[i]
                        for j in range(i + 1, len(sv)):
                            counts[(ui, sv[j])] += 1
            best = sorted(((-c, u, v) for (u, v), c in counts.items() if c >= 2))
            if not best:
                break
            used: set[int] = set()
            selected: list[tuple[int, int]] = []
            for _, u, v in best:
                if u not in used and v not in used:
                    used.add(u)
                    used.add(v)
                    selected.append((u, v))
            if not selected:
                break
            for u, v in selected:
                t = self.new_var()
                pair_cache[(u, v)] = t
                self.add_small_xor([t, u, v], 0, guard)
                for vs, _ in work:
                    if u in vs and v in vs:
                        vs.remove(u)
                        vs.remove(v)
                        vs.add(t)
        max_direct = 3 if guard else 4
        for vs, parity in work:
            dq = deque(sorted(vs))
            while len(dq) > max_direct:
                a = dq.popleft()
                b = dq.popleft()
                key = (a, b) if a < b else (b, a)
                t = pair_cache.get(key)
                if t is None:
                    t = self.new_var()
                    pair_cache[key] = t
                    self.add_small_xor([t, a, b], 0, guard)
                dq.append(t)
            self.add_small_xor(list(dq), parity, guard)

    def add_totalizer_amk(self, lits: list[int], k: int) -> None:
        m = len(lits)
        if k >= m:
            return
        if k <= 0:
            for x in lits:
                self.clauses.append([-x])
            return
        if k == m - 1:
            self.clauses.append([-x for x in lits])
            return

        def build(arr: list[int], is_root: bool) -> list[int]:
            if len(arr) == 1:
                return [arr[0]]
            mid = len(arr) // 2
            left = build(arr[:mid], False)
            right = build(arr[mid:], False)
            nl, nr = len(left), len(right)
            lo = max(1, k + 1 - nr)
            hi = min(nl, k)
            for i in range(lo, hi + 1):
                j = k + 1 - i
                self.clauses.append([-left[i - 1], -right[j - 1]])
            if is_root:
                return []
            nout = min(nl + nr, k)
            out = [self.new_var() for _ in range(nout)]
            for i in range(1, nl + 1):
                self.clauses.append([-left[i - 1], out[i - 1]])
            for j in range(1, nr + 1):
                self.clauses.append([-right[j - 1], out[j - 1]])
            for i in range(1, nl + 1):
                lim = min(nr, nout - i)
                for j in range(1, lim + 1):
                    self.clauses.append([-left[i - 1], -right[j - 1], out[i + j - 1]])
            return out

        build(lits, True)

    def add_coset_symbreak(self, stabs: list[int], rank: list[int], max_w: int, guard: list[int]) -> None:
        heavy_count = 0
        for s in stabs:
            qs = sorted(_mask_to_qubits(s), key=lambda q: rank[q])
            w = len(qs)
            if w > 6:
                heavy_count += 1
                if heavy_count > 48:
                    continue
            if w & 1:
                m = w // 2
                if m + 1 <= max_w:
                    for comb in combinations(qs, m + 1):
                        self.clauses.append(guard + [-(q + 1) for q in comb])
            else:
                m = w // 2
                a0, rest = qs[0], qs[1:]
                if m <= max_w:
                    for comb in combinations(rest, m - 1):
                        self.clauses.append(guard + [-(a0 + 1)] + [-(q + 1) for q in comb])
                if m + 1 <= max_w:
                    for comb in combinations(rest, m + 1):
                        self.clauses.append(guard + [-(q + 1) for q in comb])


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = int(instance["n"])
    k_in = int(instance["k"])
    max_w = int(instance["max_weight"])
    if n <= 0 or k_in <= 0 or max_w <= 0:
        return 1, [[1], [-1]], {"n": max(0, n), "is_z_var": None}
    hx_raw = _rows_to_masks(instance["HX"])
    hz_raw = _rows_to_masks(instance["HZ"])
    rref_hx = _rref_basis(hx_raw)
    rref_hz = _rref_basis(hz_raw)
    actual_k = n - len(rref_hx) - len(rref_hz)
    if actual_k <= 0:
        return 1, [[1], [-1]], {"n": n, "is_z_var": None}
    hx_sparse = _sparsify_rows(hx_raw, rref_hx)
    hz_sparse = _sparsify_rows(hz_raw, rref_hz)
    single_x = _has_xz_involution(n, rref_hx, rref_hz)
    lz_rows = _find_sparse_logical_basis(n, rref_hx, rref_hz, hz_sparse, actual_k, 1337)
    lx_rows = [] if single_x else _find_sparse_logical_basis(n, rref_hz, rref_hx, hx_sparse, actual_k, 7331)
    seeds = lz_rows if (single_x or _popcount(lz_rows[0]) <= _popcount(lx_rows[0])) else lx_rows
    order = _bfs_qubit_order(n, hz_sparse if single_x else (hz_sparse + hx_sparse), seeds)
    rank = [0] * n
    for pos, q in enumerate(order):
        rank[q] = pos
    b = _Builder(n)
    is_z_var = None if single_x else b.new_var()
    b.clauses.append([i + 1 for i in range(n)])
    b.add_totalizer_amk([q + 1 for q in order], max_w)
    sx = _collect_low_weight_stabs(hx_sparse, max_w)
    if single_x:
        xors = [([q + 1 for q in _mask_to_qubits(m)], 0) for m in hz_sparse]
        if actual_k == 1:
            xors.append(([q + 1 for q in _mask_to_qubits(lz_rows[0])], 1))
        else:
            ys = []
            for m in lz_rows:
                qs = [q + 1 for q in _mask_to_qubits(m)]
                if len(qs) == 1:
                    ys.append(qs[0])
                else:
                    y = b.new_var()
                    ys.append(y)
                    xors.append((qs + [y], 0))
            b.clauses.append(ys)
        b.add_xors_cse(xors, [])
        b.add_coset_symbreak(sx, rank, max_w, [])
    else:
        gx, gz = [is_z_var], [-is_z_var]
        shared_set = {m for m in hz_sparse if _reduce_mask(m, rref_hx) == 0} | {
            m for m in hx_sparse if _reduce_mask(m, rref_hz) == 0
        }
        shared_xors = [([q + 1 for q in _mask_to_qubits(m)], 0) for m in sorted(shared_set, key=lambda m: (_popcount(m), m))]
        if shared_xors:
            b.add_xors_cse(shared_xors, [])
        for checks, logicals, guard in (
            ([m for m in hz_sparse if m not in shared_set], lz_rows, gx),
            ([m for m in hx_sparse if m not in shared_set], lx_rows, gz),
        ):
            bxors = [([q + 1 for q in _mask_to_qubits(m)], 0) for m in checks]
            if actual_k == 1:
                bxors.append(([q + 1 for q in _mask_to_qubits(logicals[0])], 1))
            else:
                ys = []
                for m in logicals:
                    qs = [q + 1 for q in _mask_to_qubits(m)]
                    if len(qs) == 1:
                        ys.append(qs[0])
                    else:
                        y = b.new_var()
                        ys.append(y)
                        bxors.append((qs + [y], 0))
                b.clauses.append(guard + ys)
            b.add_xors_cse(bxors, guard)
        sz = _collect_low_weight_stabs(hz_sparse, max_w)
        sx_set, sz_set = set(sx), set(sz)
        shared_s = sorted(sx_set & sz_set, key=lambda m: (_popcount(m), m))
        if shared_s:
            b.add_coset_symbreak(shared_s, rank, max_w, [])
        b.add_coset_symbreak([m for m in sx if m not in sz_set], rank, max_w, gx)
        b.add_coset_symbreak([m for m in sz if m not in sx_set], rank, max_w, gz)
    return b.nvars, b.clauses, {"n": n, "is_z_var": is_z_var}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    pos = {lit for lit in model_lits if lit > 0}
    n = int(meta["n"])
    is_z_var = meta.get("is_z_var")
    op_type = "Z" if (is_z_var is not None and is_z_var in pos) else "X"
    support = [i for i in range(n) if (i + 1) in pos]
    return {"type": op_type, "support": support}
