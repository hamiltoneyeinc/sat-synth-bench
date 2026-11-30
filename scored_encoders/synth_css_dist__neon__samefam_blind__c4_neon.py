from collections import defaultdict, deque
import heapq
from itertools import combinations
import random

_pop = int.bit_count if hasattr(int, "bit_count") else (lambda x: bin(x).count("1"))


def _bits(m: int) -> list[int]:
    out = []
    while m:
        lsb = m & -m
        out.append(lsb.bit_length() - 1)
        m ^= lsb
    return out


def _rref_insert(pivots: dict[int, int], x: int) -> bool:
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


def _rref(masks: list[int]) -> dict[int, int]:
    pivots: dict[int, int] = {}
    for m in masks:
        _rref_insert(pivots, m)
    return pivots


def _nullspace(masks: list[int], n: int, perm: list[int]) -> list[int]:
    inv = [0] * n
    for pos, q in enumerate(perm):
        inv[q] = pos
    pmasks = []
    for m in masks:
        pm = 0
        for q in _bits(m):
            pm |= 1 << inv[q]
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


def _shorten_basis(masks: list[int]) -> list[int]:
    pivots: dict[int, int] = {}
    basis = []
    for m in sorted(set(masks), key=lambda x: (_pop(x), x)):
        if m and _rref_insert(pivots, m):
            basis.append(m)
    for _ in range(10):
        changed = False
        for i in range(len(basis)):
            bi, wi = basis[i], _pop(basis[i])
            if wi <= 2:
                continue
            for j in range(len(basis)):
                if i != j:
                    cand = bi ^ basis[j]
                    wc = _pop(cand)
                    if wc < wi:
                        bi, wi, changed = cand, wc, True
            basis[i] = bi
        if not changed:
            break
    return basis


def _shrink(v: int, pool: list[int]) -> int:
    w = _pop(v)
    for _ in range(10):
        improved = False
        for h in pool:
            if h & v:
                cand = v ^ h
                wc = _pop(cand)
                if wc < w:
                    v, w, improved = cand, wc, True
        if not improved:
            break
    return v


def _sparse_logicals(h_comm: list[int], h_stab: list[int], stab_short: list[int], rref_stab: dict[int, int], n: int, k: int) -> list[int]:
    deg = [0] * n
    for m in h_comm:
        for q in _bits(m):
            deg[q] += 1
    perms = [list(range(n)), list(range(n - 1, -1, -1)), sorted(range(n), key=lambda q: (deg[q], q)), sorted(range(n), key=lambda q: (-deg[q], q))]
    if n <= 200:
        rng = random.Random(42)
        for _ in range(4):
            p = list(range(n))
            rng.shuffle(p)
            perms.append(p)
    pool = sorted({m for m in h_stab + stab_short if m}, key=lambda x: (_pop(x), x))
    cands = set()
    for p in perms:
        for v in _nullspace(h_comm, n, p):
            r = v
            for pb, prow in rref_stab.items():
                if (r >> pb) & 1:
                    r ^= prow
            if r:
                cands.add(_shrink(v, pool))
    aug, logs = dict(rref_stab), []
    for v in sorted(cands, key=lambda x: (_pop(x), x)):
        if _rref_insert(aug, v):
            logs.append(v)
            if len(logs) == k:
                break
    for _ in range(4):
        changed = False
        for i in range(len(logs)):
            for j in range(len(logs)):
                if i != j:
                    cand = _shrink(logs[i] ^ logs[j], pool)
                    if _pop(cand) < _pop(logs[i]):
                        logs[i], changed = cand, True
        if not changed:
            break
    return sorted(logs, key=lambda x: (_pop(x), x))


def _check_dual_sym(rref_x: dict[int, int], rref_z: dict[int, int], n: int) -> bool:
    if len(rref_x) != len(rref_z):
        return False
    if rref_x == rref_z:
        return True
    perms = [[n - 1 - i for i in range(n)]]
    s = int(n**0.5)
    if s * s == n and s > 1:
        perms.append([(i % s) * s + (i // s) for i in range(n)])
        perms.append([(i % s) * s + (s - 1 - i // s) for i in range(n)])
    if n % 2 == 0:
        h = n // 2
        perms.extend([[(i + h) % n for i in range(n)], [h - 1 - i for i in range(h)] + [n - 1 - i for i in range(h)], [n - 1 - ((i + h) % n) for i in range(n)]])
        sh = int(h**0.5)
        if sh * sh == h and sh > 1:
            perms.append([h + (i % sh) * sh + (i // sh) for i in range(h)] + [(i % sh) * sh + (i // sh) for i in range(h)])
    rx_vals, rz_vals = list(rref_x.values()), list(rref_z.values())
    for perm in perms:
        def _apply(rows):
            out = []
            for m in rows:
                nm = 0
                for q in _bits(m):
                    nm |= 1 << perm[q]
                out.append(nm)
            return _rref(out)
        if _apply(rx_vals) == rref_z and _apply(rz_vals) == rref_x:
            return True
    return False


def _find_coset_rep(target: int, basis_s: list[int], avoid_cols: list[int], s_sparse: list[int]) -> int:
    cur, rows, cleared = target, list(basis_s), 0
    for c in avoid_cols:
        bit = 1 << c
        piv_i, piv_w = -1, 10**9
        for i, r in enumerate(rows):
            if r & bit:
                w = _pop(r)
                if w < piv_w:
                    piv_w, piv_i = w, i
        if piv_i < 0:
            continue
        piv = rows.pop(piv_i)
        if cur & bit:
            cur ^= piv
        for i in range(len(rows)):
            if rows[i] & bit:
                rows[i] ^= piv
        cleared |= bit
    reducers = [r for r in s_sparse if (r & cleared) == 0] + [r for r in rows if r]
    return _shrink(cur, reducers)


def _collect_coset_reps(L: list[int], basis_s: list[int], s_sparse: list[int], cls_w: list[int], nc: int, W: int):
    k = len(L)
    L_best = list(L)
    disj_all = [[t] for t in L]
    used_all = list(L)
    seen_all = [{t} for t in L]
    dead_j = [False] * k
    budget = 140 if nc <= 250 else 70
    if basis_s:
        for j in range(k):
            disj_w = min(cls_w[c] for c in _bits(L[j]))
            while disj_w <= W and budget > 0:
                budget -= 1
                rep = _find_coset_rep(L[j], basis_s, _bits(used_all[j]), s_sparse)
                if rep == 0:
                    dead_j[j] = True
                    break
                if rep & used_all[j]:
                    break
                disj_all[j].append(rep)
                seen_all[j].add(rep)
                used_all[j] |= rep
                disj_w += min(cls_w[c] for c in _bits(rep))
                if _pop(rep) < _pop(L_best[j]):
                    L_best[j] = rep
    extra_all: list[list[int]] = [[] for _ in range(k)]
    max_ex = min(10, max(3, 40 // max(1, k)))
    if basis_s and budget > 0:
        for j in range(k):
            if dead_j[j] or sum(min(cls_w[c] for c in _bits(r)) for r in disj_all[j]) > W:
                continue
            usage = [0] * nc
            for r in disj_all[j]:
                for c in _bits(r):
                    usage[c] += 1
            for _ in range(max_ex):
                if budget <= 0:
                    break
                budget -= 1
                avoid = sorted((c for c in range(nc) if usage[c] > 0), key=lambda c: (-usage[c], c))
                rep = _find_coset_rep(L_best[j], basis_s, avoid, s_sparse)
                if rep == 0:
                    dead_j[j] = True
                    break
                if rep in seen_all[j]:
                    break
                seen_all[j].add(rep)
                extra_all[j].append(rep)
                if _pop(rep) < _pop(L_best[j]):
                    L_best[j] = rep
                for c in _bits(rep):
                    usage[c] += 1
    return L_best, disj_all, extra_all, dead_j


class _CNF:
    def __init__(self):
        self.nvars = 0
        self.clauses: list[list[int]] = []
        self.seen: set[tuple[int, ...]] = set()
        self.pair_var: dict[tuple[int, int], int] = {}

    def new_var(self) -> int:
        self.nvars += 1
        return self.nvars

    def emit(self, cl: list[int]) -> None:
        s = set(cl)
        if not s or any(-x in s for x in s):
            return
        out = sorted(s)
        key = tuple(out)
        if key not in self.seen:
            self.seen.add(key)
            self.clauses.append(out)

    def small_xor(self, vs: list[int], rhs: int) -> None:
        m = len(vs)
        for mask in range(1 << m):
            if (_pop(mask) & 1) != rhs:
                self.emit([(-vs[i] if (mask >> i) & 1 else vs[i]) for i in range(m)])

    def xor_def(self, u: int, v: int) -> int:
        key = (u, v) if u < v else (v, u)
        if key not in self.pair_var:
            a = self.new_var()
            self.pair_var[key] = a
            self.small_xor([u, v, a], 0)
        return self.pair_var[key]

    def emit_xors(self, raw_xors: list[tuple[set[int], int]]) -> None:
        xors, seen = [], set()
        for s, rhs in raw_xors:
            key = (frozenset(s), rhs)
            if key not in seen:
                seen.add(key)
                xors.append([set(s), rhs])
        if sum(len(s) * len(s) for s, _ in xors) <= 250000:
            occ: dict[tuple[int, int], set[int]] = defaultdict(set)
            for idx, (s, _) in enumerate(xors):
                if len(s) >= 3:
                    sv = sorted(s)
                    for i in range(len(sv)):
                        u = sv[i]
                        for j in range(i + 1, len(sv)):
                            occ[(u, sv[j])].add(idx)
            heap = [(-len(idxs), u, v) for (u, v), idxs in occ.items() if len(idxs) >= 2]
            heapq.heapify(heap)
            steps = 0
            while heap and steps < 500:
                neg_c, u, v = heapq.heappop(heap)
                idxs = occ.get((u, v))
                if not idxs or len(idxs) < 2:
                    continue
                if -len(idxs) != neg_c:
                    heapq.heappush(heap, (-len(idxs), u, v))
                    continue
                a = self.xor_def(u, v)
                steps += 1
                aff = sorted(idxs)
                del occ[(u, v)]
                for idx in aff:
                    s = xors[idx][0]
                    if u not in s or v not in s:
                        continue
                    s.remove(u)
                    s.remove(v)
                    for w in sorted(s):
                        for t in (u, v):
                            kt = (t, w) if t < w else (w, t)
                            if kt in occ:
                                occ[kt].discard(idx)
                        ka = (w, a) if w < a else (a, w)
                        occ[ka].add(idx)
                        if len(occ[ka]) >= 2:
                            heapq.heappush(heap, (-len(occ[ka]), ka[0], ka[1]))
                    s.add(a)
        emitted = set()
        for s, rhs in xors:
            key = (frozenset(s), rhs)
            if key in emitted:
                continue
            emitted.add(key)
            vs = sorted(s)
            while len(vs) > 4:
                nxt: set[int] = set()
                for i in range(0, len(vs) - 1, 2):
                    nxt ^= {self.xor_def(vs[i], vs[i + 1])}
                if len(vs) & 1:
                    nxt ^= {vs[-1]}
                vs = sorted(nxt)
            if not vs:
                if rhs:
                    u = self.new_var()
                    self.emit([u])
                    self.emit([-u])
            else:
                self.small_xor(vs, rhs)


def _emit_sinz(cnf: _CNF, lits: list[int], cap: int, enforce_ub: bool = True, need_last: bool = False) -> list[int]:
    prev = [lits[0]]
    for i in range(1, len(lits)):
        if enforce_ub and i >= cap:
            cnf.emit([-lits[i], -prev[cap - 1]])
        if i == len(lits) - 1 and not need_last:
            break
        w = min(i + 1, cap)
        cur = [cnf.new_var() for _ in range(w)]
        cnf.emit([-lits[i], cur[0]])
        cnf.emit([-prev[0], cur[0]])
        for j in range(1, w):
            cnf.emit([-lits[i], -prev[j - 1], cur[j]])
            if j < len(prev):
                cnf.emit([-prev[j], cur[j]])
        prev = cur
    return prev


def _emit_guided_tot(cnf: _CNF, groups: list[tuple[list[list[int]], int]], rem: list[list[int]], W: int) -> list[int]:
    def merge(L: list[int], R: list[int], is_root: bool) -> list[int]:
        a, b = len(L), len(R)
        out_len = 0 if is_root else min(a + b, W)
        O = [cnf.new_var() for _ in range(out_len)]
        for k in range(1, out_len):
            cnf.emit([-O[k], O[k - 1]])
        if not is_root:
            for i in range(a):
                cnf.emit([-L[i], O[i]])
            for j in range(b):
                cnf.emit([-R[j], O[j]])
        for i in range(1, a + 1):
            for j in range(1, min(b, W + 1 - i) + 1):
                s = i + j
                if s == W + 1:
                    cnf.emit([-L[i - 1], -R[j - 1]])
                elif not is_root:
                    cnf.emit([-L[i - 1], -R[j - 1], O[s - 1]])
        return O

    def tree(leaves: list[list[int]], is_root: bool) -> list[int]:
        if len(leaves) == 1:
            return leaves[0]
        mid = len(leaves) // 2
        return merge(tree(leaves[:mid], False), tree(leaves[mid:], False), is_root)

    if not groups or (len(groups) == 1 and not rem):
        tree(rem if not groups else groups[0][0], True)
        return []
    heap, o_reqs = [], []
    for seq, (gl, mw) in enumerate(groups):
        vec = tree(gl, False)
        o_reqs.append(vec[mw - 1])
        heapq.heappush(heap, (len(vec), seq, vec))
    seq = len(heap)
    while len(heap) > 1:
        _, _, L = heapq.heappop(heap)
        _, _, R = heapq.heappop(heap)
        is_root = (not rem) and (len(heap) == 0)
        O = merge(L, R, is_root)
        if not is_root:
            heapq.heappush(heap, (len(O), seq, O))
            seq += 1
    if rem:
        merge(heap[0][2], tree(rem, False), True)
    return o_reqs


def _emit_down_tot(cnf: _CNF, leaves: list[list[int]], K: int) -> None:
    def merge(L: list[int], R: list[int], is_root: bool) -> list[int]:
        a, b = len(L), len(R)
        if is_root:
            for i in range(a + 1):
                j = K - 1 - i
                if 0 <= j <= b:
                    cnf.emit(([L[i]] if i < a else []) + ([R[j]] if j < b else []))
            return []
        out_len = min(a + b, K)
        O = [cnf.new_var() for _ in range(out_len)]
        for i in range(a + 1):
            for j in range(b + 1):
                s = i + j + 1
                if s <= out_len:
                    cnf.emit([-O[s - 1]] + ([L[i]] if i < a else []) + ([R[j]] if j < b else []))
        for k in range(1, out_len):
            cnf.emit([-O[k], O[k - 1]])
        return O

    def tree(sub: list[list[int]], is_root: bool) -> list[int]:
        if len(sub) == 1:
            return sub[0][:K]
        mid = len(sub) // 2
        return merge(tree(sub[:mid], False), tree(sub[mid:], False), is_root)

    tree(leaves, True)


def _col_sigs(rows: list[int], n: int) -> list[int]:
    sigs = [0] * n
    for idx, row in enumerate(rows):
        bit = 1 << idx
        for q in _bits(row):
            sigs[q] |= bit
    return sigs


def _prep_side(g_p: list[int], g_d: list[int], h_chk_s: list[int], h_stb_s: list[int], logs: list[int], n: int, W: int, unelim: bool = False):
    deg = [0] * n
    for m in h_stb_s:
        if _pop(m) <= 6:
            for q in _bits(m):
                deg[q] += 1
    rank = [0] * n
    for pos, q in enumerate(sorted(range(n), key=lambda q: (-deg[q], q))):
        rank[q] = pos
    cp, cd = _col_sigs(g_p, n), _col_sigs(g_d, n)
    zmask = 0
    d_grp: dict[int, list[int]] = {}
    p_grp: dict[int, list[int]] = {}
    for q in range(n):
        if cp[q] == 0 or cd[q] == 0:
            zmask |= 1 << q
        if cd[q]:
            d_grp.setdefault(cd[q], []).append(q)
        if cp[q]:
            p_grp.setdefault(cp[q], []).append(q)
    for qs in d_grp.values():
        if len(qs) > 1:
            keep = max(qs, key=lambda q: rank[q])
            for q in qs:
                if q != keep:
                    zmask |= 1 << q
    p_masks = []
    for qs in p_grp.values():
        cm = 0
        for q in qs:
            cm |= 1 << q
        if len(qs) > W:
            zmask |= cm
        else:
            p_masks.append(cm)
    changed = True
    while changed:
        changed = False
        for cm in p_masks:
            if (cm & zmask) and (cm & ~zmask):
                zmask |= cm
                changed = True
        for row in h_chk_s:
            rem = row & ~zmask
            if rem and (rem & (rem - 1)) == 0:
                zmask |= rem
                changed = True
    classes, forced = [], []
    for sig in sorted(p_grp, key=lambda s: p_grp[s][0]):
        qs = p_grp[sig]
        is_dead = any((zmask >> q) & 1 for q in qs)
        if not is_dead or unelim:
            classes.append(qs)
            forced.append(is_dead)
    q_to_ci = [-1] * n
    for ci, qs in enumerate(classes):
        for q in qs:
            q_to_ci[q] = ci
    dead_side = True
    for lm in logs:
        cm = 0
        for q in _bits(lm):
            ci = q_to_ci[q]
            if ci >= 0 and not forced[ci]:
                cm ^= 1 << ci
        if cm:
            dead_side = False
            break
    return rank, classes, forced, dead_side


def _emit_coset_min(cnf: _CNF, stab_masks: list[int], stab_short: list[int], q_to_var: list[int], rank: list[int], W: int) -> None:
    w_lim = min(8, 2 * W)
    base = sorted({m for m in stab_masks + stab_short if 3 <= _pop(m) <= w_lim}, key=lambda x: (_pop(x), x))
    seen, low, extra = set(base), [m for m in base if _pop(m) <= 6][:120], []
    for i in range(len(low)):
        mi = low[i]
        for j in range(i + 1, len(low)):
            if mi & low[j]:
                c = mi ^ low[j]
                if 3 <= _pop(c) <= min(6, w_lim) and c not in seen:
                    seen.add(c)
                    extra.append(c)
    extra.sort(key=lambda x: (_pop(x), x))
    sinz_bud = 64
    for h in base + extra[:180]:
        qs = sorted(_bits(h), key=lambda q: rank[q])
        w, m = len(qs), len(qs) // 2
        if w & 1:
            if W <= m:
                continue
            lits = [q_to_var[q] for q in qs if q_to_var[q]]
            if len(lits) <= m:
                continue
            if w <= 5:
                for comb in combinations(lits, m + 1):
                    cnf.emit([-v for v in comb])
            elif sinz_bud > 0:
                sinz_bud -= 1
                _emit_sinz(cnf, lits, m)
        else:
            v0 = q_to_var[qs[0]]
            rest = [q_to_var[q] for q in qs[1:] if q_to_var[q]]
            if w == 4:
                if v0 and W >= 2:
                    for u in rest:
                        cnf.emit([-v0, -u])
                if W >= 3 and len(rest) >= 3:
                    cnf.emit([-u for u in rest])
            elif w == 6:
                if v0 and W >= 3 and len(rest) >= 2:
                    for a, b in combinations(rest, 2):
                        cnf.emit([-v0, -a, -b])
                if W >= 4 and len(rest) >= 4:
                    for comb in combinations(rest, 4):
                        cnf.emit([-u for u in comb])
            elif w == 8 and sinz_bud > 0:
                sub1 = W >= 5 and len(rest) > 4
                sub2 = bool(v0) and W >= 4 and len(rest) >= 3
                if sub1 or sub2:
                    sinz_bud -= 1
                    last = _emit_sinz(cnf, rest, 4 if sub1 else 3, sub1, sub2)
                    if sub2:
                        cnf.emit([-v0, -last[2]])


def _encode_side(cnf: _CNF, prep, chk_orig: list[int], chk_short: list[int], stb_orig: list[int], stb_short: list[int], logs: list[int], n: int, W: int, sel_lit, unelim: bool):
    rank, classes, forced, _ = prep
    nc = len(classes)
    cls_w = [len(qs) for qs in classes]
    q_to_ci = [-1] * n
    for ci, qs in enumerate(classes):
        for q in qs:
            q_to_ci[q] = ci
    adj: list[set[int]] = [set() for _ in range(nc)]
    for m in set(chk_short) | set(stb_short) | {x for x in chk_orig if _pop(x) <= 8}:
        cis = {q_to_ci[q] for q in _bits(m) if q_to_ci[q] >= 0}
        if 2 <= len(cis) <= 8:
            for a in cis:
                adj[a].update(cis)
                adj[a].discard(a)
    order, seen_o, dq = [], [False] * nc, deque()
    for lm in logs:
        for q in _bits(lm):
            ci = q_to_ci[q]
            if ci >= 0 and not seen_o[ci]:
                seen_o[ci] = True
                dq.append(ci)
    for start in range(nc):
        while dq:
            u = dq.popleft()
            order.append(u)
            for nb in sorted(adj[u]):
                if not seen_o[nb]:
                    seen_o[nb] = True
                    dq.append(nb)
        if not seen_o[start]:
            seen_o[start] = True
            dq.append(start)
    ci_to_var, q_to_var, vmap, active_order = [0] * nc, [0] * n, [], []
    for ci in order:
        v = cnf.new_var()
        ci_to_var[ci] = v
        for q in classes[ci]:
            q_to_var[q] = v
            vmap.append([q, v])
        if forced[ci]:
            cnf.emit([-v])
        else:
            if sel_lit is not None:
                cnf.emit([sel_lit, -v])
            active_order.append(ci)

    def to_cmask(mask: int) -> int:
        cm = 0
        for q in _bits(mask):
            ci = q_to_ci[q]
            if ci >= 0:
                cm ^= 1 << ci
        return cm

    chk_cm = [m for m in (to_cmask(x) for x in set(chk_short) | {x for x in chk_orig if _pop(x) <= 6}) if m]
    log_cm = [m for m in (to_cmask(x) for x in logs) if m]
    if not unelim:
        chk_cbasis = _shorten_basis(chk_cm)
        chk_csparse = sorted(set(chk_cbasis) | {m for m in chk_cm if _pop(m) <= 6}, key=lambda x: (_pop(x), x))
        L_best, disj_all, extra_all, dead_j = _collect_coset_reps(log_cm, chk_cbasis, chk_csparse, cls_w, nc, W)
    else:
        L_best, disj_all, extra_all, dead_j = log_cm, [[m] for m in log_cm], [[] for _ in log_cm], [False] * len(log_cm)

    xors = [({ci_to_var[ci] for ci in _bits(m)}, 0) for m in chk_cm]
    g_prefixes: list[list[int]] = []
    if len(L_best) == 1:
        s = {ci_to_var[ci] for ci in _bits(L_best[0])}
        if sel_lit is None:
            xors.append((s, 1))
            g_prefixes.append([])
        else:
            xors.append((s | {abs(sel_lit)}, 0 if sel_lit > 0 else 1))
            g_prefixes.append([-sel_lit])
    else:
        p_vars, union_s = [], set()
        for j, m in enumerate(L_best):
            s = {ci_to_var[ci] for ci in _bits(m)}
            union_s.update(s)
            if len(s) == 1:
                p = next(iter(s))
            else:
                p = cnf.new_var()
                xors.append((s | {p}, 0))
            p_vars.append(p)
            g_prefixes.append([-p])
            if dead_j[j]:
                cnf.emit([-p])
        cnf.emit(([-sel_lit] if sel_lit is not None else []) + p_vars)
        if 2 <= len(union_s) <= 32:
            cnf.emit(([-sel_lit] if sel_lit is not None else []) + sorted(union_s))
    cnf.emit_xors(xors)

    total_w = sum(cls_w[ci] for ci in active_order)
    handled_j = -1
    if total_w > W:
        if not unelim and W <= total_w // 2:
            jb = max(range(len(disj_all)), key=lambda j: (0 if dead_j[j] else sum(min(cls_w[c] for c in _bits(r)) for r in disj_all[j]), len(disj_all[j]), -sum(_pop(r) for r in disj_all[j]), -j))
            if not dead_j[jb]:
                dlist = disj_all[jb]
                cov = set()
                groups = []
                for r in dlist:
                    qs = _bits(r)
                    cov.update(qs)
                    groups.append(([[ci_to_var[c]] * cls_w[c] for c in qs], min(cls_w[c] for c in qs)))
                rem = [[ci_to_var[c]] * cls_w[c] for c in active_order if c not in cov]
                o_reqs = _emit_guided_tot(cnf, groups, rem, W)
                if o_reqs:
                    for o in o_reqs:
                        cnf.emit(g_prefixes[jb] + [o])
                    handled_j = jb
            else:
                _emit_guided_tot(cnf, [], [[ci_to_var[c]] * cls_w[c] for c in active_order], W)
        elif W > total_w // 2:
            _emit_down_tot(cnf, [[-ci_to_var[c]] * cls_w[c] for c in active_order], total_w - W)
        else:
            _emit_guided_tot(cnf, [], [[ci_to_var[c]] * cls_w[c] for c in active_order], W)

    if not unelim:
        for j, dlist in enumerate(disj_all):
            if dead_j[j]:
                continue
            gp = g_prefixes[j]
            if total_w > W and j != handled_j:
                disj_w = sum(min(cls_w[c] for c in _bits(r)) for r in dlist)
                if disj_w > W:
                    bs, acc = [], 0
                    for r in dlist:
                        qs = _bits(r)
                        b = cnf.new_var()
                        bs.append(b)
                        for c in qs:
                            cnf.emit([-ci_to_var[c], b])
                        cnf.emit(gp + [b])
                        acc += min(cls_w[c] for c in qs)
                        if acc > W:
                            break
                    cnf.emit([-b for b in bs])
                elif disj_w == W:
                    cov = set()
                    for r in dlist:
                        qs = _bits(r)
                        dt = min(cls_w[c] for c in qs)
                        cov.update(qs)
                        for c in qs:
                            if cls_w[c] > dt:
                                cnf.emit(gp + [-ci_to_var[c]])
                        if 2 <= len(qs) <= 10:
                            for u, v in combinations(qs, 2):
                                cnf.emit(gp + [-ci_to_var[u], -ci_to_var[v]])
                    for c in active_order:
                        if c not in cov:
                            cnf.emit(gp + [-ci_to_var[c]])
            for r in dlist:
                if 1 <= _pop(r) <= 24:
                    cnf.emit(gp + [ci_to_var[c] for c in _bits(r)])
            for r in extra_all[j]:
                if 1 <= _pop(r) <= 16:
                    cnf.emit(gp + [ci_to_var[c] for c in _bits(r)])
        _emit_coset_min(cnf, stb_orig, stb_short, q_to_var, rank, W)
    return vmap


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n, W, k_in = int(instance.get("n", 0)), int(instance.get("max_weight", 0)), int(instance.get("k", 0))
    if n <= 0 or W <= 0 or k_in <= 0:
        return 1, [[1], [-1]], {"unsat": True}
    W = min(W, n)
    hx_orig = sorted({sum(1 << q for q in row) for row in instance["HX"] if row})
    hz_orig = sorted({sum(1 << q for q in row) for row in instance["HZ"] if row})
    rref_x, rref_z = _rref(hx_orig), _rref(hz_orig)
    k = n - len(rref_x) - len(rref_z)
    if k <= 0:
        return 1, [[1], [-1]], {"unsat": True}
    exact_dual = rref_x == rref_z
    single_mode = exact_dual or _check_dual_sym(rref_x, rref_z, n)
    hx_short = _shorten_basis(hx_orig)
    hz_short = hx_short if exact_dual else _shorten_basis(hz_orig)
    lz = _sparse_logicals(hx_orig, hz_orig, hz_short, rref_z, n, k)
    lx = lz if exact_dual else _sparse_logicals(hz_orig, hx_orig, hx_short, rref_x, n, k)
    g_x, g_z = list(rref_x.values()) + lx, list(rref_z.values()) + lz
    px = _prep_side(g_x, g_z, hz_short, hx_short, lz, n, W)
    unelim = False
    if single_mode:
        if px[3]:
            px, unelim = _prep_side(g_x, g_z, hz_short, hx_short, lz, n, W, True), True
        use_x, use_z, pz = True, False, None
    else:
        pz = _prep_side(g_z, g_x, hx_short, hz_short, lx, n, W)
        if px[3] and pz[3]:
            px = _prep_side(g_x, g_z, hz_short, hx_short, lz, n, W, True)
            pz = _prep_side(g_z, g_x, hx_short, hz_short, lx, n, W, True)
            use_x, use_z, unelim = True, True, True
        else:
            use_x, use_z = not px[3], not pz[3]
    cnf = _CNF()
    sel = cnf.new_var() if (use_x and use_z) else None
    xm = _encode_side(cnf, px, hz_orig, hz_short, hx_orig, hx_short, lz, n, W, sel, unelim) if use_x else []
    zm = _encode_side(cnf, pz, hx_orig, hx_short, hz_orig, hz_short, lx, n, W, -sel if sel else None, unelim) if use_z else []
    return cnf.nvars, cnf.clauses, {"sel": sel, "typ": None if sel else ("X" if use_x else "Z"), "xm": xm, "zm": zm}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    if meta.get("unsat"):
        return {"type": "X", "support": []}
    pos = {lit for lit in model_lits if lit > 0}
    sel = meta.get("sel")
    typ = ("X" if sel in pos else "Z") if sel is not None else meta["typ"]
    vmap = meta["xm"] if typ == "X" else meta["zm"]
    return {"type": typ, "support": sorted(q for q, v in vmap if v in pos)}
