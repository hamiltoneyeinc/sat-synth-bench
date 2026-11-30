import heapq
from collections import defaultdict, deque
from itertools import combinations

_pop = int.bit_count if hasattr(int, "bit_count") else (lambda x: bin(x).count("1"))


def _bits(m: int) -> list[int]:
    out = []
    while m:
        lsb = m & -m
        out.append(lsb.bit_length() - 1)
        m ^= lsb
    return out


def _rref(masks: list[int]) -> list[int]:
    basis: dict[int, int] = {}
    for m in masks:
        while m:
            p = m.bit_length() - 1
            if p in basis:
                m ^= basis[p]
            else:
                for q, row in basis.items():
                    if q < p and ((m >> q) & 1):
                        m ^= row
                for q in basis:
                    if q > p and ((basis[q] >> p) & 1):
                        basis[q] ^= m
                basis[p] = m
                break
    return [basis[p] for p in sorted(basis, reverse=True)]


def _nullspace(rref_rows: list[int], n: int) -> list[int]:
    pivots = {r.bit_length() - 1: r for r in rref_rows}
    ker = []
    for f in range(n):
        if f in pivots:
            continue
        v = 1 << f
        for p, row in pivots.items():
            if (row >> f) & 1:
                v |= 1 << p
        ker.append(v)
    return ker


def _quotient_basis(ker_basis: list[int], sub_rref: list[int]) -> list[int]:
    eb = {r.bit_length() - 1: r for r in sub_rref}
    out = []
    for v in ker_basis:
        tmp = v
        while tmp:
            p = tmp.bit_length() - 1
            if p in eb:
                tmp ^= eb[p]
            else:
                eb[p] = tmp
                out.append(tmp)
                break
    return out


def _reduce_checks(orig_masks: list[int], rref_rows: list[int]) -> tuple[list[int], list[int]]:
    eb: dict[int, int] = {}
    orig_basis = []
    for m in sorted(orig_masks, key=lambda x: (_pop(x), x)):
        tmp = m
        while tmp:
            p = tmp.bit_length() - 1
            if p in eb:
                tmp ^= eb[p]
            else:
                eb[p] = tmp
                orig_basis.append(m)
                break
    w_orig = sum(_pop(m) for m in orig_basis)
    w_rref = sum(_pop(m) for m in rref_rows)
    basis = orig_basis if w_orig <= w_rref else list(rref_rows)
    for _ in range(5):
        improved = False
        for i in range(len(basis)):
            bi = basis[i]
            wi = _pop(bi)
            if wi <= 2:
                continue
            for j in range(len(basis)):
                if i == j:
                    continue
                cand = bi ^ basis[j]
                wc = _pop(cand)
                if wc < wi:
                    bi, wi, improved = cand, wc, True
            basis[i] = bi
        if not improved:
            break
    bset = set(basis)
    extra = [m for m in sorted(orig_masks, key=lambda x: (_pop(x), x)) if m not in bset and _pop(m) <= 6]
    return basis, basis + extra[: min(len(basis), 32)]


def _reduce_logicals(L: list[int], checks: list[int]) -> list[int]:
    L = list(L)
    for _ in range(4):
        improved = False
        for i in range(len(L)):
            li = L[i]
            wi = _pop(li)
            if wi <= 1:
                continue
            for h in checks:
                cand = li ^ h
                wc = _pop(cand)
                if wc < wi:
                    li, wi, improved = cand, wc, True
            for j in range(len(L)):
                if i == j:
                    continue
                cand = li ^ L[j]
                wc = _pop(cand)
                if wc < wi:
                    li, wi, improved = cand, wc, True
            L[i] = li
        if not improved:
            break
    return L


def _find_coset_rep(target: int, basis_S: list[int], avoid_cols: list[int], S_sparse: list[int]) -> int:
    cur = target
    rows = list(basis_S)
    cleared = 0
    for c in avoid_cols:
        bit = 1 << c
        piv_idx, piv_w = -1, 10**9
        for idx, r in enumerate(rows):
            if r & bit:
                w = _pop(r)
                if w < piv_w:
                    piv_w, piv_idx = w, idx
        if piv_idx == -1:
            continue
        piv = rows.pop(piv_idx)
        if cur & bit:
            cur ^= piv
        for idx in range(len(rows)):
            if rows[idx] & bit:
                rows[idx] ^= piv
        cleared |= bit
    reducers = [r for r in S_sparse if (r & cleared) == 0] + rows
    for _ in range(3):
        improved = False
        wc = _pop(cur)
        for r in reducers:
            cand = cur ^ r
            w2 = _pop(cand)
            if w2 < wc:
                cur, wc, improved = cand, w2, True
        if not improved:
            break
    return cur


def _collect_coset_reps(
    L: list[int], basis_S: list[int], S_sparse: list[int], n: int, W: int
) -> tuple[list[int], list[list[int]], list[list[int]]]:
    k = len(L)
    L_best = list(L)
    disjoint_all: list[list[int]] = []
    extra_all: list[list[int]] = []
    max_extra = min(12, max(4, 48 // max(1, k)))
    call_budget = 140
    for j, target in enumerate(L):
        disjoint = [target]
        used_mask = target
        seen = {target}
        while len(disjoint) <= W and call_budget > 0 and basis_S:
            call_budget -= 1
            rep = _find_coset_rep(target, basis_S, _bits(used_mask), S_sparse)
            if (rep & used_mask) != 0:
                break
            disjoint.append(rep)
            seen.add(rep)
            used_mask |= rep
            if _pop(rep) < _pop(L_best[j]):
                L_best[j] = rep
        extra = []
        if len(disjoint) <= W and basis_S and call_budget > 0:
            usage = [0] * n
            for r in disjoint:
                for q in _bits(r):
                    usage[q] += 1
            for _ in range(max_extra):
                if call_budget <= 0:
                    break
                call_budget -= 1
                avoid = [q for q in range(n) if usage[q] > 0]
                avoid.sort(key=lambda q: (-usage[q], q))
                rep = _find_coset_rep(L_best[j], basis_S, avoid, S_sparse)
                if rep in seen:
                    break
                seen.add(rep)
                extra.append(rep)
                if _pop(rep) < _pop(L_best[j]):
                    L_best[j] = rep
                for q in _bits(rep):
                    usage[q] += 1
        disjoint_all.append(disjoint)
        extra_all.append(extra)
    return L_best, disjoint_all, extra_all


def _check_dual_sym(hx_rref: list[int], hz_rref: list[int], n: int) -> bool:
    if len(hx_rref) != len(hz_rref):
        return False
    if hx_rref == hz_rref:
        return True
    perms = [[n - 1 - i for i in range(n)]]
    if n % 2 == 0:
        h = n // 2
        perms.append([(i + h) % n for i in range(n)])
        perms.append([h - 1 - i for i in range(h)] + [n - 1 - i for i in range(h)])
        perms.append([n - 1 - ((i + h) % n) for i in range(n)])
    for perm in perms:
        px = []
        for m in hx_rref:
            nm = 0
            for q in _bits(m):
                nm |= 1 << perm[q]
            px.append(nm)
        if _rref(px) == hz_rref:
            pz = []
            for m in hz_rref:
                nm = 0
                for q in _bits(m):
                    nm |= 1 << perm[q]
                pz.append(nm)
            if _rref(pz) == hx_rref:
                return True
    return False


def _bfs_order(n: int, checks: list[int]) -> list[int]:
    adj: list[set[int]] = [set() for _ in range(n)]
    for m in checks:
        qs = _bits(m)
        if len(qs) <= 16:
            for i in range(len(qs)):
                u = qs[i]
                for j in range(i + 1, len(qs)):
                    v = qs[j]
                    adj[u].add(v)
                    adj[v].add(u)
    seen = [False] * n
    order = []
    for start in range(n):
        if seen[start]:
            continue
        seen[start] = True
        dq = deque([start])
        while dq:
            u = dq.popleft()
            order.append(u)
            for v in sorted(adj[u]):
                if not seen[v]:
                    seen[v] = True
                    dq.append(v)
    return order


class _CNF:
    def __init__(self, nvars: int):
        self.nvars = nvars
        self.clauses: list[list[int]] = []
        self.pair_var: dict[tuple[int, int], int] = {}

    def new_var(self) -> int:
        self.nvars += 1
        return self.nvars

    def emit(self, cl: list[int]) -> None:
        out = []
        seen = set()
        for lit in cl:
            if -lit in seen:
                return
            if lit not in seen:
                seen.add(lit)
                out.append(lit)
        if out:
            self.clauses.append(out)

    def xor_def(self, u: int, v: int) -> int:
        key = (u, v) if u < v else (v, u)
        if key in self.pair_var:
            return self.pair_var[key]
        a = self.new_var()
        self.pair_var[key] = a
        self.clauses.extend([[-a, u, v], [a, -u, v], [a, u, -v], [-a, -u, -v]])
        return a

    def xor_var(self, vs: list[int]) -> int:
        cur = list(vs)
        while len(cur) > 1:
            nxt = [self.xor_def(cur[i], cur[i + 1]) for i in range(0, len(cur) - 1, 2)]
            if len(cur) % 2:
                nxt.append(cur[-1])
            cur = nxt
        return cur[0]

    def emit_xor_check(self, vs: list[int], parity: int, guard: list[int]) -> None:
        cur = list(vs)
        while len(cur) > 3:
            nxt = [self.xor_def(cur[i], cur[i + 1]) for i in range(0, len(cur) - 1, 2)]
            if len(cur) % 2:
                nxt.append(cur[-1])
            cur = nxt
        if len(cur) == 1:
            u = cur[0]
            self.emit(guard + ([u] if parity else [-u]))
        elif len(cur) == 2:
            u, v = cur
            if parity == 0:
                self.emit(guard + [-u, v])
                self.emit(guard + [u, -v])
            else:
                self.emit(guard + [u, v])
                self.emit(guard + [-u, -v])
        else:
            u, v, w = cur
            if parity == 0:
                self.emit(guard + [-u, v, w])
                self.emit(guard + [u, -v, w])
                self.emit(guard + [u, v, -w])
                self.emit(guard + [-u, -v, -w])
            else:
                self.emit(guard + [u, v, w])
                self.emit(guard + [-u, -v, w])
                self.emit(guard + [-u, v, -w])
                self.emit(guard + [u, -v, -w])


def _cse_xors(xors: list[set[int]], cnf: _CNF) -> None:
    if sum(len(s) * len(s) for s in xors) > 250000:
        return
    occ: dict[tuple[int, int], set[int]] = defaultdict(set)
    for idx, s in enumerate(xors):
        if len(s) < 3:
            continue
        sv = sorted(s)
        for i in range(len(sv)):
            u = sv[i]
            for j in range(i + 1, len(sv)):
                occ[(u, sv[j])].add(idx)
    heap = [(-len(idxs), u, v) for (u, v), idxs in occ.items() if len(idxs) >= 2]
    heapq.heapify(heap)
    steps = 0
    while heap and steps < 600:
        neg_c, u, v = heapq.heappop(heap)
        idxs = occ.get((u, v))
        if not idxs or len(idxs) < 2:
            continue
        if -len(idxs) != neg_c:
            heapq.heappush(heap, (-len(idxs), u, v))
            continue
        a = cnf.xor_def(u, v)
        steps += 1
        affected = sorted(idxs)
        del occ[(u, v)]
        for idx in affected:
            s = xors[idx]
            if u not in s or v not in s:
                continue
            s.remove(u)
            s.remove(v)
            for w in sorted(s):
                ku = (u, w) if u < w else (w, u)
                kv = (v, w) if v < w else (w, v)
                if ku in occ:
                    occ[ku].discard(idx)
                if kv in occ:
                    occ[kv].discard(idx)
                ka = (w, a) if w < a else (a, w)
                occ[ka].add(idx)
                if len(occ[ka]) >= 2:
                    heapq.heappush(heap, (-len(occ[ka]), ka[0], ka[1]))
            s.add(a)


def _low_weight_stabs(basis: list[int], checks: list[int]) -> set[int]:
    stabs = {m for m in checks if 1 <= _pop(m) <= 6}
    extra = 0
    for i in range(len(basis)):
        if extra >= 48:
            break
        bi = basis[i]
        for j in range(i + 1, len(basis)):
            cand = bi ^ basis[j]
            if cand and _pop(cand) <= 4 and cand not in stabs:
                stabs.add(cand)
                extra += 1
                if extra >= 48:
                    break
    return stabs


def _emit_stab_sym(cnf: _CNF, stabs: list[int], W: int, guard: list[int]) -> None:
    for m in stabs:
        qs = [q + 1 for q in _bits(m)]
        w = len(qs)
        if w <= 2:
            cnf.emit(guard + [-qs[0]])
        elif w == 3 and W >= 2:
            for u, v in combinations(qs, 2):
                cnf.emit(guard + [-u, -v])
        elif w == 4 and W >= 2:
            i0, rest = qs[0], qs[1:]
            for u in rest:
                cnf.emit(guard + [-i0, -u])
            if W >= 3:
                cnf.emit(guard + [-u for u in rest])
        elif w == 5 and W >= 3:
            for sub in combinations(qs, 3):
                cnf.emit(guard + [-u for u in sub])
        elif w == 6 and W >= 3:
            i0, rest = qs[0], qs[1:]
            for u, v in combinations(rest, 2):
                cnf.emit(guard + [-i0, -u, -v])
            if W >= 4:
                for sub in combinations(rest, 4):
                    cnf.emit(guard + [-u for u in sub])


def _build_upward_totalizer(cnf: _CNF, groups: list[list[int]], rem: list[int], W: int) -> list[int]:
    def merge(L: list[int], R: list[int], is_root: bool) -> list[int]:
        a, b = len(L), len(R)
        if is_root:
            for i in range(1, a + 1):
                j = W + 1 - i
                if 1 <= j <= b:
                    cnf.emit([-L[i - 1], -R[j - 1]])
            return []
        out_len = min(a + b, W)
        O = [cnf.new_var() for _ in range(out_len)]
        for i in range(a):
            cnf.emit([-L[i], O[i]])
        for j in range(b):
            cnf.emit([-R[j], O[j]])
        for i in range(1, a + 1):
            for j in range(1, b + 1):
                s = i + j
                if s <= W:
                    cnf.emit([-L[i - 1], -R[j - 1], O[s - 1]])
                elif s == W + 1:
                    cnf.emit([-L[i - 1], -R[j - 1]])
        for k in range(1, out_len):
            cnf.emit([-O[k], O[k - 1]])
        return O

    def tree(lits: list[int], is_root: bool) -> list[int]:
        if len(lits) == 1:
            return list(lits)
        mid = len(lits) // 2
        return merge(tree(lits[:mid], False), tree(lits[mid:], False), is_root)

    if not groups or (len(groups) == 1 and not rem):
        tree([q + 1 for q in (rem if not groups else groups[0])], True)
        return []
    top: list[tuple[int, int, list[int]]] = []
    o1s = []
    for g in groups:
        vec = tree([q + 1 for q in g], False)
        o1s.append(vec[0])
        heapq.heappush(top, (len(vec), len(top), vec))
    if rem:
        vec = tree([q + 1 for q in rem], False)
        heapq.heappush(top, (len(vec), len(top), vec))
    seq = len(top)
    while len(top) > 1:
        _, _, L = heapq.heappop(top)
        _, _, R = heapq.heappop(top)
        is_root = len(top) == 0
        O = merge(L, R, is_root)
        if not is_root:
            heapq.heappush(top, (len(O), seq, O))
            seq += 1
    return o1s


def _build_downward_totalizer(cnf: _CNF, lits: list[int], K: int) -> None:
    def merge(L: list[int], R: list[int], is_root: bool) -> list[int]:
        a, b = len(L), len(R)
        if is_root:
            for i in range(a + 1):
                j = K - 1 - i
                if 0 <= j <= b:
                    cl = ([L[i]] if i < a else []) + ([R[j]] if j < b else [])
                    cnf.emit(cl)
            return []
        out_len = min(a + b, K)
        O = [cnf.new_var() for _ in range(out_len)]
        for i in range(a + 1):
            for j in range(b + 1):
                s = i + j + 1
                if s <= out_len:
                    cl = [-O[s - 1]] + ([L[i]] if i < a else []) + ([R[j]] if j < b else [])
                    cnf.emit(cl)
        for k in range(1, out_len):
            cnf.emit([-O[k], O[k - 1]])
        return O

    def tree(sub: list[int], is_root: bool) -> list[int]:
        if len(sub) == 1:
            return list(sub)
        mid = len(sub) // 2
        return merge(tree(sub[:mid], False), tree(sub[mid:], False), is_root)

    tree(lits, True)


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = int(instance["n"])
    W = int(instance["max_weight"])
    k_in = int(instance["k"])
    meta_unsat = {"n": n, "selector": None, "single_type": "X"}
    if n <= 0 or W <= 0 or k_in <= 0:
        return 1, [[1], [-1]], meta_unsat

    def to_masks(rows: list[list[int]]) -> list[int]:
        seen = set()
        out = []
        for row in rows:
            m = 0
            for q in row:
                m ^= 1 << q
            if m and m not in seen:
                seen.add(m)
                out.append(m)
        return out

    hx_orig, hz_orig = to_masks(instance["HX"]), to_masks(instance["HZ"])
    hx_rref, hz_rref = _rref(hx_orig), _rref(hz_orig)
    actual_k = n - len(hx_rref) - len(hz_rref)
    if actual_k <= 0:
        return 1, [[1], [-1]], meta_unsat

    single_mode = _check_dual_sym(hx_rref, hz_rref, n)
    hx_basis, hx_checks = _reduce_checks(hx_orig, hx_rref)
    hz_basis, hz_checks = _reduce_checks(hz_orig, hz_rref)

    modes_data = {}
    lz_init = _reduce_logicals(_quotient_basis(_nullspace(hx_rref, n), hz_rref), hz_checks)
    lz_best, lz_disj, lz_extra = _collect_coset_reps(lz_init, hz_basis, hz_checks, n, W)
    modes_data["X"] = (lz_best, lz_disj, lz_extra)
    if not single_mode:
        lx_init = _reduce_logicals(_quotient_basis(_nullspace(hz_rref, n), hx_rref), hx_checks)
        lx_best, lx_disj, lx_extra = _collect_coset_reps(lx_init, hx_basis, hx_checks, n, W)
        modes_data["Z"] = (lx_best, lx_disj, lx_extra)

    cnf = _CNF(n)
    sel = None if single_mode else cnf.new_var()
    m_guard = {"X": [] if single_mode else [sel], "Z": [-sel] if not single_mode else []}

    xor_sets: list[set[int]] = []
    xor_meta: list[tuple[str, str, int]] = []
    if single_mode:
        for m in hz_checks:
            xor_sets.append({q + 1 for q in _bits(m)})
            xor_meta.append(("par", "C", 0))
    else:
        hx_set, hz_set = set(hx_checks), set(hz_checks)
        for m in sorted(hx_set & hz_set):
            xor_sets.append({q + 1 for q in _bits(m)})
            xor_meta.append(("par", "C", 0))
        for m in hz_checks:
            if m not in hx_set:
                xor_sets.append({q + 1 for q in _bits(m)})
                xor_meta.append(("par", "X", 0))
        for m in hx_checks:
            if m not in hz_set:
                xor_sets.append({q + 1 for q in _bits(m)})
                xor_meta.append(("par", "Z", 0))

    for mode, (L_best, _, _) in modes_data.items():
        for j, m in enumerate(L_best):
            xor_sets.append({q + 1 for q in _bits(m)})
            xor_meta.append(("log", mode, j))

    _cse_xors(xor_sets, cnf)

    p_guard: dict[str, list[list[int]]] = {m: [[] for _ in range(actual_k)] for m in modes_data}
    p_vars: dict[str, list[int]] = {m: [0] * actual_k for m in modes_data}
    for s, (kind, tag, j) in zip(xor_sets, xor_meta):
        vs = sorted(s)
        if kind == "par":
            g = [] if tag == "C" else m_guard[tag]
            cnf.emit_xor_check(vs, 0, g)
        elif actual_k == 1:
            cnf.emit_xor_check(vs, 1, m_guard[tag])
        else:
            pv = cnf.xor_var(vs)
            p_vars[tag][j] = pv
            p_guard[tag][j] = [-pv]
    if actual_k > 1:
        for mode in modes_data:
            cnf.emit(m_guard[mode] + p_vars[mode])

    hx_stabs = _low_weight_stabs(hx_basis, hx_checks)
    if single_mode:
        _emit_stab_sym(cnf, sorted(hx_stabs), W, [])
    else:
        hz_stabs = _low_weight_stabs(hz_basis, hz_checks)
        common_stabs = hx_stabs & hz_stabs
        _emit_stab_sym(cnf, sorted(common_stabs), W, [])
        _emit_stab_sym(cnf, sorted(hx_stabs - common_stabs), W, m_guard["X"])
        _emit_stab_sym(cnf, sorted(hz_stabs - common_stabs), W, m_guard["Z"])

    bfs = _bfs_order(n, hz_checks if single_mode else hz_checks + hx_checks)
    best_key = None
    best_per_mode: dict[str, tuple[int, int, int]] = {}
    for mode, (_, disj_list, _) in modes_data.items():
        for j, dlist in enumerate(disj_list):
            score = (len(dlist), -sum(_pop(r) for r in dlist))
            if best_key is None or (score, mode, -j) > best_key[0]:
                best_key = ((score, mode, -j), mode, j)
            if mode not in best_per_mode or score > (best_per_mode[mode][0], best_per_mode[mode][1]):
                best_per_mode[mode] = (score[0], score[1], j)

    handled_tot: set[tuple[str, int]] = set()
    if W < n:
        if W <= n // 2:
            _, mb, jb = best_key
            dlist = modes_data[mb][1][jb]
            groups = [_bits(r) for r in dlist]
            cov = {q for g in groups for q in g}
            rem = [q for q in bfs if q not in cov]
            o1s = _build_upward_totalizer(cnf, groups, rem, W)
            if o1s:
                g_prefix = m_guard[mb] + p_guard[mb][jb]
                for o1 in o1s:
                    cnf.emit(g_prefix + [o1])
                handled_tot.add((mb, jb))
        else:
            _build_downward_totalizer(cnf, [-(q + 1) for q in bfs], n - W)

        for mode, (_, disj_list, _) in modes_data.items():
            for j, dlist in enumerate(disj_list):
                if (mode, j) in handled_tot:
                    continue
                m_cnt = len(dlist)
                g_prefix = m_guard[mode] + p_guard[mode][j]
                if m_cnt > W:
                    bs = []
                    for r in dlist[: W + 1]:
                        b = cnf.new_var()
                        bs.append(b)
                        for q in _bits(r):
                            cnf.emit([-(q + 1), b])
                        cnf.emit(g_prefix + [b])
                    cnf.emit([-b for b in bs])
                elif m_cnt == W:
                    cov = {q for r in dlist for q in _bits(r)}
                    for q in range(n):
                        if q not in cov:
                            cnf.emit(g_prefix + [-(q + 1)])
                    for r in dlist:
                        qs = _bits(r)
                        if 2 <= len(qs) <= 10:
                            for u, v in combinations(qs, 2):
                                cnf.emit(g_prefix + [-(u + 1), -(v + 1)])
                elif (
                    m_cnt >= 2
                    and W <= n // 2
                    and j == best_per_mode[mode][2]
                    and n * W <= 2500
                    and len(handled_tot) < 2
                ):
                    groups = [_bits(r) for r in dlist]
                    cov = {q for g in groups for q in g}
                    rem = [q for q in bfs if q not in cov]
                    o1s = _build_upward_totalizer(cnf, groups, rem, W)
                    for o1 in o1s:
                        cnf.emit(g_prefix + [o1])
                    handled_tot.add((mode, j))

    max_hit_w = max(20, n // 2)
    for mode, (_, disj_list, extra_list) in modes_data.items():
        for j in range(actual_k):
            g_prefix = m_guard[mode] + p_guard[mode][j]
            seen_r = set()
            for r in disj_list[j] + extra_list[j]:
                if r in seen_r:
                    continue
                seen_r.add(r)
                if 1 <= _pop(r) <= max_hit_w:
                    cnf.emit(g_prefix + [q + 1 for q in _bits(r)])

    return cnf.nvars, cnf.clauses, {"n": n, "selector": sel, "single_type": "X"}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    n = int(meta.get("n", instance["n"]))
    pos = {lit for lit in model_lits if lit > 0}
    sel = meta.get("selector")
    op_type = meta.get("single_type", "X") if sel is None else ("Z" if sel in pos else "X")
    support = [i for i in range(n) if (i + 1) in pos]
    return {"type": op_type, "support": support}
