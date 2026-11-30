import math

_T, _F = object(), object()


def _neg(lit):
    return _F if lit is _T else (_T if lit is _F else -lit)


class _CNF:
    def __init__(self) -> None:
        self.nvars = 0
        self.clauses: list[list[int]] = []

    def new_var(self) -> int:
        self.nvars += 1
        return self.nvars

    def add(self, clause: list[int]) -> None:
        self.clauses.append(clause)

    def emit(self, raw: list) -> None:
        out = []
        for lit in raw:
            if lit is _T:
                return
            if lit is not _F:
                out.append(lit)
        if out:
            self.clauses.append(out)
        else:
            if self.nvars == 0:
                self.new_var()
            self.clauses.append([1])
            self.clauses.append([-1])

    def add_amo(self, lits: list[int]) -> None:
        n = len(lits)
        if n <= 1:
            return
        if n <= 5:
            for i in range(n):
                li = -lits[i]
                for j in range(i + 1, n):
                    self.clauses.append([li, -lits[j]])
            return
        if n <= 16:
            prev = lits[0]
            for i in range(1, n - 1):
                cur = self.new_var()
                li = lits[i]
                self.clauses.append([-prev, cur])
                self.clauses.append([-li, cur])
                self.clauses.append([-prev, -li])
                prev = cur
            self.clauses.append([-prev, -lits[n - 1]])
            return
        rows = math.isqrt(n)
        cols = (n + rows - 1) // rows
        u = [self.new_var() for _ in range(rows)]
        v = [self.new_var() for _ in range(cols)]
        for idx, lit in enumerate(lits):
            r, c = divmod(idx, cols)
            self.clauses.append([-lit, u[r]])
            self.clauses.append([-lit, v[c]])
        self.add_amo(u)
        self.add_amo(v)

    def add_at_most(self, lits: list[int], k: int) -> None:
        n = len(lits)
        if k >= n:
            return
        if k <= 0:
            for lit in lits:
                self.clauses.append([-lit])
            return
        if k == 1:
            self.add_amo(lits)
            return
        if k == n - 1:
            self.clauses.append([-lit for lit in lits])
            return
        s: dict[tuple[int, int], int] = {(0, 1): lits[0]}
        for i in range(1, n - 1):
            j_lo = max(1, k - n + 2 + i)
            j_hi = min(k, i + 1)
            li = lits[i]
            for j in range(j_lo, j_hi + 1):
                cur = self.new_var()
                s[(i, j)] = cur
                if j <= i:
                    self.clauses.append([-s[(i - 1, j)], cur])
                if j == 1:
                    self.clauses.append([-li, cur])
                else:
                    self.clauses.append([-s[(i - 1, j - 1)], -li, cur])
            if i >= k:
                self.clauses.append([-s[(i - 1, k)], -li])
        self.clauses.append([-s[(n - 2, k)], -lits[n - 1]])

    def add_at_least_raw(self, lits: list[int], k: int) -> None:
        if k <= 0:
            return
        prev = [self.new_var() for _ in range(k)]
        for v in prev:
            self.clauses.append([-v])
        for lj in lits:
            curr = [self.new_var() for _ in range(k)]
            self.clauses.append([-curr[0], prev[0], lj])
            for c in range(1, k):
                self.clauses.append([-curr[c], prev[c], lj])
                self.clauses.append([-curr[c], prev[c - 1]])
            prev = curr
        self.clauses.append([prev[k - 1]])

    def add_card(self, lits: list[int], lo: int, hi: int) -> None:
        n = len(lits)
        if lo <= 0 and hi >= n:
            return
        if lo == n:
            for v in lits:
                self.clauses.append([v])
            return
        if hi == 0:
            for v in lits:
                self.clauses.append([-v])
            return
        if lo == 1:
            self.clauses.append(list(lits))
            lo = 0
        if hi == n - 1:
            self.clauses.append([-v for v in lits])
            hi = n
        if lo <= 0 and hi >= n:
            return
        if lo <= 0:
            self.add_at_most(lits, hi)
            return
        if hi >= n:
            self.add_at_most([-v for v in lits], n - lo)
            return
        prev: dict[int, int] = {1: lits[0]}
        for i in range(1, n):
            v = lits[i]
            rem = n - 1 - i
            lo_t = lo - rem
            lo_end = min(i + 1, lo)
            hi_start = max(1, hi + 1 - rem)
            hi_end = min(i + 1, hi)
            cur: dict[int, int] = {}
            if i < n - 1:
                for c in range(max(1, lo_t + 1), lo_end + 1):
                    cur[c] = self.new_var()
                for c in range(hi_start, hi_end + 1):
                    if c not in cur:
                        cur[c] = self.new_var()
            for c in range(max(1, lo_t), lo_end + 1):
                rc = _T if c <= lo_t else cur[c]
                pc = _T if c <= lo_t - 1 else (_F if c > i else prev[c])
                pcm1 = _T if c - 1 <= 0 or c - 1 <= lo_t - 1 else prev[c - 1]
                self.emit([_neg(rc), pc, v])
                self.emit([_neg(rc), pcm1])
            for c in range(hi_start, min(i + 1, hi + 1) + 1):
                rc = _F if c > hi else cur[c]
                pc = _F if c > i or c > hi else prev[c]
                pcm1 = _T if c - 1 <= 0 or c - 1 <= lo_t - 1 else prev[c - 1]
                self.emit([_neg(pc), rc])
                self.emit([_neg(pcm1), -v, rc])
            prev = cur

    def add_lex_ge(self, a: list[int], b: list[int], strict: bool = False) -> None:
        L = len(a)
        if L == 0:
            return
        if L == 1:
            if strict:
                self.clauses.append([a[0]])
                self.clauses.append([-b[0]])
            else:
                self.clauses.append([a[0], -b[0]])
            return
        e = self.new_var()
        self.clauses.append([a[0], -b[0]])
        self.clauses.append([a[0], e])
        self.clauses.append([-b[0], e])
        for t in range(1, L - 1):
            ne = self.new_var()
            at, bt = a[t], b[t]
            self.clauses.append([-e, at, -bt])
            self.clauses.append([-e, at, ne])
            self.clauses.append([-e, -bt, ne])
            e = ne
        if strict:
            self.clauses.append([-e, a[L - 1]])
            self.clauses.append([-e, -b[L - 1]])
        else:
            self.clauses.append([-e, a[L - 1], -b[L - 1]])


def _johnson_bound(n: int, w: int, k: int) -> int:
    if w < 0 or w > n:
        return 0
    if w == 0 or k < 0:
        return 1
    if k >= w:
        return math.comb(n, w)
    n0, w0 = n - k, w - k
    b = n0 // w0
    for s in range(1, k + 1):
        ns, ws = n0 + s, w0 + s
        b = (ns * b) // ws
        denom = ws * ws - ns * s
        if denom > 0:
            b2 = (ns * (ws - s)) // denom
            if b2 < b:
                b = b2
    return b


def _greedy_cliques(verts: list[int], adj: list[set[int]]) -> list[list[int]]:
    rem = set(verts)
    cliques: list[list[int]] = []
    while rem:
        u = max(rem, key=lambda v: (len(adj[v] & rem), -v))
        clq = [u]
        rem.remove(u)
        cands = adj[u] & rem
        while cands:
            v = max(cands, key=lambda x: (len(adj[x] & cands), -x))
            clq.append(v)
            rem.remove(v)
            cands &= adj[v]
        cliques.append(clq)
    return cliques


def _analyze_graph(active: list[int], adj_act: dict[int, set[int]], U: list[int]):
    n = len(active)
    f_groups: dict[frozenset[int], list[int]] = {}
    for u in active:
        f_groups.setdefault(frozenset(adj_act[u]), []).append(u)
    twin_classes: list[list[int]] = []
    singles: list[int] = []
    for grp in f_groups.values():
        (twin_classes if len(grp) >= 2 else singles).append(grp if len(grp) >= 2 else grp[0])
    t_groups: dict[frozenset[int], list[int]] = {}
    for u in singles:
        t_groups.setdefault(frozenset(adj_act[u] | {u}), []).append(u)
    for grp in t_groups.values():
        if len(grp) >= 2:
            twin_classes.append(grp)
    isolated = [u for u in active if not adj_act[u]]
    seen = set(isolated)
    comp_by_sig: dict[tuple, list[list[int]]] = {}
    for u in active:
        if u in seen:
            continue
        comp, stack = [], [u]
        seen.add(u)
        while stack:
            cur = stack.pop()
            comp.append(cur)
            for nb in sorted(adj_act[cur]):
                if nb not in seen:
                    seen.add(nb)
                    stack.append(nb)
        comp.sort(key=lambda x: (-len(adj_act[x]), tuple(sorted(len(adj_act[y]) for y in adj_act[x])), x))
        s = len(comp)
        sig = (s, tuple((i, j) for i in range(s) for j in range(i + 1, s) if comp[j] in adj_act[comp[i]]))
        comp_by_sig.setdefault(sig, []).append(comp)
    auts: list[dict[int, int]] = []
    if 3 <= n <= 64:
        cands = [{active[i]: active[n - 1 - i] for i in range(n)}]
        cands.extend({active[i]: active[(i + k) % n] for i in range(n)} for k in range(1, n))
        for aut in cands:
            if all(aut[v] in adj_act[aut[u]] for u in active for v in adj_act[u]):
                auts.append(aut)
    if len(comp_by_sig) == 1 and not isolated and not twin_classes and auts:
        pi, comp_pairs = list(active), []
    else:
        pi, comp_pairs = [], []
        sig_order = sorted(
            comp_by_sig,
            key=lambda sg: (min(U[u] for u in comp_by_sig[sg][0]), -sg[0], sg),
        )
        for sg in sig_order:
            grp = sorted(comp_by_sig[sg], key=lambda c: c[0])
            for idx, comp in enumerate(grp):
                pi.extend(comp)
                if idx > 0:
                    comp_pairs.append((grp[idx - 1], comp))
        pi.extend(isolated)
    pos = {u: idx for idx, u in enumerate(pi)}
    twin_pairs = []
    for grp in twin_classes:
        g_ord = sorted(grp, key=lambda u: pos[u])
        for r in range(len(g_ord) - 1):
            twin_pairs.append((g_ord[r], g_ord[r + 1]))
    orbit = {pi[0]} | {aut[pi[0]] for aut in auts}
    return pi, twin_pairs, comp_pairs, auts, len(orbit) == n


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    N = int(instance["N"])
    w = int(instance["w"])
    d_min = int(instance["d_min"])
    M = int(instance["M"])
    forbid_pairs = instance.get("forbid_pairs", [])

    if M < 0 or N < 0 or w < 0 or w > N:
        return 1, [[1], [-1]], {"M": M, "N": N}
    if M == 0:
        return 1, [[1]], {"M": 0, "N": N}
    if N == 0:
        if M >= 2 and d_min >= 1:
            return 1, [[1], [-1]], {"M": M, "N": 0}
        return 1, [[1]], {"M": M, "N": 0}

    strict_dist = M >= 2 and d_min >= 1
    K = (2 * w - d_min) // 2
    bar_K_orig = (2 * (N - w) - d_min) // 2
    if strict_dist and (K < 0 or bar_K_orig < 0):
        return 1, [[1], [-1]], {"M": M, "N": N}

    cnf = _CNF()
    x = [[cnf.new_var() for _ in range(N)] for _ in range(M)]
    meta = {"M": M, "N": N, "x": x}
    if w == 0:
        for a in range(M):
            for i in range(N):
                cnf.add([-x[a][i]])
        return cnf.nvars, cnf.clauses, meta

    adj: list[set[int]] = [set() for _ in range(N)]
    dead = [False] * N
    for pair in forbid_pairs:
        u, v = int(pair[0]), int(pair[1])
        if 0 <= u < N and 0 <= v < N:
            if u == v:
                dead[u] = True
            else:
                adj[u].add(v)
                adj[v].add(u)

    active = [i for i in range(N) if not dead[i]]
    if any(adj) and w >= 2:
        changed = True
        while changed:
            changed = False
            use_clq = len(active) <= 120
            for u in active:
                nbrs = [v for v in active if v != u and v not in adj[u]]
                if len(nbrs) < w - 1 or (use_clq and len(_greedy_cliques(nbrs, adj)) < w - 1):
                    dead[u] = True
                    changed = True
            if changed:
                active = [i for i in active if not dead[i]]

    n_act = len(active)
    act_set = set(active)
    adj_act = {u: adj[u] & act_set for u in active}
    edges_alive = any(adj_act.values())
    cliques = _greedy_cliques(active, adj) if edges_alive else [[i] for i in active]
    p = len(cliques)
    bar_w_act = n_act - w
    bar_K = (2 * bar_w_act - d_min) // 2

    U = [0] * N
    L_col = [0] * N
    if strict_dist:
        for i in active:
            U[i] = min(M, _johnson_bound(n_act - 1 - len(adj_act[i]), w - 1, K - 1))
        delta = sum(U[i] for i in active) - M * w
        comp_lo = 0
        if bar_w_act >= 1 and bar_K >= 0:
            comp_lo = max(0, M - _johnson_bound(n_act - 1, bar_w_act - 1, bar_K - 1))
        for i in active:
            L_col[i] = max(comp_lo, U[i] - delta) if delta >= 0 else comp_lo
    else:
        for i in active:
            U[i] = M

    if not edges_alive:
        pi = list(active)
        twin_pairs = [(pi[r], pi[r + 1]) for r in range(n_act - 1)]
        comp_pairs, auts, force_first = [], [], False
    else:
        pi, twin_pairs, comp_pairs, auts, force_first = _analyze_graph(active, adj_act, U)

    fixed: list[list[int | None]] = [[None] * N for _ in range(M)]

    def fix_var(a: int, i: int, val: int) -> None:
        if fixed[a][i] is None:
            fixed[a][i] = val
            cnf.add([x[a][i]] if val else [-x[a][i]])
        elif fixed[a][i] != val:
            cnf.add([x[a][i]] if val else [-x[a][i]])

    for i in range(N):
        if dead[i]:
            for a in range(M):
                fix_var(a, i, 0)
    row0_fixed = not edges_alive and n_act >= w
    if row0_fixed:
        for idx, u in enumerate(pi):
            fix_var(0, u, 1 if idx < w else 0)
        if strict_dist and 0 <= K < w and 2 * w - K <= n_act:
            for idx in range(K, w):
                fix_var(1, pi[idx], 0)
            for idx in range(w, 2 * w - K):
                fix_var(1, pi[idx], 1)
    if force_first and n_act >= 1:
        fix_var(0, pi[0], 1)
    if strict_dist and n_act >= 1:
        pi0 = pi[0]
        u0, l0 = U[pi0], L_col[pi0]
        for a in range(u0, M):
            fix_var(a, pi0, 0)
        if l0 <= u0:
            for a in range(min(l0, M)):
                fix_var(a, pi0, 1)

    if edges_alive:
        clq_id = [-1] * N
        for cid, clq in enumerate(cliques):
            for u in clq:
                clq_id[u] = cid
        cross_edges = [
            (u, v) for u in active for v in sorted(adj_act[u])
            if u < v and clq_id[u] != clq_id[v]
        ]
        for a in range(M):
            for clq in cliques:
                if len(clq) >= 2:
                    cnf.add_amo([x[a][u] for u in clq if fixed[a][u] != 0])
            for u, v in cross_edges:
                if fixed[a][u] != 0 and fixed[a][v] != 0:
                    cnf.add([-x[a][u], -x[a][v]])

    for a in range(M):
        if row0_fixed and a == 0:
            continue
        if p >= w:
            w_rem, s_lits = w, []
            for clq in cliques:
                if any(fixed[a][u] == 1 for u in clq):
                    w_rem -= 1
                    continue
                free_u = [u for u in clq if fixed[a][u] is None]
                if len(free_u) == 1:
                    s_lits.append(x[a][free_u[0]])
                elif len(free_u) > 1:
                    sk = cnf.new_var()
                    for u in free_u:
                        cnf.add([-x[a][u], sk])
                    cnf.add([-sk] + [x[a][u] for u in free_u])
                    s_lits.append(sk)
            if 0 <= w_rem <= len(s_lits):
                cnf.add_card(s_lits, w_rem, w_rem)
            else:
                cnf.add_card(x[a], w, w)
        else:
            s_all = []
            for clq in cliques:
                if len(clq) == 1:
                    s_all.append(x[a][clq[0]])
                else:
                    sk = cnf.new_var()
                    for u in clq:
                        cnf.add([-x[a][u], sk])
                    cnf.add([-sk] + [x[a][u] for u in clq])
                    s_all.append(sk)
            cnf.add_at_least_raw(s_all, w)
            cnf.add_card(x[a], w, w)

    if strict_dist and n_act >= 1:
        if K == 0:
            for i in active:
                cnf.add_amo([x[a][i] for a in range(M) if fixed[a][i] != 0])
        elif bar_K == 0:
            for i in active:
                cnf.add_amo([-x[a][i] for a in range(M) if fixed[a][i] != 1])
        elif K == w - 1:
            pass
        else:
            mode = "ov"
            allowed_pairs: list[tuple[int, int]] = []
            exact_steiner = False
            if K == 1:
                allowed_pairs = [
                    (u, v) for idx, u in enumerate(active)
                    for v in active[idx + 1:] if v not in adj_act[u]
                ]
                exact_steiner = M * w * (w - 1) // 2 == len(allowed_pairs)
                c_bp = len(allowed_pairs) * (4 * M if M > 5 else M + M * (M - 1) // 2)
                c_ov = (M * (M - 1) // 2) * (n_act + (3 * p if p > 5 else p * (p - 1) // 2))
                if exact_steiner or c_bp <= c_ov:
                    mode = "bp"
            else:
                t = w - K
                num_s1 = sum(1 for clq in cliques if len(clq) == 1)
                c_ov = n_act + 3 * p * min(K, max(0, p - K))
                c_df = 2 * n_act + (p - num_s1) + 3 * p * min(t, max(0, p - t))
                c_zo = (
                    n_act + 3 * n_act * min(bar_K, n_act - bar_K)
                    if 1 <= bar_K < n_act else c_ov + c_df + 1
                )
                if c_zo < c_ov and c_zo <= c_df:
                    mode = "zo"
                elif c_df < c_ov:
                    mode = "df"

            if mode == "bp":
                for u, v in allowed_pairs:
                    f1 = [a for a in range(M) if fixed[a][u] == 1 and fixed[a][v] == 1]
                    if len(f1) == 1:
                        a0 = f1[0]
                        for a in range(M):
                            if a == a0 or fixed[a][u] == 0 or fixed[a][v] == 0:
                                continue
                            if fixed[a][u] == 1:
                                cnf.add([-x[a][v]])
                            elif fixed[a][v] == 1:
                                cnf.add([-x[a][u]])
                            else:
                                cnf.add([-x[a][u], -x[a][v]])
                        continue
                    plits = []
                    for a in range(M):
                        if fixed[a][u] == 0 or fixed[a][v] == 0:
                            continue
                        if fixed[a][u] == 1 and fixed[a][v] is None:
                            plits.append(x[a][v])
                        elif fixed[a][v] == 1 and fixed[a][u] is None:
                            plits.append(x[a][u])
                        else:
                            pv = cnf.new_var()
                            cnf.add([-x[a][u], -x[a][v], pv])
                            if exact_steiner:
                                cnf.add([-pv, x[a][u]])
                                cnf.add([-pv, x[a][v]])
                            plits.append(pv)
                    if exact_steiner and not plits:
                        for a in range(M):
                            pv = cnf.new_var()
                            cnf.add([-x[a][u], -x[a][v], pv])
                            cnf.add([-pv, x[a][u]])
                            cnf.add([-pv, x[a][v]])
                            plits.append(pv)
                    cnf.add_amo(plits)
                    if exact_steiner:
                        cnf.add(plits)
            elif mode == "zo":
                for a in range(M):
                    for b in range(a + 1, M):
                        k_rem, ov_lits, both_f = bar_K, [], []
                        for i in active:
                            fa, fb = fixed[a][i], fixed[b][i]
                            if fa == 1 or fb == 1:
                                continue
                            if fa == 0 and fb == 0:
                                k_rem -= 1
                            elif fa == 0:
                                ov_lits.append(-x[b][i])
                            elif fb == 0:
                                ov_lits.append(-x[a][i])
                            else:
                                both_f.append(i)
                        if k_rem < 0:
                            all_ov = []
                            for i in active:
                                yi = cnf.new_var()
                                cnf.add([x[a][i], x[b][i], yi])
                                all_ov.append(yi)
                            cnf.add_at_most(all_ov, bar_K)
                        elif k_rem == 0:
                            for lit in ov_lits:
                                cnf.add([-lit])
                            for i in both_f:
                                cnf.add([x[a][i], x[b][i]])
                        elif len(ov_lits) + len(both_f) > k_rem:
                            for i in both_f:
                                yi = cnf.new_var()
                                cnf.add([x[a][i], x[b][i], yi])
                                ov_lits.append(yi)
                            cnf.add_at_most(ov_lits, k_rem)
            elif mode == "df":
                t = w - K
                for a in range(M):
                    for b in range(a + 1, M):
                        t_rem, dps = t, []
                        for clq in cliques:
                            if any(fixed[a][u] == 1 and fixed[b][u] == 0 for u in clq):
                                t_rem -= 1
                                continue
                            cands = [u for u in clq if fixed[a][u] != 0 and fixed[b][u] != 1]
                            if not cands:
                                continue
                            dlist = []
                            for u in cands:
                                if fixed[a][u] == 1:
                                    dlist.append(-x[b][u])
                                elif fixed[b][u] == 0:
                                    dlist.append(x[a][u])
                                else:
                                    dv = cnf.new_var()
                                    cnf.add([-dv, x[a][u]])
                                    cnf.add([-dv, -x[b][u]])
                                    dlist.append(dv)
                            if len(dlist) == 1:
                                dps.append(dlist[0])
                            else:
                                dp = cnf.new_var()
                                cnf.add([-dp] + dlist)
                                dps.append(dp)
                        if t_rem > len(dps):
                            cnf.add_at_least_raw(dps, t_rem)
                        elif t_rem > 0:
                            cnf.add_at_most([-d for d in dps], len(dps) - t_rem)
            else:
                for a in range(M):
                    for b in range(a + 1, M):
                        k_rem, ov_lits, defer = K, [], []
                        for clq in cliques:
                            hit, cands = False, []
                            for i in clq:
                                fa, fb = fixed[a][i], fixed[b][i]
                                if fa == 0 or fb == 0:
                                    continue
                                if fa == 1 and fb == 1:
                                    hit = True
                                    break
                                cands.append((i, fa, fb))
                            if hit:
                                k_rem -= 1
                            elif len(cands) == 1 and cands[0][1] == 1:
                                ov_lits.append(x[b][cands[0][0]])
                            elif len(cands) == 1 and cands[0][2] == 1:
                                ov_lits.append(x[a][cands[0][0]])
                            elif cands:
                                defer.append(cands)
                        if k_rem < 0:
                            all_ov = []
                            for clq in cliques:
                                yk = cnf.new_var()
                                for i in clq:
                                    cnf.add([-x[a][i], -x[b][i], yk])
                                all_ov.append(yk)
                            cnf.add_at_most(all_ov, K)
                        elif k_rem == 0:
                            for lit in ov_lits:
                                cnf.add([-lit])
                            for cands in defer:
                                for i, fa, fb in cands:
                                    if fa == 1:
                                        cnf.add([-x[b][i]])
                                    elif fb == 1:
                                        cnf.add([-x[a][i]])
                                    else:
                                        cnf.add([-x[a][i], -x[b][i]])
                        elif len(ov_lits) + len(defer) > k_rem:
                            for cands in defer:
                                yk = cnf.new_var()
                                for i, fa, fb in cands:
                                    if fa == 1:
                                        cnf.add([-x[b][i], yk])
                                    elif fb == 1:
                                        cnf.add([-x[a][i], yk])
                                    else:
                                        cnf.add([-x[a][i], -x[b][i], yk])
                                ov_lits.append(yk)
                            cnf.add_at_most(ov_lits, k_rem)

    if M >= 2 and n_act >= 1:
        strict_row = d_min >= 1
        lex_cols = pi[:-1] if (strict_row and n_act >= 2) else pi
        for a in range(M - 1):
            cnf.add_lex_ge([x[a][i] for i in lex_cols], [x[a + 1][i] for i in lex_cols], strict_row)
    for u, v in twin_pairs:
        cnf.add_lex_ge([x[a][u] for a in range(M)], [x[a][v] for a in range(M)], False)
    for c1, c2 in comp_pairs:
        rcap = min(M, max(2, 64 // len(c1)))
        cnf.add_lex_ge(
            [x[a][u] for a in range(rcap) for u in c1],
            [x[a][v] for a in range(rcap) for v in c2],
            False,
        )
    if edges_alive and auts and n_act >= 1:
        v0 = pi[0]
        if not force_first:
            seen_img = {v0}
            for aut in auts:
                img = aut[v0]
                if img not in seen_img:
                    seen_img.add(img)
                    cnf.add([x[0][v0], -x[0][img]])
        row0 = [x[0][u] for u in pi]
        for aut in auts[:16]:
            cnf.add_lex_ge(row0, [x[0][aut[u]] for u in pi], False)

    if strict_dist and n_act >= 1:
        col_tasks = []
        for idx, i in enumerate(pi):
            lo_i, hi_i = L_col[i], U[i]
            if (idx == 0 and lo_i <= hi_i) or (lo_i <= 0 and hi_i >= M):
                continue
            if lo_i > hi_i:
                col = [x[a][i] for a in range(M)]
                cnf.add_at_most(col, hi_i)
                cnf.add_at_most([-v for v in col], M - lo_i)
                continue
            ones_f = sum(1 for a in range(M) if fixed[a][i] == 1)
            free_c = [x[a][i] for a in range(M) if fixed[a][i] is None]
            nf = len(free_c)
            alo, ahi = lo_i - ones_f, hi_i - ones_f
            if ahi < 0 or alo > nf:
                cnf.add_card([x[a][i] for a in range(M)], max(0, lo_i), min(M, hi_i))
                continue
            alo, ahi = max(0, alo), min(nf, ahi)
            if alo <= 0 and ahi >= nf:
                continue
            c_lo = 0 if alo <= 1 else alo * (nf - alo)
            c_hi = 0 if ahi >= nf - 1 else (nf if ahi == 1 else ahi * (nf - ahi))
            cost = max(c_lo, c_hi) if (alo > 0 and ahi < nf) else (c_lo + c_hi)
            col_tasks.append((cost, ahi - alo, i, alo, ahi, free_c))
        col_tasks.sort(key=lambda item: (item[0], item[1], item[2]))
        cell_budget = 60000
        for cost, _, _, alo, ahi, free_c in col_tasks:
            if cost <= cell_budget:
                cell_budget -= cost
                cnf.add_card(free_c, alo, ahi)

    return cnf.nvars, cnf.clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    M = int(instance["M"])
    N = int(instance["N"])
    if M == 0:
        return {"codewords": []}
    if N == 0:
        return {"codewords": [[] for _ in range(M)]}
    pos = {lit for lit in model_lits if lit > 0}
    return {"codewords": [[1 if v in pos else 0 for v in row] for row in meta["x"]]}
