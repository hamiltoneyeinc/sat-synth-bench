import math

_T = object()
_F = object()


def _neg(lit):
    if lit is _T:
        return _F
    if lit is _F:
        return _T
    return -lit


class _CNF:
    def __init__(self) -> None:
        self.nvars = 0
        self.clauses: list[list[int]] = []

    def new_var(self) -> int:
        self.nvars += 1
        return self.nvars

    def add_unsat(self) -> None:
        if self.nvars == 0:
            self.new_var()
        self.clauses.append([1])
        self.clauses.append([-1])

    def _emit(self, lits: list) -> None:
        out = []
        for x in lits:
            if x is _T:
                return
            if x is not _F:
                out.append(x)
        if not out:
            self.add_unsat()
        else:
            self.clauses.append(out)

    def add_amo(self, lits: list[int]) -> None:
        n = len(lits)
        if n <= 1:
            return
        if n <= 4:
            for i in range(n):
                li = -lits[i]
                for j in range(i + 1, n):
                    self.clauses.append([li, -lits[j]])
            return
        prev = lits[0]
        for i in range(1, n - 1):
            cur = self.new_var()
            li = lits[i]
            self.clauses.append([-prev, cur])
            self.clauses.append([-li, cur])
            self.clauses.append([-prev, -li])
            prev = cur
        self.clauses.append([-prev, -lits[n - 1]])

    def _at_most_sinz(self, lits: list[int], k: int) -> None:
        n = len(lits)
        prev = [_T, lits[0]] + [_F] * k
        for i in range(1, n):
            lo = k + 1 - (n - 1 - i)
            hi = min(i + 1, k)
            cur = [_T] + [_F] * (k + 1)
            for j in range(1, k + 2):
                if j < lo:
                    cur[j] = _T
                elif j <= hi:
                    cur[j] = self.new_var()
            y = lits[i]
            for j in range(max(1, lo), min(i + 1, k + 1) + 1):
                a, b, c = cur[j], prev[j], prev[j - 1]
                self._emit([_neg(b), a])
                self._emit([_neg(c), -y, a])
            prev = cur

    def _at_least_sinz(self, lits: list[int], t: int) -> None:
        n = len(lits)
        prev = [_T, lits[0]] + [_F] * (t - 1)
        for i in range(1, n):
            lo_true = t - (n - 1 - i)
            hi = min(i + 1, t)
            cur = [_T] + [_F] * t
            for j in range(1, t + 1):
                if j <= lo_true:
                    cur[j] = _T
                elif j <= hi:
                    cur[j] = self.new_var()
            y = lits[i]
            for j in range(max(1, lo_true), hi + 1):
                a, b, c = cur[j], prev[j], prev[j - 1]
                self._emit([_neg(a), b, y])
                self._emit([_neg(a), c])
            prev = cur

    def add_at_most(self, lits: list[int], k: int) -> None:
        n = len(lits)
        if k >= n:
            return
        if k < 0:
            self.add_unsat()
        elif k == 0:
            for v in lits:
                self.clauses.append([-v])
        elif k == 1:
            self.add_amo(lits)
        elif k == n - 1:
            self.clauses.append([-v for v in lits])
        elif n - k < k:
            self._at_least_sinz([-v for v in lits], n - k)
        else:
            self._at_most_sinz(lits, k)

    def add_at_least(self, lits: list[int], t: int) -> None:
        n = len(lits)
        if t <= 0:
            return
        if t > n:
            self.add_unsat()
        elif t == n:
            for v in lits:
                self.clauses.append([v])
        elif t == 1:
            self.clauses.append(list(lits))
        elif t == n - 1:
            self.add_amo([-v for v in lits])
        elif n - t < t:
            self._at_most_sinz([-v for v in lits], n - t)
        else:
            self._at_least_sinz(lits, t)

    def add_exact_k(self, lits: list[int], k: int) -> None:
        n = len(lits)
        if k < 0 or k > n:
            self.add_unsat()
            return
        if k == 0:
            for v in lits:
                self.clauses.append([-v])
            return
        if k == n:
            for v in lits:
                self.clauses.append([v])
            return
        if k == 1:
            self.clauses.append(list(lits))
            self.add_amo(lits)
            return
        if k == n - 1:
            neg = [-v for v in lits]
            self.clauses.append(neg)
            self.add_amo(neg)
            return
        prev = [_T, lits[0]] + [_F] * k
        for i in range(1, n):
            lo_true = k - (n - 1 - i)
            hi = min(i + 1, k)
            cur = [_T] + [_F] * (k + 1)
            for j in range(1, k + 2):
                if j <= lo_true:
                    cur[j] = _T
                elif j <= hi:
                    cur[j] = self.new_var()
            y = lits[i]
            for j in range(max(1, lo_true), min(i + 1, k + 1) + 1):
                a, b, c = cur[j], prev[j], prev[j - 1]
                self._emit([_neg(b), a])
                self._emit([_neg(c), -y, a])
                self._emit([_neg(a), b, y])
                self._emit([_neg(a), c])
            prev = cur

    def add_lex_ge(self, a: list[int], b: list[int], strict: bool = False) -> None:
        length = len(a)
        if length == 0:
            if strict:
                self.add_unsat()
            return
        if length == 1:
            if strict:
                self.clauses.append([a[0]])
                self.clauses.append([-b[0]])
            else:
                self.clauses.append([a[0], -b[0]])
            return
        p = None
        for i in range(length - 1):
            nxt = self.new_var()
            ai, bi = a[i], b[i]
            if p is None:
                self.clauses.append([ai, -bi])
                self.clauses.append([ai, nxt])
                self.clauses.append([-bi, nxt])
            else:
                self.clauses.append([-p, ai, -bi])
                self.clauses.append([-p, ai, nxt])
                self.clauses.append([-p, -bi, nxt])
            p = nxt
        al, bl = a[-1], b[-1]
        if strict:
            self.clauses.append([-p, al])
            self.clauses.append([-p, -bl])
        else:
            self.clauses.append([-p, al, -bl])


def _johnson_bound(n: int, w: int, k: int) -> int:
    if w < 0 or w > n:
        return 0
    if w == 0:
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


def _greedy_clique_partition(verts: list[int], adj: dict[int, set[int]]) -> list[list[int]]:
    order = sorted(verts, key=lambda u: (-len(adj[u]), u))
    cliques: list[list[int]] = []
    for u in order:
        nu = adj[u]
        placed = False
        for clq in cliques:
            if all(v in nu for v in clq):
                clq.append(u)
                placed = True
                break
        if not placed:
            cliques.append([u])
    return cliques


def _analyze_graph(v_active: list[int], adj: dict[int, set[int]]):
    n = len(v_active)
    if n == 0:
        return [], [], [], [], False
    has_edges = any(adj[u] for u in v_active)
    false_groups: dict[frozenset[int], list[int]] = {}
    for u in v_active:
        false_groups.setdefault(frozenset(adj[u]), []).append(u)
    twin_classes: list[list[int]] = []
    singles: list[int] = []
    for g in false_groups.values():
        if len(g) >= 2:
            twin_classes.append(g)
        else:
            singles.append(g[0])
    true_groups: dict[frozenset[int], list[int]] = {}
    for u in singles:
        true_groups.setdefault(frozenset(adj[u] | {u}), []).append(u)
    for g in true_groups.values():
        if len(g) >= 2:
            twin_classes.append(g)

    isolated = [u for u in v_active if not adj[u]]
    seen = set(isolated)
    comp_by_sig: dict[tuple, list[list[int]]] = {}
    for u in v_active:
        if u in seen:
            continue
        comp = []
        stack = [u]
        seen.add(u)
        while stack:
            cur = stack.pop()
            comp.append(cur)
            for nb in sorted(adj[cur]):
                if nb not in seen:
                    seen.add(nb)
                    stack.append(nb)
        comp.sort(key=lambda x: (-len(adj[x]), tuple(sorted(len(adj[y]) for y in adj[x])), x))
        s = len(comp)
        sig = (s, tuple((i, j) for i in range(s) for j in range(i + 1, s) if comp[j] in adj[comp[i]]))
        comp_by_sig.setdefault(sig, []).append(comp)

    verified_auts: list[dict[int, int]] = []
    if has_edges and 3 <= n <= 64:
        cands = [{v_active[i]: v_active[(i + k) % n] for i in range(n)} for k in range(1, n)]
        cands.append({v_active[i]: v_active[n - 1 - i] for i in range(n)})
        for pi in cands:
            if all(pi[v] in adj[pi[u]] for u in v_active for v in adj[u]):
                verified_auts.append(pi)

    if len(comp_by_sig) == 1 and not isolated and not twin_classes and verified_auts:
        col_order = list(v_active)
        comp_pairs: list[tuple[list[int], list[int]]] = []
    else:
        col_order = []
        comp_pairs = []
        for sig in sorted(comp_by_sig, key=lambda x: (-x[0], x)):
            grp = sorted(comp_by_sig[sig], key=lambda c: min(c))
            for idx, comp in enumerate(grp):
                col_order.extend(comp)
                if idx > 0:
                    comp_pairs.append((grp[idx - 1], comp))
        col_order.extend(isolated)

    pos = {u: i for i, u in enumerate(col_order)}
    twin_pairs: list[tuple[int, int]] = []
    for g in twin_classes:
        g_ord = sorted(g, key=lambda u: pos[u])
        for i in range(len(g_ord) - 1):
            twin_pairs.append((g_ord[i], g_ord[i + 1]))

    orbit = {col_order[0]} | {pi[col_order[0]] for pi in verified_auts}
    force_first = has_edges and len(orbit) == n
    return col_order, twin_pairs, comp_pairs, verified_auts, force_first


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    N = int(instance["N"])
    w = int(instance["w"])
    d_min = int(instance["d_min"])
    M = int(instance["M"])
    forbid_pairs = instance.get("forbid_pairs", [])

    if M < 0 or N < 0 or w < 0 or w > N:
        return 1, [[1], [-1]], {}
    if M == 0:
        return 1, [[1]], {"trivial": "empty"}
    if M >= 2 and d_min >= 1 and d_min > 2 * w:
        return 1, [[1], [-1]], {}
    if N == 0:
        return 1, [[1]], {"trivial": "zeros"}

    cnf = _CNF()
    x = [[cnf.new_var() for _ in range(N)] for _ in range(M)]
    meta = {"x": x}

    if w == 0:
        for c in range(M):
            for i in range(N):
                cnf.clauses.append([-x[c][i]])
        return cnf.nvars, cnf.clauses, meta

    self_loops: set[int] = set()
    edge_set: set[tuple[int, int]] = set()
    for pair in forbid_pairs:
        u, v = int(pair[0]), int(pair[1])
        if 0 <= u < N and 0 <= v < N:
            if u == v:
                self_loops.add(u)
            else:
                edge_set.add((u, v) if u < v else (v, u))

    for u in sorted(self_loops):
        for c in range(M):
            cnf.clauses.append([-x[c][u]])

    v_active = [u for u in range(N) if u not in self_loops]
    adj: dict[int, set[int]] = {u: set() for u in v_active}
    for u, v in sorted(edge_set):
        if u not in self_loops and v not in self_loops:
            adj[u].add(v)
            adj[v].add(u)

    cliques = _greedy_clique_partition(v_active, adj)
    P = len(cliques)
    clique_of = {u: p for p, clq in enumerate(cliques) for u in clq}

    for clq in cliques:
        if len(clq) >= 2:
            for c in range(M):
                cnf.add_amo([x[c][u] for u in clq])
    for u, v in sorted(edge_set):
        if u not in self_loops and v not in self_loops and clique_of[u] != clique_of[v]:
            for c in range(M):
                cnf.clauses.append([-x[c][u], -x[c][v]])

    q = []
    for c in range(M):
        qc = []
        for clq in cliques:
            if len(clq) == 1:
                qc.append(x[c][clq[0]])
            else:
                qv = cnf.new_var()
                for u in clq:
                    cnf.clauses.append([-x[c][u], qv])
                cnf.clauses.append([-qv] + [x[c][u] for u in clq])
                qc.append(qv)
        q.append(qc)
        cnf.add_exact_k(qc, w)

    K = w - (d_min + 1) // 2 if d_min >= 1 else w
    if M >= 2 and d_min >= 1:
        if K == 0:
            for u in v_active:
                cnf.add_amo([x[c][u] for c in range(M)])
        elif K == 1 and w >= 3:
            allowed_pairs = [
                (u, v) for idx, u in enumerate(v_active)
                for v in v_active[idx + 1:] if v not in adj[u]
            ]
            cost_b = len(allowed_pairs) * (4 * M if M > 4 else M + M * (M - 1) // 2)
            cost_a = (M * (M - 1) // 2) * (len(v_active) + (3 * P if P > 4 else P * (P - 1) // 2))
            if cost_b <= cost_a:
                for u, v in allowed_pairs:
                    uvars = []
                    for c in range(M):
                        uv = cnf.new_var()
                        cnf.clauses.append([-x[c][u], -x[c][v], uv])
                        uvars.append(uv)
                    cnf.add_amo(uvars)
            else:
                for a in range(M):
                    for b in range(a + 1, M):
                        ops = []
                        for clq in cliques:
                            op = cnf.new_var()
                            for u in clq:
                                cnf.clauses.append([-x[a][u], -x[b][u], op])
                            ops.append(op)
                        cnf.add_amo(ops)
        elif 2 <= K <= w - 2:
            t = w - K
            num_s1 = sum(1 for clq in cliques if len(clq) == 1)
            cost_ov = len(v_active) + 3 * P * min(K, max(0, P - K))
            cost_df = 2 * len(v_active) + (P - num_s1) + 3 * P * min(t, max(0, P - t))
            if cost_df < cost_ov:
                for a in range(M):
                    for b in range(a + 1, M):
                        dps = []
                        for clq in cliques:
                            if len(clq) == 1:
                                u = clq[0]
                                dv = cnf.new_var()
                                cnf.clauses.append([-dv, x[a][u]])
                                cnf.clauses.append([-dv, -x[b][u]])
                                dps.append(dv)
                            else:
                                dp = cnf.new_var()
                                dlist = []
                                for u in clq:
                                    dv = cnf.new_var()
                                    cnf.clauses.append([-dv, x[a][u]])
                                    cnf.clauses.append([-dv, -x[b][u]])
                                    dlist.append(dv)
                                cnf.clauses.append([-dp] + dlist)
                                dps.append(dp)
                        cnf.add_at_least(dps, t)
            else:
                for a in range(M):
                    for b in range(a + 1, M):
                        ops = []
                        for clq in cliques:
                            op = cnf.new_var()
                            for u in clq:
                                cnf.clauses.append([-x[a][u], -x[b][u], op])
                            ops.append(op)
                        cnf.add_at_most(ops, K)

    for u in v_active:
        non_nbrs = [v for v in v_active if v != u and v not in adj[u]]
        if len(non_nbrs) < w - 1 or (
            len(v_active) <= 80 and len(_greedy_clique_partition(non_nbrs, adj)) < w - 1
        ):
            ub = 0
        elif M >= 2 and d_min >= 1 and K >= 1:
            ub = _johnson_bound(len(non_nbrs), w - 1, K - 1)
        else:
            ub = M
        if ub < M:
            cnf.add_at_most([x[c][u] for c in range(M)], ub)

    col_order, twin_pairs, comp_pairs, auts, force_first = _analyze_graph(v_active, adj)
    has_edges = any(adj[u] for u in v_active)

    if M >= 2:
        strict_row = d_min >= 1
        lex_cols = col_order[:-1] if (strict_row and len(col_order) >= 2) else col_order
        for c in range(M - 1):
            cnf.add_lex_ge([x[c][u] for u in lex_cols], [x[c + 1][u] for u in lex_cols], strict_row)

    if not has_edges and w <= len(col_order):
        for i, u in enumerate(col_order):
            cnf.clauses.append([x[0][u]] if i < w else [-x[0][u]])

    for u, v in twin_pairs:
        cnf.add_lex_ge([x[c][u] for c in range(M)], [x[c][v] for c in range(M)], False)

    for c1, c2 in comp_pairs:
        rcap = min(M, max(2, 64 // len(c1)))
        cnf.add_lex_ge(
            [x[r][u] for r in range(rcap) for u in c1],
            [x[r][v] for r in range(rcap) for v in c2],
            False,
        )

    if has_edges and auts:
        v0 = col_order[0]
        if force_first:
            cnf.clauses.append([x[0][v0]])
        else:
            seen_img = {v0}
            for pi in auts:
                img = pi[v0]
                if img not in seen_img:
                    seen_img.add(img)
                    cnf.clauses.append([x[0][v0], -x[0][img]])
        row0 = [x[0][u] for u in col_order]
        for pi in auts[:16]:
            cnf.add_lex_ge(row0, [x[0][pi[u]] for u in col_order], False)

    return cnf.nvars, cnf.clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    triv = meta.get("trivial")
    if triv == "empty":
        return {"codewords": []}
    if triv == "zeros":
        return {"codewords": [[0] * int(instance["N"]) for _ in range(int(instance["M"]))]}
    pos = {lit for lit in model_lits if lit > 0}
    return {"codewords": [[1 if v in pos else 0 for v in row] for row in meta["x"]]}
