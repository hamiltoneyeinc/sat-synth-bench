from __future__ import annotations

_popcount = int.bit_count if hasattr(int, "bit_count") else (lambda x: bin(x).count("1"))


class _CNF:
    def __init__(self) -> None:
        self.nvars = 0
        self.clauses: list[list[int]] = []

    def new_var(self) -> int:
        self.nvars += 1
        return self.nvars

    def add(self, clause: list[int]) -> None:
        self.clauses.append(clause)

    def at_most_k(self, lits: list[int], k: int) -> None:
        n = len(lits)
        if k >= n:
            return
        if k <= 0:
            for x in lits:
                self.clauses.append([-x])
            return
        if k == 1 and n <= 4:
            for i in range(n):
                for j in range(i + 1, n):
                    self.clauses.append([-lits[i], -lits[j]])
            return
        if k == n - 1:
            self.clauses.append([-x for x in lits])
            return
        prev: dict[int, int] = {1: lits[0]}
        for i in range(1, n):
            pos = i + 1
            x = lits[i]
            if pos >= k + 1:
                self.clauses.append([-prev[k], -x])
            if pos < n:
                j_min = max(1, pos + k + 1 - n)
                j_max = min(pos, k)
                curr: dict[int, int] = {}
                for j in range(j_min, j_max + 1):
                    s = self.new_var()
                    curr[j] = s
                    if j in prev:
                        self.clauses.append([-prev[j], s])
                    if j == 1:
                        self.clauses.append([-x, s])
                    else:
                        self.clauses.append([-prev[j - 1], -x, s])
                prev = curr

    def exact_k(self, lits: list[int], k: int) -> None:
        n = len(lits)
        if k == 0:
            for x in lits:
                self.clauses.append([-x])
            return
        if k == n:
            for x in lits:
                self.clauses.append([x])
            return
        s_vars: dict[tuple[int, int], int] = {(1, 1): lits[0]}
        for i in range(2, n):
            lo = max(0, k - (n - i))
            hi = min(i, k)
            for j in range(lo + 1, hi + 1):
                s_vars[(i, j)] = self.new_var()

        def get_s(i: int, j: int) -> int | bool:
            if j <= max(0, k - (n - i)):
                return True
            if j > min(i, k):
                return False
            return s_vars[(i, j)]

        def neg(v: int | bool) -> int | bool:
            if isinstance(v, bool):
                return not v
            return -v

        def emit(items: list[int | bool]) -> None:
            cl: list[int] = []
            for lit in items:
                if lit is True:
                    return
                if lit is not False:
                    cl.append(lit)
            if cl:
                self.clauses.append(cl)

        for i in range(2, n + 1):
            x = lits[i - 1]
            for j in range(1, k + 2):
                p_j = get_s(i - 1, j)
                p_jm1 = get_s(i - 1, j - 1)
                c_j = get_s(i, j)
                emit([neg(p_j), c_j])
                emit([neg(p_jm1), -x, c_j])
                emit([p_jm1, neg(c_j)])
                emit([p_j, x, neg(c_j)])

    def lex_ge(self, a_vec: list[int], b_vec: list[int], strict: bool = False) -> None:
        length = len(a_vec)
        if length == 0:
            return
        if length == 1:
            if strict:
                self.clauses.append([a_vec[0]])
                self.clauses.append([-b_vec[0]])
            else:
                self.clauses.append([-b_vec[0], a_vec[0]])
            return
        prev_e = 0
        for t in range(length):
            a, b = a_vec[t], b_vec[t]
            if t == length - 1:
                if strict:
                    self.clauses.append([-prev_e, a])
                    self.clauses.append([-prev_e, -b])
                else:
                    self.clauses.append([-prev_e, -b, a])
            else:
                e = self.new_var()
                if prev_e == 0:
                    self.clauses.append([-b, a])
                    self.clauses.append([a, e])
                    self.clauses.append([-b, e])
                    self.clauses.append([-e, -a, b])
                else:
                    self.clauses.append([-prev_e, -b, a])
                    self.clauses.append([-prev_e, a, e])
                    self.clauses.append([-prev_e, -b, e])
                    self.clauses.append([-e, prev_e])
                    self.clauses.append([-e, -a, b])
                prev_e = e


def _merge_tot_ge(cnf: _CNF, left: list[int], right: list[int], cap: int) -> list[int]:
    a, b = len(left), len(right)
    c = min(a + b, cap)
    out = [cnf.new_var() for _ in range(c)]
    for p in range(a + 1):
        for q in range(b + 1):
            s = p + q
            if s < c:
                cl = [-out[s]]
                if p < a:
                    cl.append(left[p])
                if q < b:
                    cl.append(right[q])
                cnf.add(cl)
    return out


def _build_tot_ge(cnf: _CNF, nodes: list[list[int]], cap: int) -> list[int]:
    while len(nodes) > 1:
        nxt: list[list[int]] = []
        for i in range(0, len(nodes), 2):
            if i + 1 < len(nodes):
                nxt.append(_merge_tot_ge(cnf, nodes[i], nodes[i + 1], cap))
            else:
                nxt.append(nodes[i])
        nodes = nxt
    return nodes[0]


def _greedy_cliques(verts: list[int], adj_mask: list[int]) -> list[list[int]]:
    sub_mask = 0
    for v in verts:
        sub_mask |= 1 << v
    order = sorted(verts, key=lambda v: (-_popcount(adj_mask[v] & sub_mask), v))
    cliques: list[list[int]] = []
    cmasks: list[int] = []
    for v in order:
        bit = 1 << v
        placed = False
        for idx, cm in enumerate(cmasks):
            if cm & bit:
                cliques[idx].append(v)
                cmasks[idx] = cm & adj_mask[v]
                placed = True
                break
        if not placed:
            cliques.append([v])
            cmasks.append(adj_mask[v])
    return cliques


def _johnson(n: int, w: int, o: int, memo: dict[tuple[int, int, int], int]) -> int:
    if w > n:
        return 0
    if o == 0:
        return n // w
    key = (n, w, o)
    if key in memo:
        return memo[key]
    b = (n * _johnson(n - 1, w - 1, o - 1, memo)) // w
    denom = w * w - n * o
    if denom > 0:
        b2 = (n * (w - o)) // denom
        if b2 < b:
            b = b2
    if b <= 500:
        while b > 1:
            q, r = divmod(b * w, n)
            if r * (q + 1) * q + (n - r) * q * (q - 1) <= b * (b - 1) * o:
                break
            b -= 1
    memo[key] = b
    return b


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    N = int(instance["N"])
    w = int(instance["w"])
    d_min = int(instance["d_min"])
    M = int(instance["M"])
    forbid_pairs = instance.get("forbid_pairs", [])

    if M <= 0:
        return 1, [[1]], {"M": 0, "N": max(0, N), "x": []}
    if N < 0 or w < 0 or w > N:
        return 1, [[1], [-1]], {"M": M, "N": N, "x": []}
    if w == 0:
        if M >= 2 and d_min >= 1:
            return 1, [[1], [-1]], {"M": M, "N": N, "x": []}
        if N == 0:
            return 1, [[1]], {"M": M, "N": 0, "x": [[] for _ in range(M)]}
        cnf = _CNF()
        x = [[cnf.new_var() for _ in range(N)] for _ in range(M)]
        for row in x:
            for v in row:
                cnf.add([-v])
        return cnf.nvars, cnf.clauses, {"M": M, "N": N, "x": x}

    h = (d_min + 1) // 2 if (M >= 2 and d_min >= 1) else 0
    o_max = w - h
    if M >= 2 and d_min >= 1:
        if o_max < 0 or d_min > N or (o_max == 0 and M * w > N):
            return 1, [[1], [-1]], {"M": M, "N": N, "x": []}

    alive_mask = (1 << N) - 1
    non_adj = [alive_mask ^ (1 << i) for i in range(N)]
    for pair in forbid_pairs:
        u, v = int(pair[0]), int(pair[1])
        if u == v:
            alive_mask &= ~(1 << u)
        else:
            non_adj[u] &= ~(1 << v)
            non_adj[v] &= ~(1 << u)
    for i in range(N):
        non_adj[i] &= alive_mask

    changed = True
    while changed:
        changed = False
        alive_now = [i for i in range(N) if (alive_mask >> i) & 1]
        for u in alive_now:
            if _popcount(non_adj[u]) < w - 1:
                alive_mask &= ~(1 << u)
                bit = ~(1 << u)
                for v in alive_now:
                    non_adj[v] &= bit
                changed = True
        if w >= 3:
            alive_now = [i for i in range(N) if (alive_mask >> i) & 1]
            for idx, u in enumerate(alive_now):
                nu = non_adj[u]
                for v in alive_now[idx + 1 :]:
                    if (nu >> v) & 1 and _popcount(nu & non_adj[v]) < w - 2:
                        non_adj[u] &= ~(1 << v)
                        non_adj[v] &= ~(1 << u)
                        nu = non_adj[u]
                        changed = True

    alive = [i for i in range(N) if (alive_mask >> i) & 1]
    adj_mask = [((alive_mask ^ (1 << i)) & ~non_adj[i]) if ((alive_mask >> i) & 1) else 0 for i in range(N)]
    pruned_edges: set[tuple[int, int]] = set()
    for idx, u in enumerate(alive):
        au = adj_mask[u]
        for v in alive[idx + 1 :]:
            if (au >> v) & 1:
                pruned_edges.add((u, v))
    sorted_edges = sorted(pruned_edges)

    cnf = _CNF()
    x = [[cnf.new_var() for _ in range(N)] for _ in range(M)]
    meta = {"M": M, "N": N, "x": x}
    dead = [i for i in range(N) if not ((alive_mask >> i) & 1)]
    for m in range(M):
        for u in dead:
            cnf.add([-x[m][u]])
        for u, v in sorted_edges:
            cnf.add([-x[m][u], -x[m][v]])

    if len(alive) < w:
        cnf.exact_k(x[0], w)
        return cnf.nvars, cnf.clauses, meta

    cliques = _greedy_cliques(alive, adj_mask)
    if len(cliques) < w:
        c_nodes = []
        for C in cliques:
            u_out = _build_tot_ge(cnf, [[x[0][v]] for v in C], w)
            if len(u_out) >= 2:
                cnf.add([-u_out[1]])
            c_nodes.append(u_out)
        root = _build_tot_ge(cnf, c_nodes, w)
        cnf.add([root[w - 1]])
        return cnf.nvars, cnf.clauses, meta

    false_groups: dict[int, list[int]] = {}
    for v in alive:
        false_groups.setdefault(adj_mask[v], []).append(v)
    classes: list[tuple[list[int], bool, bool]] = []
    singles: list[int] = []
    for members in false_groups.values():
        if len(members) >= 2:
            classes.append((members, False, False))
        else:
            singles.append(members[0])
    true_groups: dict[int, list[int]] = {}
    for v in singles:
        true_groups.setdefault(adj_mask[v] | (1 << v), []).append(v)
    for members in true_groups.values():
        is_tt = len(members) >= 2
        is_iso = is_tt and (_popcount(adj_mask[members[0]]) == len(members) - 1)
        classes.append((members, is_tt, is_iso))
    classes.sort(key=lambda c: (-len(c[0]), -_popcount(adj_mask[c[0][0]]), c[2], c[0][0]))

    pi = [v for members, _, _ in classes for v in members]
    pi_pos = {v: idx for idx, v in enumerate(pi)}
    L = len(pi)

    is_circ = False
    is_refl = False
    if L == N and N >= 2 and len(classes) > 1:
        if all((min((u + 1) % N, (v + 1) % N), max((u + 1) % N, (v + 1) % N)) in pruned_edges for u, v in sorted_edges):
            is_circ = True
            p0 = pi[0]
            if all((min((2 * p0 - u) % N, (2 * p0 - v) % N), max((2 * p0 - u) % N, (2 * p0 - v) % N)) in pruned_edges for u, v in sorted_edges):
                is_refl = True

    cliques.sort(key=lambda C: min(pi_pos[v] for v in C))
    z: list[list[int]] = []
    for m in range(M):
        zm: list[int] = []
        for C in cliques:
            if len(C) == 1:
                zm.append(x[m][C[0]])
            else:
                zv = cnf.new_var()
                for v in C:
                    cnf.add([-x[m][v], zv])
                cnf.add([-zv] + [x[m][v] for v in C])
                zm.append(zv)
        cnf.exact_k(zm, w)
        z.append(zm)

    if M >= 2:
        strict_row = d_min >= 1
        row_len = (L - 2 * h + 1) if (strict_row and L >= 2 * h) else L
        for m in range(M - 1):
            cnf.lex_ge([x[m][v] for v in pi[:row_len]], [x[m + 1][v] for v in pi[:row_len]], strict=strict_row)

    col_lex_done: set[tuple[int, int]] = set()
    if len(classes) == 1 and not classes[0][1]:
        for k in range(w):
            cnf.add([x[0][pi[k]]])
        for k in range(w, L):
            cnf.add([-x[0][pi[k]]])
    for members, is_tt, _ in classes:
        if len(members) >= 2:
            for j in range(len(members) - 1):
                u, v = members[j], members[j + 1]
                col_lex_done.add((u, v))
                cnf.lex_ge([x[m][u] for m in range(M)], [x[m][v] for m in range(M)], strict=False)
            if is_tt:
                for m in range(M):
                    for j in range(m + 1, len(members)):
                        cnf.add([-x[m][members[j]]])
    for idx in range(len(classes) - 1):
        m1, _, iso1 = classes[idx]
        m2, _, iso2 = classes[idx + 1]
        if iso1 and iso2 and len(m1) == len(m2):
            u, v = m1[0], m2[0]
            if (u, v) not in col_lex_done:
                col_lex_done.add((u, v))
                cnf.lex_ge([x[m][u] for m in range(M)], [x[m][v] for m in range(M)], strict=False)
    if is_circ:
        cnf.add([x[0][pi[0]]])
        if M >= 2:
            for v in pi[1:]:
                if (pi[0], v) not in col_lex_done:
                    col_lex_done.add((pi[0], v))
                    cnf.lex_ge([x[m][pi[0]] for m in range(M)], [x[m][v] for m in range(M)], strict=False)
        if is_refl and L >= 2:
            rv = (2 * pi[0] - pi[1]) % N
            if rv != pi[1] and (pi[1], rv) not in col_lex_done:
                col_lex_done.add((pi[1], rv))
                cnf.lex_ge([x[m][pi[1]] for m in range(M)], [x[m][rv] for m in range(M)], strict=False)

    if M >= 2 and d_min >= 1:
        if o_max == 0:
            for v in alive:
                cnf.at_most_k([x[m][v] for m in range(M)], 1)
        elif o_max <= w - 2:
            for a in range(M):
                for b in range(a + 1, M):
                    y_lits: list[int] = []
                    for r, C in enumerate(cliques):
                        yv = cnf.new_var()
                        y_lits.append(yv)
                        for v in C:
                            cnf.add([-x[a][v], -x[b][v], yv])
                        cnf.add([-yv, z[a][r]])
                        cnf.add([-yv, z[b][r]])
                    cnf.at_most_k(y_lits, o_max)

        if o_max >= 1:
            j_memo: dict[tuple[int, int, int], int] = {}
            for v in alive:
                sm = non_adj[v]
                b = _johnson(_popcount(sm), w - 1, o_max - 1, j_memo)
                if b > 0 and sorted_edges:
                    s_verts = [u for u in alive if (sm >> u) & 1]
                    s_cliques = _greedy_cliques(s_verts, adj_mask)
                    if len(s_cliques) < w - 1:
                        b = 0
                    elif o_max == 1:
                        sizes = [len(c) for c in s_cliques]
                        if b > M:
                            b = M
                        while b > 0 and b * (w - 1) > sum(b if b < sz else sz for sz in sizes):
                            b -= 1
                if b < M:
                    cnf.at_most_k([x[m][v] for m in range(M)], b)

    return cnf.nvars, cnf.clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    pos = {lit for lit in model_lits if lit > 0}
    return {"codewords": [[1 if v in pos else 0 for v in row] for row in meta["x"]]}
