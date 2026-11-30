"""Sound, high-performance SAT encoder for Graph-Constrained Constant-Weight Codes."""

from collections import defaultdict

_T = object()
_F = object()


class _CNF:
    def __init__(self, nvars: int = 0) -> None:
        self.nvars = nvars
        self.clauses: list[list[int]] = []

    def new_var(self) -> int:
        self.nvars += 1
        return self.nvars

    def add_clause(self, lits: list[int]) -> None:
        self.clauses.append(lits)

    def encode_amo(self, lits: list[int]) -> None:
        n = len(lits)
        if n <= 1:
            return
        if n <= 4:
            for i in range(n):
                for j in range(i + 1, n):
                    self.add_clause([-lits[i], -lits[j]])
            return
        prev = lits[0]
        for i in range(1, n - 1):
            cur = self.new_var()
            self.add_clause([-lits[i], cur])
            self.add_clause([-prev, cur])
            self.add_clause([-lits[i], -prev])
            prev = cur
        self.add_clause([-lits[n - 1], -prev])

    def encode_at_most(self, lits: list[int], k: int) -> None:
        n = len(lits)
        if k >= n:
            return
        if k <= 0:
            for lit in lits:
                self.add_clause([-lit])
            return
        if k == 1:
            self.encode_amo(lits)
            return
        if k == n - 1:
            self.add_clause([-lit for lit in lits])
            return
        # Trimmed Sinz sequential counter: k*(n-k)-1 auxiliary vars, GAC
        s: dict[tuple[int, int], int] = {(0, 1): lits[0]}
        for i in range(1, n - 1):
            j_lo = max(1, k - n + 2 + i)
            j_hi = min(k, i + 1)
            for j in range(j_lo, j_hi + 1):
                cur = self.new_var()
                s[(i, j)] = cur
                if j <= i:
                    self.add_clause([-s[(i - 1, j)], cur])
                if j == 1:
                    self.add_clause([-lits[i], cur])
                else:
                    self.add_clause([-s[(i - 1, j - 1)], -lits[i], cur])
            if i >= k:
                self.add_clause([-s[(i - 1, k)], -lits[i]])
        self.add_clause([-s[(n - 2, k)], -lits[n - 1]])

    def encode_exact(self, lits: list[int], k: int) -> None:
        n = len(lits)
        if k == 0:
            for lit in lits:
                self.add_clause([-lit])
            return
        if k == n:
            for lit in lits:
                self.add_clause([lit])
            return
        # Shared Exact-k parallelogram counter: k*(n-k)-1 auxiliary vars, GAC
        s: dict[tuple[int, int], int] = {(0, 1): lits[0]}
        for i in range(1, n - 1):
            j_lo = max(1, k - (n - 1 - i) + 1)
            j_hi = min(k, i + 1)
            for j in range(j_lo, j_hi + 1):
                s[(i, j)] = self.new_var()

        def get_s(i: int, j: int):
            if j <= 0 or j <= k - (n - 1 - i):
                return _T
            if j > i + 1 or j > k:
                return _F
            return s[(i, j)]

        def neg(x):
            if x is _T:
                return _F
            if x is _F:
                return _T
            return -x

        def emit(raw: list) -> None:
            cl: list[int] = []
            for lit in raw:
                if lit is _T:
                    return
                if lit is not _F:
                    cl.append(lit)
            self.add_clause(cl)

        for i in range(1, n):
            vi = lits[i]
            j_lo = max(1, k - (n - 1 - i))
            j_hi = min(k + 1, i + 1)
            for j in range(j_lo, j_hi + 1):
                cur = get_s(i, j)
                p_same = get_s(i - 1, j)
                p_less = get_s(i - 1, j - 1)
                emit([neg(p_same), cur])
                emit([neg(p_less), -vi, cur])
                emit([neg(cur), p_less])
                emit([neg(cur), p_same, vi])

    def encode_lex(self, a: list[int], b: list[int], strict: bool = False) -> None:
        L = len(a)
        if L == 0:
            return
        if L == 1:
            if strict:
                self.add_clause([a[0]])
                self.add_clause([-b[0]])
            else:
                self.add_clause([a[0], -b[0]])
            return
        g = self.new_var()
        self.add_clause([a[0], -b[0]])
        self.add_clause([a[0], g])
        self.add_clause([-b[0], g])
        for i in range(1, L - 1):
            ng = self.new_var()
            self.add_clause([-g, a[i], -b[i]])
            self.add_clause([-g, a[i], ng])
            self.add_clause([-g, -b[i], ng])
            g = ng
        if strict:
            self.add_clause([-g, a[L - 1]])
            self.add_clause([-g, -b[L - 1]])
        else:
            self.add_clause([-g, a[L - 1], -b[L - 1]])


def _johnson(n: int, ww: int, tt: int) -> int:
    """Recursive Johnson upper bound for constant-weight codes with 0 <= tt < ww."""
    if n < ww:
        return 0
    if tt == 0:
        return n // ww
    return (n * _johnson(n - 1, ww - 1, tt - 1)) // ww


def _greedy_cliques(verts: list[int], adj: list[set[int]]) -> list[list[int]]:
    order = sorted(verts, key=lambda v: (-len(adj[v]), v))
    cliques: list[list[int]] = []
    for v in order:
        nv = adj[v]
        for c in cliques:
            if all(u in nv for u in c):
                c.append(v)
                break
        else:
            cliques.append([v])
    return cliques


def _find_symmetries(
    alive: list[int], adj_h: list[set[int]]
) -> tuple[list[int], list[list[int]], list[list[list[int]]]]:
    """Find disjoint false-twin and true-twin blocks plus isolated K_s groups in G[alive]."""
    false_groups: dict[frozenset[int], list[int]] = defaultdict(list)
    true_groups: dict[frozenset[int], list[int]] = defaultdict(list)
    for v in alive:
        false_groups[frozenset(adj_h[v])].append(v)
        true_groups[frozenset(adj_h[v] | {v})].append(v)

    twin_blocks: list[list[int]] = []
    iso_k_by_size: dict[int, list[list[int]]] = defaultdict(list)
    assigned: set[int] = set()

    for grp in false_groups.values():
        if len(grp) >= 2:
            grp.sort()
            twin_blocks.append(grp)
            assigned.update(grp)

    for grp in true_groups.values():
        if len(grp) >= 2:
            grp.sort()
            twin_blocks.append(grp)
            assigned.update(grp)
            if len(adj_h[grp[0]]) == len(grp) - 1:
                iso_k_by_size[len(grp)].append(grp)

    # Order columns so twin blocks are contiguous and isolated K_s blocks of same size are grouped
    active_pi: list[int] = []
    placed_blocks: set[int] = set()
    iso_groups: list[list[list[int]]] = []

    for sz in sorted(iso_k_by_size.keys(), reverse=True):
        blocks = sorted(iso_k_by_size[sz], key=lambda b: b[0])
        if len(blocks) >= 2:
            iso_groups.append(blocks)
            for b in blocks:
                active_pi.extend(b)
                placed_blocks.add(b[0])

    rem_blocks = [b for b in twin_blocks if b[0] not in placed_blocks]
    rem_blocks.sort(key=lambda b: (-len(b), b[0]))
    for b in rem_blocks:
        active_pi.extend(b)

    singles = [v for v in alive if v not in assigned]
    singles.sort(key=lambda v: (-len(adj_h[v]), v))
    active_pi.extend(singles)

    return active_pi, twin_blocks, iso_groups


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    N = int(instance["N"])
    w = int(instance["w"])
    d_min = int(instance["d_min"])
    M = int(instance["M"])
    forbid_pairs = instance.get("forbid_pairs", [])
    meta = {"N": N, "M": M}

    if M == 0:
        return 1, [[1]], meta
    if M < 0 or N < 0 or w < 0 or w > N:
        return 1, [[1], [-1]], meta

    t = (2 * w - d_min) // 2
    if M >= 2 and t < 0:
        return 1, [[1], [-1]], meta
    if N == 0:
        return 1, [[1]], meta

    # Parse forbid_pairs
    dead = [False] * N
    edge_set: set[tuple[int, int]] = set()
    for pair in forbid_pairs:
        u, v = int(pair[0]), int(pair[1])
        if 0 <= u < N and 0 <= v < N:
            if u == v:
                dead[u] = True
            else:
                edge_set.add((u, v) if u < v else (v, u))

    adj_full: list[set[int]] = [set() for _ in range(N)]
    for u, v in edge_set:
        if not dead[u] and not dead[v]:
            adj_full[u].add(v)
            adj_full[v].add(u)

    # Iterative local degree pruning: vertex v needs >= w - 1 alive non-neighbors
    if w >= 1:
        changed = True
        while changed:
            changed = False
            alive_cnt = sum(1 for d in dead if not d)
            for v in range(N):
                if not dead[v]:
                    non_nbrs = alive_cnt - 1 - sum(1 for u in adj_full[v] if not dead[u])
                    if non_nbrs < w - 1:
                        dead[v] = True
                        changed = True

    alive = [v for v in range(N) if not dead[v]]
    adj_h: list[set[int]] = [set() for _ in range(N)]
    edges_alive: list[tuple[int, int]] = []
    for u, v in sorted(edge_set):
        if not dead[u] and not dead[v]:
            adj_h[u].add(v)
            adj_h[v].add(u)
            edges_alive.append((u, v))

    cnf = _CNF(M * N)

    def xvar(a: int, j: int) -> int:
        return 1 + a * N + j

    # Unit clauses for dead vertices
    for v in range(N):
        if dead[v]:
            for a in range(M):
                cnf.add_clause([-xvar(a, v)])

    # Clique partition of alive vertices; keep full vertex set if fewer than w cliques
    alive_cliques = _greedy_cliques(alive, adj_h)
    if len(alive_cliques) >= w:
        weight_cliques = alive_cliques
        active_edges = edges_alive
    else:
        weight_cliques = [list(c) for c in alive_cliques] + [[v] for v in range(N) if dead[v]]
        while len(weight_cliques) < w:
            for c in weight_cliques:
                if len(c) >= 2:
                    weight_cliques.append([c.pop()])
                    break
        active_edges = sorted(edge_set)

    clique_of = [-1] * N
    for cid, c in enumerate(weight_cliques):
        for v in c:
            clique_of[v] = cid

    # Encode forbid_pairs + clique indicator y[a][cid] + exact Hamming weight w
    between_edges = [(u, v) for u, v in active_edges if clique_of[u] != clique_of[v]]
    for a in range(M):
        y_lits: list[int] = []
        for c in weight_cliques:
            m = len(c)
            if m == 1:
                y_lits.append(xvar(a, c[0]))
            elif m <= 5:
                for i in range(m):
                    for j in range(i + 1, m):
                        cnf.add_clause([-xvar(a, c[i]), -xvar(a, c[j])])
                y = cnf.new_var()
                for v in c:
                    cnf.add_clause([-xvar(a, v), y])
                cnf.add_clause([-y] + [xvar(a, v) for v in c])
                y_lits.append(y)
            else:
                prev = xvar(a, c[0])
                for i in range(1, m - 1):
                    cur = cnf.new_var()
                    xi = xvar(a, c[i])
                    cnf.add_clause([-xi, cur])
                    cnf.add_clause([-prev, cur])
                    cnf.add_clause([-xi, -prev])
                    prev = cur
                xlast = xvar(a, c[m - 1])
                cnf.add_clause([-xlast, -prev])
                y = cnf.new_var()
                cnf.add_clause([-prev, y])
                cnf.add_clause([-xlast, y])
                cnf.add_clause([-y] + [xvar(a, v) for v in c])
                y_lits.append(y)
        for u, v in between_edges:
            cnf.add_clause([-xvar(a, u), -xvar(a, v)])
        cnf.encode_exact(y_lits, w)

    # Pairwise overlap <= t (equivalently Hamming distance >= d_min)
    if M >= 2 and d_min >= 1:
        if t == 0:
            for v in alive:
                cnf.encode_amo([xvar(a, v) for a in range(M)])
        elif len(alive_cliques) > t:
            k_ov = len(alive_cliques)
            if t == 1:
                for a in range(M):
                    for b in range(a + 1, M):
                        s_vars = [cnf.new_var() for _ in range(k_ov - 1)]
                        for r, c in enumerate(alive_cliques):
                            if len(c) == 1:
                                v = c[0]
                                xa, xb = xvar(a, v), xvar(b, v)
                                if r < k_ov - 1:
                                    cnf.add_clause([-xa, -xb, s_vars[r]])
                                if r > 0:
                                    cnf.add_clause([-xa, -xb, -s_vars[r - 1]])
                            else:
                                p = cnf.new_var()
                                for v in c:
                                    cnf.add_clause([-xvar(a, v), -xvar(b, v), p])
                                if r < k_ov - 1:
                                    cnf.add_clause([-p, s_vars[r]])
                                if r > 0:
                                    cnf.add_clause([-p, -s_vars[r - 1]])
                            if 0 < r < k_ov - 1:
                                cnf.add_clause([-s_vars[r - 1], s_vars[r]])
            else:
                for a in range(M):
                    for b in range(a + 1, M):
                        p_vars: list[int] = []
                        for c in alive_cliques:
                            p = cnf.new_var()
                            for v in c:
                                cnf.add_clause([-xvar(a, v), -xvar(b, v), p])
                            p_vars.append(p)
                        cnf.encode_at_most(p_vars, t)

    # Provably sound Johnson column-weight upper bounds (when compact and tight)
    if M >= 2 and d_min >= 1 and w >= 2 and t >= 1 and alive:
        n_alive = len(alive)
        bounds = []
        for v in alive:
            bv = _johnson(n_alive - 1 - len(adj_h[v]), w - 1, t - 1)
            if bv < M:
                cost = 0 if (bv == 0 or bv == M - 1) else (M - 1 if bv == 1 else bv * (M - bv))
                bounds.append((bv, cost, v))
        bounds.sort()
        budget = 60000
        for bv, cost, v in bounds:
            if cost <= budget:
                cnf.encode_at_most([xvar(a, v) for a in range(M)], bv)
                budget -= cost

    # Provably sound symmetry breaking (Phi-maximizer: row-lex + twin col-lex + iso-K_s lex)
    active_pi, twin_blocks, iso_groups = _find_symmetries(alive, adj_h)
    if active_pi:
        strict_rows = d_min >= 1
        for a in range(M - 1):
            cnf.encode_lex(
                [xvar(a, v) for v in active_pi],
                [xvar(a + 1, v) for v in active_pi],
                strict=strict_rows,
            )
        for block in twin_blocks:
            for i in range(len(block) - 1):
                u, v = block[i], block[i + 1]
                cnf.encode_lex(
                    [xvar(a, u) for a in range(M)],
                    [xvar(a, v) for a in range(M)],
                    strict=False,
                )
        for blocks in iso_groups:
            for i in range(len(blocks) - 1):
                b1, b2 = blocks[i], blocks[i + 1]
                cnf.encode_lex(
                    [xvar(a, u) for a in range(M) for u in b1],
                    [xvar(a, v) for a in range(M) for v in b2],
                    strict=False,
                )
        if not edges_alive and len(active_pi) >= w:
            for idx, v in enumerate(active_pi):
                cnf.add_clause([xvar(0, v) if idx < w else -xvar(0, v)])
            if M >= 2 and d_min >= 1:
                for idx in range(t, w):
                    cnf.add_clause([-xvar(1, active_pi[idx])])
                for idx in range(w, min(len(active_pi), 2 * w - t)):
                    cnf.add_clause([xvar(1, active_pi[idx])])

    return cnf.nvars, cnf.clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    N = int(instance["N"])
    M = int(instance["M"])
    pos = {lit for lit in model_lits if lit > 0}
    return {
        "codewords": [
            [1 if (1 + a * N + j) in pos else 0 for j in range(N)]
            for a in range(M)
        ]
    }
