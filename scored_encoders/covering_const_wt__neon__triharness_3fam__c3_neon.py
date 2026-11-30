_popcnt = int.bit_count if hasattr(int, "bit_count") else (lambda v: bin(v).count("1"))


class _CNF:
    def __init__(self):
        self.nvars = 0
        self.clauses = []

    def new_var(self):
        self.nvars += 1
        return self.nvars

    def add(self, clause):
        self.clauses.append(clause)


def _build_tot(cnf, lits, cap, bidir):
    n = len(lits)
    if n == 0:
        return []
    if n == 1:
        return [lits[0]]
    mid = n // 2
    L = _build_tot(cnf, lits[:mid], cap, bidir)
    R = _build_tot(cnf, lits[mid:], cap, bidir)
    nl, nr = len(L), len(R)
    np = min(nl + nr, cap)
    P = [cnf.new_var() for _ in range(np)]
    for a in range(nl + 1):
        la = -L[a - 1] if a > 0 else 0
        for b in range(nr + 1):
            s = a + b
            if s == 0 or s > cap + 1:
                continue
            if s <= np:
                cl = [P[s - 1]]
                if a > 0:
                    cl.append(la)
                if b > 0:
                    cl.append(-R[b - 1])
                cnf.add(cl)
            else:
                cnf.add([la, -R[b - 1]])
    if bidir:
        for a in range(nl + 1):
            for b in range(nr + 1):
                s = a + b + 1
                if s > np:
                    continue
                cl = [-P[s - 1]]
                if a < nl:
                    cl.append(L[a])
                if b < nr:
                    cl.append(R[b])
                cnf.add(cl)
    return P


def _at_most(cnf, lits, k):
    n = len(lits)
    if k >= n:
        return
    if k == 0:
        for v in lits:
            cnf.add([-v])
        return
    if k == n - 1:
        cnf.add([-v for v in lits])
        return
    if k == 1 and n <= 4:
        for i in range(n):
            for j in range(i + 1, n):
                cnf.add([-lits[i], -lits[j]])
        return
    mid = n // 2
    L = _build_tot(cnf, lits[:mid], k, False)
    R = _build_tot(cnf, lits[mid:], k, False)
    nl, nr = len(L), len(R)
    for a in range(1, nl + 1):
        b = k + 1 - a
        if 1 <= b <= nr:
            cnf.add([-L[a - 1], -R[b - 1]])


def _exact_k(cnf, lits, k):
    n = len(lits)
    if k == 0:
        for v in lits:
            cnf.add([-v])
        return
    if k == n:
        for v in lits:
            cnf.add([v])
        return
    if k > n - k:
        lits = [-v for v in lits]
        k = n - k
    mid = n // 2
    L = _build_tot(cnf, lits[:mid], k, True)
    R = _build_tot(cnf, lits[mid:], k, True)
    nl, nr = len(L), len(R)
    for a in range(1, nl + 1):
        b = k + 1 - a
        if 1 <= b <= nr:
            cnf.add([-L[a - 1], -R[b - 1]])
    for a in range(nl + 1):
        b = k - 1 - a
        if 0 <= b <= nr:
            cl = []
            if a < nl:
                cl.append(L[a])
            if b < nr:
                cl.append(R[b])
            cnf.add(cl)


def _lex_ge(cnf, A, B, strict=False):
    pairs = [(a, b) for a, b in zip(A, B) if a != b]
    if not pairs:
        if strict:
            v = cnf.new_var()
            cnf.add([v])
            cnf.add([-v])
        return
    m = len(pairs)
    a0, b0 = pairs[0]
    if m == 1:
        if strict:
            cnf.add([a0])
            cnf.add([-b0])
        else:
            cnf.add([a0, -b0])
        return
    cnf.add([a0, -b0])
    p = cnf.new_var()
    cnf.add([a0, p])
    cnf.add([-b0, p])
    for idx in range(1, m - 1):
        a, b = pairs[idx]
        np = cnf.new_var()
        cnf.add([-p, a, -b])
        cnf.add([-p, a, np])
        cnf.add([-p, -b, np])
        p = np
    al, bl = pairs[-1]
    if strict:
        cnf.add([-p, al])
        cnf.add([-p, -bl])
    else:
        cnf.add([-p, al, -bl])


def _greedy_clique_partition(nodes, adj):
    rem = set(nodes)
    cliques = []
    while rem:
        v = min(rem, key=lambda u: (-len(adj[u] & rem), u))
        clique = [v]
        rem.remove(v)
        cand = adj[v] & rem
        while cand:
            u = min(cand, key=lambda z: (-len(adj[z] & cand), z))
            clique.append(u)
            rem.remove(u)
            cand &= adj[u]
        cliques.append(clique)
    return cliques


def _is_aut(perm, alive, alive_set, adj):
    if len(perm) != len(alive) or set(perm.values()) != alive_set:
        return False
    for u in alive:
        pu = perm[u]
        au = adj[u]
        apu = adj[pu]
        if len(au) != len(apu):
            return False
        for v in au:
            if perm[v] not in apu:
                return False
    return True


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    N = int(instance["N"])
    w = int(instance["w"])
    d_min = int(instance["d_min"])
    M = int(instance["M"])
    forbid_pairs = instance.get("forbid_pairs", [])

    if M <= 0:
        return 1, [[1]], {"trivial": "empty"}
    if w < 0 or w > N or (M >= 2 and 2 * w < d_min):
        return 1, [[1], [-1]], {"trivial": "unsat"}
    if N == 0:
        return 1, [[1]], {"trivial": "zero_len", "M": M}

    cnf = _CNF()
    x = [[cnf.new_var() for _ in range(N)] for _ in range(M)]
    meta = {"x": x}

    if w == 0:
        for c in range(M):
            for i in range(N):
                cnf.add([-x[c][i]])
        return cnf.nvars, cnf.clauses, meta

    dead = [False] * N
    raw_adj = [set() for _ in range(N)]
    for pair in forbid_pairs:
        u, v = int(pair[0]), int(pair[1])
        if u == v:
            dead[u] = True
        else:
            raw_adj[u].add(v)
            raw_adj[v].add(u)

    # Sound iterative peeling: remove vertices unable to extend to weight w
    has_edges = any(raw_adj[i] for i in range(N))
    changed = True
    while changed:
        changed = False
        alive_now = {i for i in range(N) if not dead[i]}
        for i in sorted(alive_now):
            non_nbr = alive_now - raw_adj[i] - {i}
            if len(non_nbr) < w - 1:
                dead[i] = True
                changed = True
            elif has_edges and w >= 2 and len(alive_now) <= 96:
                if len(_greedy_clique_partition(non_nbr, raw_adj)) < w - 1:
                    dead[i] = True
                    changed = True

    alive = [i for i in range(N) if not dead[i]]
    alive_set = set(alive)
    adj = {u: (raw_adj[u] & alive_set) for u in alive}

    for i in range(N):
        if dead[i]:
            for c in range(M):
                cnf.add([-x[c][i]])

    edges = []
    for u in alive:
        for v in adj[u]:
            if u < v:
                edges.append((u, v))
                for c in range(M):
                    cnf.add([-x[c][u], -x[c][v]])

    if len(alive) < w:
        row_lits = [x[0][i] for i in alive]
        for _ in range(w - len(alive)):
            d = cnf.new_var()
            cnf.add([-d])
            row_lits.append(d)
        _exact_k(cnf, row_lits, w)
        return cnf.nvars, cnf.clauses, meta

    # Clique-lifted exact-w row cardinality
    cliques = _greedy_clique_partition(alive, adj)
    for c in range(M):
        z_row = []
        for clq in cliques:
            if len(clq) == 1:
                z_row.append(x[c][clq[0]])
            else:
                z = cnf.new_var()
                for u in clq:
                    cnf.add([-x[c][u], z])
                cnf.add([-z] + [x[c][u] for u in clq])
                z_row.append(z)
        if len(z_row) < w:
            for _ in range(w - len(z_row)):
                d = cnf.new_var()
                cnf.add([-d])
                z_row.append(d)
        _exact_k(cnf, z_row, w)

    if len(cliques) < w:
        return cnf.nvars, cnf.clauses, meta

    # Pairwise distance & graph-aware Johnson column bounds
    K = (2 * w - d_min) // 2
    if M >= 2 and d_min >= 1:
        jb_cache = {}

        def johnson(n, wt, k):
            if wt < 0 or wt > n or k < 0:
                return 0
            if wt == 0:
                return 1
            if k == 0:
                return min(M, n // wt)
            if k >= wt:
                return M
            key = (n, wt, k)
            if key in jb_cache:
                return jb_cache[key]
            ub = min(M, (n * johnson(n - 1, wt - 1, k - 1)) // wt)
            if ub > 1:
                denom = wt * wt - n * k
                if denom > 0:
                    ub = min(ub, (n * (wt - k)) // denom)
                for s in range(2, min(ub, 200) + 1):
                    sw = s * wt
                    q, r = divmod(sw, n)
                    if r * (q + 1) * q + (n - r) * q * (q - 1) > s * (s - 1) * k:
                        ub = s - 1
                        break
            jb_cache[key] = ub
            return ub

        non_nbr = {u: (alive_set - adj[u] - {u}) for u in alive}
        U = {}
        pair_ub = {}
        if K == 0:
            for u in alive:
                U[u] = 1
        elif K == 1:
            for u in alive:
                U[u] = min(M, len(non_nbr[u]) // (w - 1))
        else:
            masks = {}
            for u in alive:
                m_u = 0
                for v in non_nbr[u]:
                    m_u |= 1 << v
                masks[u] = m_u
                U[u] = johnson(len(non_nbr[u]), w - 1, K - 1)
            for idx_i, u in enumerate(alive):
                for v in alive[idx_i + 1:]:
                    if v not in adj[u]:
                        common = _popcnt(masks[u] & masks[v])
                        pair_ub[(u, v)] = johnson(common, w - 2, K - 2)
            for _ in range(4):
                upd = False
                for u in alive:
                    tot = 0
                    for v in non_nbr[u]:
                        pub = pair_ub[(u, v)] if u < v else pair_ub[(v, u)]
                        tot += U[v] if U[v] < pub else pub
                    nu = tot // (w - 1)
                    if nu < U[u]:
                        U[u] = nu
                        upd = True
                if not upd:
                    break

        S = sum(U[u] for u in alive) - M * w
        if K == 0:
            if S <= 20:
                u_bits = []
                for u in alive:
                    u_bits.append(_build_tot(cnf, [x[c][u] for c in range(M)], 1, True)[0])
                if S < 0:
                    for _ in range(-S):
                        d = cnf.new_var()
                        cnf.add([-d])
                        u_bits.append(d)
                    _exact_k(cnf, u_bits, M * w)
                elif S == 0:
                    for v in u_bits:
                        cnf.add([v])
                else:
                    _at_most(cnf, [-v for v in u_bits], S)
            else:
                for u in alive:
                    _at_most(cnf, [x[c][u] for c in range(M)], 1)
        else:
            allowed_pairs = [
                (u, v) for idx_i, u in enumerate(alive) for v in alive[idx_i + 1:] if v not in adj[u]
            ]
            if K == 1 and len(allowed_pairs) * (4 * M) < (M * (M - 1) // 2) * (len(alive) + 3 * len(cliques)):
                for u, v in allowed_pairs:
                    ps = []
                    for c in range(M):
                        p = cnf.new_var()
                        cnf.add([-x[c][u], -x[c][v], p])
                        ps.append(p)
                    _at_most(cnf, ps, 1)
            else:
                for a in range(M):
                    for b in range(a + 1, M):
                        ys = []
                        for clq in cliques:
                            y = cnf.new_var()
                            for u in clq:
                                cnf.add([-x[a][u], -x[b][u], y])
                            ys.append(y)
                        _at_most(cnf, ys, K)

            # Column-sum bounds & double-counting slack constraint
            if any(U[u] < M for u in alive):
                max_u = max(U[u] for u in alive)
                B = sum(min(U[u], S) for u in alive) if S > 0 else 0
                use_slack = (S < 0 and max_u <= 32) or (0 <= S <= 12 and B * max(1, S) <= 1200 and max_u <= 24)
                if use_slack:
                    slack_lits = []
                    all_u = []
                    for u in alive:
                        if U[u] == 0:
                            for c in range(M):
                                cnf.add([-x[c][u]])
                            continue
                        col_u = _build_tot(cnf, [x[c][u] for c in range(M)], U[u], True)
                        if S < 0:
                            all_u.extend(col_u)
                        else:
                            li = max(0, U[u] - S)
                            if li >= 1:
                                cnf.add([col_u[li - 1]])
                            for k_idx in range(li, U[u]):
                                slack_lits.append(-col_u[k_idx])
                    if S < 0:
                        for _ in range(-S):
                            d = cnf.new_var()
                            cnf.add([-d])
                            all_u.append(d)
                        _exact_k(cnf, all_u, M * w)
                    elif S >= 1:
                        _at_most(cnf, slack_lits, S)
                else:
                    for u in alive:
                        col = [x[c][u] for c in range(M)]
                        if U[u] == 0:
                            for v in col:
                                cnf.add([-v])
                        elif U[u] < M:
                            _at_most(cnf, col, U[u])
                        if S >= 0 and U[u] - S >= 1:
                            _at_most(cnf, [-v for v in col], M - (U[u] - S))

            # Tight pairwise column-pair bounds for K >= 2
            if K >= 2 and len(allowed_pairs) * M <= 4000:
                for u, v in allowed_pairs:
                    pub = pair_ub[(u, v)]
                    if pub < min(U[u], U[v]) and pub <= 8:
                        ps = []
                        for c in range(M):
                            p = cnf.new_var()
                            cnf.add([-x[c][u], -x[c][v], p])
                            ps.append(p)
                        _at_most(cnf, ps, pub)

    # Provably sound global val_pi-maximizer symmetry breaking
    false_grp, true_grp = {}, {}
    for u in alive:
        false_grp.setdefault(frozenset(adj[u]), []).append(u)
        true_grp.setdefault(frozenset(adj[u] | {u}), []).append(u)
    used = set()
    twin_classes = []
    for grp in list(false_grp.values()) + list(true_grp.values()):
        if len(grp) >= 2 and grp[0] not in used:
            grp.sort()
            twin_classes.append(grp)
            used.update(grp)
    for u in alive:
        if u not in used:
            twin_classes.append([u])

    def is_iso_clique(cls):
        return len(cls) >= 2 and len(adj[cls[0]]) == len(cls) - 1 and cls[1] in adj[cls[0]]

    twin_classes.sort(key=lambda cls: (-len(cls), 0 if is_iso_clique(cls) else 1, len(adj[cls[0]]), cls[0]))
    pi = [u for cls in twin_classes for u in cls]

    for c in range(M - 1):
        _lex_ge(cnf, [x[c][u] for u in pi], [x[c + 1][u] for u in pi], strict=(d_min >= 1))

    for cls in twin_classes:
        for idx in range(len(cls) - 1):
            u, v = cls[idx], cls[idx + 1]
            _lex_ge(cnf, [x[c][u] for c in range(M)], [x[c][v] for c in range(M)], strict=False)

    if len(twin_classes) == 1:
        for idx, u in enumerate(pi):
            cnf.add([x[0][u]] if idx < w else [-x[0][u]])
    else:
        for idx in range(len(twin_classes) - 1):
            b1, b2 = twin_classes[idx], twin_classes[idx + 1]
            if len(b1) == len(b2) and is_iso_clique(b1) and is_iso_clique(b2):
                _lex_ge(
                    cnf,
                    [x[c][u] for c in range(M) for u in b1],
                    [x[c][v] for c in range(M) for v in b2],
                    strict=False,
                )
        if len(alive) <= 64 and edges:
            cls_id = {u: idx for idx, cls in enumerate(twin_classes) for u in cls}
            auts = []
            for mode in (0, 1):
                for sh in range(1 if mode == 0 else 0, N):
                    perm = {u: ((u + sh) % N if mode == 0 else (sh - u) % N) for u in alive}
                    if any(cls_id[perm[u]] != cls_id[u] for u in alive if perm[u] in alive_set):
                        if _is_aut(perm, alive, alive_set, adj):
                            auts.append(perm)
            auts.sort(key=lambda p: (0 if p[pi[0]] != pi[0] else 1, p[pi[0]]))
            for perm in auts[:32]:
                _lex_ge(cnf, [x[0][u] for u in pi], [x[0][perm[u]] for u in pi], strict=False)

    return cnf.nvars, cnf.clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    tag = meta.get("trivial")
    if tag == "empty" or tag == "unsat":
        return {"codewords": []}
    if tag == "zero_len":
        return {"codewords": [[] for _ in range(meta["M"])]}
    pos = {lit for lit in model_lits if lit > 0}
    return {"codewords": [[1 if v in pos else 0 for v in row] for row in meta["x"]]}
