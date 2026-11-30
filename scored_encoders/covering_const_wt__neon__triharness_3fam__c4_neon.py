"""SAT encoder for covering_const_wt (graph-constrained constant-weight codes)."""

from itertools import combinations
from math import comb, isqrt

_popcnt = int.bit_count if hasattr(int, "bit_count") else (lambda v: bin(v).count("1"))


class _CNF:
    def __init__(self):
        self.nvars = 0
        self.clauses = []

    def new_var(self):
        self.nvars += 1
        return self.nvars

    def new_vars(self, count):
        start = self.nvars + 1
        self.nvars += count
        return list(range(start, start + count))

    def add(self, clause):
        self.clauses.append(clause)

    def fail(self):
        v = self.new_var()
        self.clauses.append([v])
        self.clauses.append([-v])

    def tot(self, lits, cap, bidir):
        n = len(lits)
        if n == 0:
            return []
        if n == 1:
            return [lits[0]]
        mid = n // 2
        L = self.tot(lits[:mid], cap, bidir)
        R = self.tot(lits[mid:], cap, bidir)
        nl, nr = len(L), len(R)
        np = min(nl + nr, cap)
        P = self.new_vars(np)
        add = self.clauses.append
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
                    add(cl)
                else:
                    add([la, -R[b - 1]])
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
                    add(cl)
        return P

    def at_most(self, lits, k):
        n = len(lits)
        if k < 0:
            self.fail()
            return
        if k >= n:
            return
        add = self.clauses.append
        if k == 0:
            for v in lits:
                add([-v])
            return
        if k == n - 1:
            add([-v for v in lits])
            return
        if k == 1:
            if n <= 5:
                for a, b in combinations(lits, 2):
                    add([-a, -b])
            elif n >= 32:
                side = isqrt(n - 1) + 1
                groups = self.new_vars((n + side - 1) // side)
                slots = self.new_vars(side)
                for i, v in enumerate(lits):
                    g, s = divmod(i, side)
                    add([-v, groups[g]])
                    add([-v, slots[s]])
                self.at_most(groups, 1)
                self.at_most(slots, 1)
            else:
                last = lits[0]
                for v in lits[1:-1]:
                    c = self.new_var()
                    add([-last, c])
                    add([-v, c])
                    add([-last, -v])
                    last = c
                add([-last, -lits[-1]])
            return
        mid = n // 2
        L = self.tot(lits[:mid], k, False)
        R = self.tot(lits[mid:], k, False)
        nl, nr = len(L), len(R)
        for a in range(1, nl + 1):
            b = k + 1 - a
            if 1 <= b <= nr:
                add([-L[a - 1], -R[b - 1]])

    def exact_k(self, lits, k):
        n = len(lits)
        if k < 0 or k > n:
            self.fail()
            return
        if k > n - k:
            lits = [-v for v in lits]
            k = n - k
        if k == 0:
            for v in lits:
                self.clauses.append([-v])
            return
        if k == 1:
            self.clauses.append(list(lits))
            self.at_most(lits, 1)
            return
        mid = n // 2
        L = self.tot(lits[:mid], k, True)
        R = self.tot(lits[mid:], k, True)
        nl, nr = len(L), len(R)
        add = self.clauses.append
        for a in range(1, nl + 1):
            b = k + 1 - a
            if 1 <= b <= nr:
                add([-L[a - 1], -R[b - 1]])
        for a in range(nl + 1):
            b = k - 1 - a
            if 0 <= b <= nr:
                cl = []
                if a < nl:
                    cl.append(L[a])
                if b < nr:
                    cl.append(R[b])
                add(cl)

    def lex_ge(self, A, B, strict=False):
        pairs = [(a, b) for a, b in zip(A, B) if a != b]
        if not pairs:
            if strict:
                self.fail()
            return
        add = self.clauses.append
        a0, b0 = pairs[0]
        if len(pairs) == 1:
            if strict:
                add([a0])
                add([-b0])
            else:
                add([a0, -b0])
            return
        add([a0, -b0])
        p = self.new_var()
        add([a0, p])
        add([-b0, p])
        for a, b in pairs[1:-1]:
            np = self.new_var()
            add([-p, a, -b])
            add([-p, a, np])
            add([-p, -b, np])
            p = np
        al, bl = pairs[-1]
        if strict:
            add([-p, al])
            add([-p, -bl])
        else:
            add([-p, al, -bl])


def _clique_partition(nodes, adj):
    rem = set(nodes)
    cliques = []
    while rem:
        v = min(rem, key=lambda u: (-len(adj[u] & rem), u))
        clq = [v]
        rem.remove(v)
        cand = adj[v] & rem
        while cand:
            u = min(cand, key=lambda z: (-len(adj[z] & cand), z))
            clq.append(u)
            rem.remove(u)
            cand &= adj[u]
        cliques.append(clq)
    return cliques


def _is_aut(perm, adj):
    nl = len(adj)
    if len(perm) != nl or len(set(perm)) != nl:
        return False
    for u in range(nl):
        pu = perm[u]
        au, apu = adj[u], adj[pu]
        if len(au) != len(apu):
            return False
        for v in au:
            if perm[v] not in apu:
                return False
    return True


def _emit_col_bounds(cnf, mat, caps, lows, target_sum):
    r = len(mat)
    nl = len(caps)
    if r == 0 or nl == 0:
        return
    S = sum(caps) - target_sum
    if S < 0 or any(lows[u] > caps[u] for u in range(nl)):
        cnf.fail()
        return
    lows = [max(lows[u], caps[u] - S) for u in range(nl)]
    if S == 0:
        for u in range(nl):
            cnf.exact_k([row[u] for row in mat], caps[u])
        return
    if all(caps[u] == r and lows[u] == 0 for u in range(nl)):
        return
    max_cap = max(caps)
    num_slacks = sum(caps[u] - lows[u] for u in range(nl))
    use_slack = (
        S <= 20 and max_cap <= 28 and r <= 128
        and num_slacks * S <= 4000 and r * sum(caps) <= 150000
    )
    if use_slack:
        slack_lits = []
        for u in range(nl):
            col = [row[u] for row in mat]
            cap, lo = caps[u], lows[u]
            if lo == cap:
                cnf.exact_k(col, cap)
            else:
                col_u = cnf.tot(col, cap, True)
                if lo >= 1:
                    cnf.add([col_u[lo - 1]])
                slack_lits.extend(-col_u[m] for m in range(lo, cap))
        cnf.at_most(slack_lits, S)
    else:
        for u in range(nl):
            col = [row[u] for row in mat]
            cap, lo = caps[u], lows[u]
            if lo == cap:
                cnf.exact_k(col, cap)
            else:
                if cap < r:
                    cnf.at_most(col, cap)
                if lo > 0:
                    cnf.at_most([-v for v in col], r - lo)


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    N = int(instance["N"])
    w = int(instance["w"])
    d_min = int(instance["d_min"])
    M = int(instance["M"])
    forbid_pairs = instance.get("forbid_pairs") or []

    unsat_meta = {"N": max(N, 0), "M": max(M, 0), "alive": [], "complement": False}
    if N < 0 or M < 0:
        return 1, [[1], [-1]], unsat_meta
    if M == 0:
        return 1, [[1]], {"N": N, "M": 0, "alive": [], "complement": False}
    if w < 0 or w > N or (M >= 2 and d_min > 2 * min(w, N - w)):
        return 1, [[1], [-1]], unsat_meta
    if N == 0:
        return 1, [[1]], {"N": 0, "M": M, "alive": [], "complement": False}

    cnf = _CNF()
    if w == 0:
        for _ in range(M):
            for v in cnf.new_vars(N):
                cnf.add([-v])
        return cnf.nvars, cnf.clauses, {"N": N, "M": M, "alive": list(range(N)), "complement": False}

    dead = [False] * N
    raw_adj = [set() for _ in range(N)]
    for pair in forbid_pairs:
        u, v = int(pair[0]), int(pair[1])
        if 0 <= u < N and 0 <= v < N:
            if u == v:
                dead[u] = True
            else:
                raw_adj[u].add(v)
                raw_adj[v].add(u)

    has_edges = any(raw_adj[i] for i in range(N))
    changed = True
    while changed:
        changed = False
        alive_now = {i for i in range(N) if not dead[i]}
        for i in sorted(alive_now):
            non_nbr = alive_now - raw_adj[i] - {i}
            if len(non_nbr) < w - 1 or (
                has_edges and w >= 2 and len(alive_now) <= 96
                and len(_clique_partition(non_nbr, raw_adj)) < w - 1
            ):
                dead[i] = True
                changed = True

    alive = [i for i in range(N) if not dead[i]]
    nl = len(alive)
    if nl < w:
        if nl == 0:
            return 1, [[1], [-1]], unsat_meta
        rows = [cnf.new_vars(nl) for _ in range(M)]
        cnf.exact_k(rows[0], w)
        return cnf.nvars, cnf.clauses, {"N": N, "M": M, "alive": alive, "complement": False}

    orig_to_loc = {orig: idx for idx, orig in enumerate(alive)}
    adj = [{orig_to_loc[v] for v in raw_adj[orig] if v in orig_to_loc} for orig in alive]
    edges = [(u, v) for u in range(nl) for v in sorted(adj[u]) if u < v]

    jb_cache = {}

    def johnson(n, wt, k):
        if wt < 0 or wt > n or k < 0:
            return 0
        if wt == 0:
            return 1
        if k >= wt:
            return M
        if wt == n:
            return 1
        if k == 0:
            return min(M, n // wt)
        key = (n, wt, k)
        if key in jb_cache:
            return jb_cache[key]
        ub = min(
            M,
            (n * johnson(n - 1, wt - 1, k - 1)) // wt,
            (n * johnson(n - 1, wt, k)) // (n - wt),
        )
        if ub > 1:
            denom = wt * wt - n * k
            if denom > 0:
                ub = min(ub, (n * (wt - k)) // denom)
            for s in range(2, min(ub, 256) + 1):
                q, rem = divmod(s * wt, n)
                if rem * (q + 1) * q + (n - rem) * q * (q - 1) > s * (s - 1) * k:
                    ub = s - 1
                    break
        jb_cache[key] = ub
        return ub

    sl = nl - 1 if nl >= 2 else nl
    strict = d_min >= 1
    delta = (d_min + 1) // 2 if strict else 0

    if not edges:
        comp = w > nl - w
        k = nl - w if comp else w
        t = k - delta
        rows = [cnf.new_vars(nl) for _ in range(M)]
        meta = {"N": N, "M": M, "alive": alive, "complement": comp}
        if M >= 2 and strict and t < 0:
            cnf.fail()
            return cnf.nvars, cnf.clauses, meta
        anchors = [frozenset(range(k))]
        if M >= 2 and strict:
            anchors.append(frozenset(range(t)) | frozenset(range(k, 2 * k - t)))
        for row, sup in zip(rows, anchors):
            for c, v in enumerate(row):
                cnf.add([v] if c in sup else [-v])
        free = rows[len(anchors):]
        for row in free:
            cnf.exact_k(row, k)
        for a, b in zip(free, free[1:]):
            cnf.lex_ge(a[:sl], b[:sl], strict)
        if free:
            blocks = {}
            for c in range(nl):
                blocks.setdefault(tuple(c in sup for sup in anchors), []).append(c)
            for grp in blocks.values():
                for a, b in zip(grp, grp[1:]):
                    cnf.lex_ge([row[a] for row in free], [row[b] for row in free], False)
        r = len(free)
        if M >= 2 and strict and r:
            if t > 0:
                for sup in anchors:
                    cols = sorted(sup)
                    for row in free:
                        cnf.at_most([row[c] for c in cols], t)
                if r >= 2 and t < k - 1:
                    if t <= 2 and nl <= (20 if t == 2 else 80) and 8 * comb(nl, t + 1) < (r - 1) * (nl + 2 * t * (nl - t)):
                        for sub in combinations(range(nl), t + 1):
                            if any(sup.issuperset(sub) for sup in anchors):
                                continue
                            used = cnf.new_vars(r)
                            for row, y in zip(free, used):
                                cnf.add([-row[c] for c in sub] + [y])
                            cnf.at_most(used, 1)
                    else:
                        for a, b in combinations(free, 2):
                            ov = cnf.new_vars(nl)
                            for x1, x2, y in zip(a, b, ov):
                                cnf.add([-x1, -x2, y])
                            cnf.at_most(ov, t)
            U_val = 1 if t == 0 else johnson(nl - 1, k - 1, t - 1)
            L_all = max(0, M - johnson(nl - 1, k, t))
            caps, lows = [], []
            for c in range(nl):
                fx = sum(c in sup for sup in anchors)
                caps.append(min(r, max(0, U_val - fx)))
                lows.append(max(0, L_all - fx))
            _emit_col_bounds(cnf, free, caps, lows, r * k)
        return cnf.nvars, cnf.clauses, meta

    rows = [cnf.new_vars(nl) for _ in range(M)]
    meta = {"N": N, "M": M, "alive": alive, "complement": False}
    for u, v in edges:
        for row in rows:
            cnf.add([-row[u], -row[v]])

    cliques = _clique_partition(range(nl), adj)
    for row in rows:
        z_row = []
        for clq in cliques:
            if len(clq) == 1:
                z_row.append(row[clq[0]])
            else:
                z = cnf.new_var()
                for u in clq:
                    cnf.add([-row[u], z])
                cnf.add([-z] + [row[u] for u in clq])
                z_row.append(z)
        cnf.exact_k(z_row, w)
    if len(cliques) < w:
        return cnf.nvars, cnf.clauses, meta

    twin_classes = []
    for u in range(nl):
        for cls in twin_classes:
            r0 = cls[0]
            if adj[r0] - {u} == adj[u] - {r0}:
                cls.append(u)
                break
        else:
            twin_classes.append([u])

    def is_iso_clique(cls):
        return len(cls) >= 2 and len(adj[cls[0]]) == len(cls) - 1 and cls[1] in adj[cls[0]]

    twin_classes.sort(key=lambda cls: (-len(cls), 0 if is_iso_clique(cls) else 1, len(adj[cls[0]]), cls[0]))
    pi = [u for cls in twin_classes for u in cls]
    cls_id = [0] * nl
    for cid, cls in enumerate(twin_classes):
        for u in cls:
            cls_id[u] = cid

    for r in range(M - 1):
        cnf.lex_ge([rows[r][u] for u in pi[:sl]], [rows[r + 1][u] for u in pi[:sl]], strict)
    for cls in twin_classes:
        for u, v in zip(cls, cls[1:]):
            cnf.lex_ge([row[u] for row in rows], [row[v] for row in rows], False)

    if len(twin_classes) == 1:
        for idx, u in enumerate(pi):
            cnf.add([rows[0][u]] if idx < w else [-rows[0][u]])
    else:
        verified_perms = []
        for b1, b2 in zip(twin_classes, twin_classes[1:]):
            if len(b1) == len(b2):
                tau = list(range(nl))
                for u, v in zip(b1, b2):
                    tau[u], tau[v] = v, u
                if _is_aut(tau, adj):
                    verified_perms.append(tau)
                    cnf.lex_ge(
                        [row[u] for row in rows for u in b1],
                        [row[v] for row in rows for v in b2],
                        False,
                    )
        auts = []
        if nl <= 64:
            cands = []
            for sh in range(1, N):
                cands.append(lambda x, s=sh: (x + s) % N)
            for sh in range(N):
                cands.append(lambda x, s=sh: (s - x) % N)
            side = isqrt(N)
            if side * side == N and side >= 2:
                cands.append(lambda x, s=side: (x % s) * s + (x // s))
            seen = set()
            for fn in cands:
                perm = []
                ok = True
                for orig in alive:
                    img = orig_to_loc.get(fn(orig))
                    if img is None:
                        ok = False
                        break
                    perm.append(img)
                if ok and any(cls_id[perm[u]] != cls_id[u] for u in range(nl)):
                    tperm = tuple(perm)
                    if tperm not in seen and _is_aut(perm, adj):
                        seen.add(tperm)
                        auts.append(perm)
                        verified_perms.append(perm)
        orb = set(twin_classes[cls_id[pi[0]]])
        q = list(orb)
        while q:
            cur = q.pop()
            for perm in verified_perms:
                nxt = perm[cur]
                if nxt not in orb:
                    for v in twin_classes[cls_id[nxt]]:
                        if v not in orb:
                            orb.add(v)
                            q.append(v)
        if len(orb) > nl - w:
            cnf.add([rows[0][pi[0]]])
        auts.sort(key=lambda p: (0 if p[pi[0]] != pi[0] else 1, p[pi[0]]))
        for perm in auts[:32]:
            cnf.lex_ge([rows[0][u] for u in pi[:sl]], [rows[0][perm[u]] for u in pi[:sl]], False)

    if M >= 2 and strict:
        K = w - delta
        Kz = (nl - w) - delta
        if K < 0 or Kz < 0:
            cnf.fail()
            return cnf.nvars, cnf.clauses, meta
        all_v = set(range(nl))
        non_nbr = [all_v - adj[u] - {u} for u in range(nl)]
        U = [0] * nl
        pair_ub = {}
        if K == 0:
            U = [1] * nl
        elif K == 1:
            U = [min(M, len(non_nbr[u]) // (w - 1)) for u in range(nl)]
        else:
            masks = [0] * nl
            for u in range(nl):
                m_u = 0
                for v in non_nbr[u]:
                    m_u |= 1 << v
                masks[u] = m_u
                U[u] = johnson(len(non_nbr[u]), w - 1, K - 1)
            for u in range(nl):
                for v in range(u + 1, nl):
                    if v not in adj[u]:
                        pair_ub[(u, v)] = johnson(_popcnt(masks[u] & masks[v]), w - 2, K - 2)
            for _ in range(6):
                upd = False
                for u in range(nl):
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

        allowed_pairs = [(u, v) for u in range(nl) for v in range(u + 1, nl) if v not in adj[u]]
        if 0 < K < w - 1:
            if K == 1 and len(allowed_pairs) * 4 * M <= (M * (M - 1) // 2) * (nl + 3 * len(cliques)):
                for u, v in allowed_pairs:
                    ps = cnf.new_vars(M)
                    for row, p in zip(rows, ps):
                        cnf.add([-row[u], -row[v], p])
                    cnf.at_most(ps, 1)
            elif Kz < K and Kz * (nl - Kz) < K * (len(cliques) - K):
                if Kz == 0:
                    for u in range(nl):
                        cnf.at_most([-row[u] for row in rows], 1)
                else:
                    for a, b in combinations(rows, 2):
                        ys = cnf.new_vars(nl)
                        for x1, x2, y in zip(a, b, ys):
                            cnf.add([x1, x2, y])
                        cnf.at_most(ys, Kz)
            else:
                for a, b in combinations(rows, 2):
                    ys = cnf.new_vars(len(cliques))
                    for clq, y in zip(cliques, ys):
                        for u in clq:
                            cnf.add([-a[u], -b[u], y])
                    cnf.at_most(ys, K)

        L_base = max(0, M - johnson(nl - 1, w, K))
        _emit_col_bounds(cnf, rows, U, [L_base] * nl, M * w)
        if K >= 2 and len(allowed_pairs) * M <= 4000:
            for u, v in allowed_pairs:
                pub = pair_ub[(u, v)]
                if pub < min(U[u], U[v]) and pub <= 8:
                    ps = cnf.new_vars(M)
                    for row, p in zip(rows, ps):
                        cnf.add([-row[u], -row[v], p])
                    cnf.at_most(ps, pub)

    return cnf.nvars, cnf.clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    N, M = int(meta["N"]), int(meta["M"])
    alive, comp = meta["alive"], meta["complement"]
    nl = len(alive)
    pos = {lit for lit in model_lits if lit > 0}
    codewords = []
    for c in range(M):
        word = [0] * N
        base = 1 + c * nl
        for j, coord in enumerate(alive):
            word[coord] = 1 if (((base + j) in pos) != comp) else 0
        codewords.append(word)
    return {"codewords": codewords}
