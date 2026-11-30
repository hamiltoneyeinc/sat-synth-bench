"""covering_const_wt: graph-constrained constant-weight binary codes -> CNF (stdlib only).

Two weight-w words have distance 2w - 2*overlap, so d >= d_min  <=>  overlap <= t = w - ceil(d_min/2).
Core: x[c][i]; exact-w totalizers per row; forbid binaries; overlap constraint as the packing form
(every independent (t+1)-set lies in at most one codeword) or as pairwise overlap counters.
Valid redundant strengthening: graph-aware Johnson bounds (double counting over independent subsets)
per coordinate / small subset, a global counter (sum of column counts == M*w), row lex order and
column lex inside twin classes of the forbid graph (double-lex keeps the row-major lex-max member).
"""
import sys


def encode(instance):
    sys.setrecursionlimit(max(20000, sys.getrecursionlimit()))
    N = max(0, int(instance.get("N", 0)))
    w = int(instance.get("w", 0))
    d = int(instance.get("d_min", 0))
    M = int(instance.get("M", 0))
    dead, raw = set(), set()
    for p in instance.get("forbid_pairs") or []:
        i, j = int(p[0]), int(p[1])
        if not (0 <= i < N and 0 <= j < N):
            continue
        if i == j:
            dead.add(i)
        else:
            raw.add((min(i, j), max(i, j)))
    live = [i for i in range(N) if i not in dead]
    n = len(live)
    meta = {"N": N, "M": M, "live": live, "triv": True}
    t = w - (d + 1) // 2  # maximum allowed overlap of two codewords
    if M == 0 or (M > 0 and w == 0 and (M == 1 or t >= 0)):
        return 1, [[1]], meta  # trivially satisfiable (decode returns all-zero words)
    if M < 0 or w <= 0 or w > n or (t < 0 and M >= 2):
        return 1, [[1], [-1]], meta  # degenerate: no weight-w word / distance unreachable
    meta["triv"] = False
    pos = {co: k for k, co in enumerate(live)}
    adjm, edges = [0] * n, []
    for (i, j) in sorted(raw):
        if i in pos and j in pos:
            a, b = pos[i], pos[j]
            edges.append((a, b))
            adjm[a] |= 1 << b
            adjm[b] |= 1 << a
    clauses = []
    add = clauses.append
    nv, memo = [M * n], {}

    def new():
        nv[0] += 1
        return nv[0]

    def pc(v):
        return bin(v).count("1")

    def merge(a, b, cap, both):
        # unary counters a, b -> o with o[s-1] <=> (count >= s), s <= min(len(a)+len(b), cap)
        p, q = len(a), len(b)
        r = min(p + q, cap)
        o = [new() for _ in range(r)]
        for i in range(p + 1):
            for j in range(q + 1):
                s = i + j
                if s > r:
                    break
                if s >= 1:  # a>=i & b>=j -> o>=s
                    cl = [o[s - 1]]
                    if i:
                        cl.append(-a[i - 1])
                    if j:
                        cl.append(-b[j - 1])
                    add(cl)
                if both and s < r:  # o>=s+1 -> a>=i+1 | b>=j+1
                    cl = [-o[s]]
                    if i < p:
                        cl.append(a[i])
                    if j < q:
                        cl.append(b[j])
                    add(cl)
        return o

    def tot(lits, cap, both):
        if len(lits) <= 1:
            return list(lits)
        h = len(lits) // 2
        return merge(tot(lits[:h], cap, both), tot(lits[h:], cap, both), cap, both)

    def atmost(lits, k):
        m = len(lits)
        if k >= m:
            return
        if k <= 0:
            for l in lits:
                add([-l])
        elif k > 1:
            add([-tot(lits, k + 1, False)[k]])
        elif m <= 5:
            for i in range(m):
                for j in range(i + 1, m):
                    add([-lits[i], -lits[j]])
        else:  # ladder AMO
            s = 0
            for i in range(m):
                l = lits[i]
                if s:
                    add([-l, -s])
                if i < m - 1:
                    ns = new()
                    add([-l, ns])
                    if s:
                        add([-s, ns])
                    s = ns

    def lex(A, B, strict):
        # A >=lex B (A >lex B if strict); index 0 is most significant
        pre = []
        m = len(A)
        for j in range(m):
            a, b = A[j], B[j]
            if j == m - 1:
                if strict:
                    add(pre + [a])
                    add(pre + [-b])
                else:
                    add(pre + [a, -b])
                break
            add(pre + [a, -b])
            f = new()  # f: prefixes equal through position j
            add(pre + [-a, -b, f])
            add(pre + [a, b, f])
            pre = [-f]

    def P(nn, ww, tt):
        # Johnson upper bound on #distinct ww-subsets of an nn-set with pairwise intersections <= tt
        if ww < 0 or ww > nn:
            return 0
        if tt < 0:
            return 1
        if tt >= ww:
            return 1 << 60
        key = (nn, ww, tt)
        if key not in memo:
            b = nn * P(nn - 1, ww - 1, tt - 1) // ww
            if nn > ww:
                b = min(b, nn * P(nn - 1, ww, tt) // (nn - ww))
            memo[key] = b
        return memo[key]

    X = [[c * n + i + 1 for i in range(n)] for c in range(M)]
    cols = [[X[c][i] for c in range(M)] for i in range(n)]
    for (a, b) in edges:
        for c in range(M):
            add([-X[c][a], -X[c][b]])
    for c in range(M):  # exact weight w
        o = tot(X[c], min(n, w + 1), True)
        add([o[w - 1]])
        if n > w:
            add([-o[w]])
    dist = M >= 2 and t < w
    for c in range(M - 1):  # row symmetry
        lex(X[c], X[c + 1], dist)
    groups = {}  # twin coordinates (false twins / true twins) are interchangeable
    for i in range(n):
        groups.setdefault((0, adjm[i]), []).append(i)
        groups.setdefault((1, adjm[i] | (1 << i)), []).append(i)
    for g in groups.values():
        for k in range(len(g) - 1):
            lex(cols[g[k]], cols[g[k + 1]], False)
    if not dist:
        return nv[0], clauses, meta

    # lv[s-1] = all independent s-subsets (last, neighbour mask, parent index, member mask)
    budget = max(200000, M * (M - 1) * n * (2 * t + 4))
    lv = [[(i, adjm[i], i, 1 << i) for i in range(n)]]
    for s in range(2, t + 2):
        unit = M * (6 if s == t + 1 else 4 + min(P(n - s, w - s, t - s), M))
        nxt = []
        for pi, (last, nb, _, mk) in enumerate(lv[-1]):
            for j in range(last + 1, n):
                if not (nb >> j) & 1:
                    nxt.append((j, nb | adjm[j], pi, mk | (1 << j)))
            if len(nxt) * unit > budget:
                break
        if len(nxt) * unit > budget:
            break
        budget -= unit * len(nxt)
        lv.append(nxt)
    # bnd[s-1][k]: upper bound on #codewords containing the k-th independent s-set T.  Bottom-up
    # double counting: (w-s) * #(codewords containing T) = sum over j of #(codewords containing T+j).
    L = len(lv)
    bnd = [None] * L
    bnd[L - 1] = [min(M, P(n - L - pc(e[1]), w - L, t - L)) for e in lv[L - 1]]
    for s in range(L - 1, 0, -1):
        idx = {e[3]: k for k, e in enumerate(lv[s - 1])}
        S = [0] * len(lv[s - 1])
        for e, b in zip(lv[s], bnd[s]):
            r = e[3]
            while b and r:
                low = r & -r
                S[idx[e[3] ^ low]] += b
                r ^= low
        bnd[s - 1] = [min(M, P(n - s - pc(e[1]), w - s, t - s), S[k] // (w - s))
                      for k, e in enumerate(lv[s - 1])]

    # level 1: per-coordinate upper / lower bounds, plus global double counting.  Lower bounds:
    # w * #(codewords avoiding i) = sum over j != i of #(codewords avoiding i and containing j),
    # and #(codewords containing i) = M*w - sum over j != i of #(codewords containing j).
    U, tw, B0 = P(n - 1, w, t), M * w, sum(bnd[0])
    c1 = [[P(n - 2 - pc(adjm[j]) + e, w - 1, t - 1) for e in (0, 1)] for j in range(n)]
    leaves, glob = [], True
    for i in range(n):
        k, ai = bnd[0][i], adjm[i]
        u = sum(min(bnd[0][j], c1[j][(ai >> j) & 1]) for j in range(n) if j != i) // w
        lo = max(M - min(U, u), tw - (B0 - k))  # coordinate i lies in at least lo codewords
        if k >= M and lo < 1:
            glob = False
            continue
        o = tot(cols[i], min(M, k + 1), True)
        if k < M:
            add([-o[k]])
        if lo >= 1:
            add([o[min(lo, len(o)) - 1]])
        leaf = o[:k] if k < M else o
        if leaf:
            leaves.append(leaf)
    K = sum(len(l) for l in leaves)
    if glob and K < tw:  # sum of column counts must equal M*w but cannot reach it
        add([1])
        add([-1])
    elif glob:
        need = tw
        if K - tw < tw:  # count the smaller side: total slack below the column caps == K - tw
            need = K - tw
            leaves = [[-x for x in reversed(l)] for l in leaves]
        if K * (need + 1) <= 90000:
            while len(leaves) > 1:
                nx = [merge(leaves[i], leaves[i + 1], need + 1, True)
                      for i in range(0, len(leaves) - 1, 2)]
                if len(leaves) & 1:
                    nx.append(leaves[-1])
                leaves = nx
            if need:
                add([leaves[0][need - 1]])
            if len(leaves[0]) > need:
                add([-leaves[0][need]])
    if t == 0:
        return nv[0], clauses, meta  # column bounds (<=1) are the full constraint

    # levels 2..D: z[c][T] <=> T inside codeword c, bounded per T (level t+1 = exact packing form)
    D = 0
    for s in range(2, L + 1):
        if s == t + 1 or any(b < M for b in bnd[s - 1]):
            D = s
    zprev = cols
    for s in range(2, D + 1):
        zcur = []
        for (j, _, pi, _), k in zip(lv[s - 1], bnd[s - 1]):
            zl, xs, zs = zprev[pi], cols[j], []
            if s == D and (k <= 0 or k >= M):  # last level: no auxiliary variables needed
                for c in range(M if k <= 0 else 0):
                    add([-zl[c], -xs[c]])
                continue
            for c in range(M):
                z = new()
                add([-zl[c], -xs[c], z])
                add([-z, zl[c]])
                add([-z, xs[c]])
                zs.append(z)
            atmost(zs, k)
            zcur.append(zs)
        zprev = zcur
    if D != t + 1:  # packing level not reached: pairwise overlap counters
        for a in range(M):
            for b in range(a + 1, M):
                ys = []
                for i in range(n):
                    y = new()
                    add([-X[a][i], -X[b][i], y])
                    ys.append(y)
                add([-tot(ys, t + 1, False)[t]])
    return nv[0], clauses, meta


def decode(model_lits, instance, meta):
    N, M, live = int(meta["N"]), int(meta["M"]), list(meta["live"])
    n = len(live)
    cw = [[0] * N for _ in range(max(M, 0))]
    if not meta.get("triv"):
        true = set(l for l in model_lits if l > 0)
        for c in range(M):
            for i, co in enumerate(live):
                if c * n + i + 1 in true:
                    cw[c][co] = 1
    return {"codewords": cw}
