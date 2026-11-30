"""SAT encoder for graph-constrained constant-weight binary codes (covering_const_wt).

Variables x[r][c]: codeword r has a 1 at live coordinate c; variable 1 is the constant TRUE.
Constraints: forbidden pairs (binary clauses), exact weight w (staircase counter with full
equivalences), pairwise overlap <= t = floor((2w - d_min) / 2), encoded either as "every
independent (t+1)-subset of coordinates lies in at most one codeword" or by per-pair counters.
Implied constraints: coordinates / pairs that fit in no weight-w independent set are removed,
graph-aware Johnson bounds on column sums plus the lower bounds that follow by double counting.
Symmetry breaking: every clause is implied by "the matrix is the row-major lex-minimum of its
orbit under row permutations and forbid-graph automorphisms": (strictly) increasing rows,
column-lex for twin coordinates and lex-leader clauses for explicitly verified automorphisms.
"""
from itertools import combinations
from math import comb


def _johnson(n, w, t):
    """Upper bound on #distinct weight-w words of length n with pairwise overlap <= t (t < w)."""
    if n < w:
        return 0
    if t < 0 or w == 0:
        return 1
    if t == 0:
        return n // w
    b = n * _johnson(n - 1, w - 1, t - 1) // w
    den = w * w - n * t
    return min(b, n * (w - t) // den) if den > 0 else b


def encode(instance):
    N = max(int(instance.get("N", 0)), 0)
    w = int(instance.get("w", 0))
    d = int(instance.get("d_min", 0))
    M = int(instance.get("M", 0))
    meta = {"x": []}
    if M <= 0:
        return (1, [[1]], meta) if M == 0 else (1, [[1], [-1]], meta)

    # ---- forbid graph on live coordinates (a self-pair kills its coordinate)
    adj = [set() for _ in range(N)]
    alive = set(range(N))
    for p in instance.get("forbid_pairs") or []:
        i, j = int(p[0]), int(p[1])
        if 0 <= i < N and 0 <= j < N:
            if i == j:
                alive.discard(i)
            else:
                adj[i].add(j)
                adj[j].add(i)
    for u in range(N):
        adj[u] = adj[u] & alive if u in alive else set()
    # ---- sound pruning: a coordinate (pair) needs w-1 (w-2) further compatible coordinates
    for _ in range(12 if w >= 2 else 0):
        changed = False
        for u in sorted(alive):
            if len(alive) - 1 - len(adj[u]) < w - 1:
                alive.discard(u)
                for v in adj[u]:
                    adj[v].discard(u)
                adj[u] = set()
                changed = True
        order = sorted(alive) if w >= 3 and len(alive) <= 250 else []
        for a, u in enumerate(order):
            for v in order[a + 1:]:
                if v not in adj[u] and len(alive) - len(adj[u] | adj[v]) < w:
                    adj[u].add(v)
                    adj[v].add(u)
                    changed = True
        if not changed:
            break
    live = sorted(alive)
    n = len(live)
    pos = {c: k for k, c in enumerate(live)}
    A = [{pos[v] for v in adj[c]} for c in live]

    clauses, nv = [[1]], [1]

    def new():
        nv[0] += 1
        return nv[0]

    def add(*lits):  # clause with constant folding (1 is TRUE, -1 is FALSE)
        out = []
        for l in lits:
            if l == 1:
                return
            if l != -1:
                out.append(l)
        clauses.append(out or [-1])

    def atmost(prem, k):  # item i is true iff every literal of prem[i] is false
        m = len(prem)
        if k >= m:
            return
        if k < 0:
            clauses.append([-1])
        elif k == 0:
            clauses.extend(list(p) for p in prem)
        elif k == m - 1:
            clauses.append([l for p in prem for l in p])
        elif k == 1 and m <= 5:
            clauses.extend(list(p) + list(q) for p, q in combinations(prem, 2))
        else:
            prev = {}  # prev[j]: at least j of the items seen so far are true
            for idx, p in enumerate(prem):
                p = list(p)
                if k in prev:
                    clauses.append(p + [-prev[k]])
                cur = {}
                for j in range(max(1, k + 1 - (m - idx - 1)), min(idx + 1, k) + 1):
                    v = cur[j] = new()
                    if j in prev:
                        clauses.append([-prev[j], v])
                    clauses.append(p + [v] if j == 1 else p + [-prev[j - 1], v])
                prev = cur

    def lex(P, Q, strict):  # P <=lex Q (index 0 most significant, 0 < 1)
        if not P:
            if strict:
                clauses.append([-1])
            return
        pre, last = [], len(P) - 1
        for k, (a, b) in enumerate(zip(P, Q)):
            if k < last:
                e = new()
                clauses.extend((pre + [-a, b], pre + [-a, e], pre + [b, e]))
                pre = [-e]
            elif strict:
                clauses.extend((pre + [-a], pre + [b]))
            else:
                clauses.append(pre + [-a, b])

    X = [[new() for _ in range(n)] for _ in range(M)]
    meta["x"] = [[row[pos[c]] if c in pos else 0 for c in range(N)] for row in X]
    for row in X:
        for i in range(n):
            clauses.extend([-row[i], -row[j]] for j in sorted(A[i]) if i < j)

    # ---- exact weight w per codeword
    if w < 0 or w > n:
        clauses.append([-1])
    else:
        sv = {}

        def S(i, j):  # at least j ones among the first i coordinates (constants folded)
            if j <= 0 or j <= w - (n - i):
                return 1
            if j > i or j > w:
                return -1
            if (i, j) not in sv:
                sv[(i, j)] = new()
            return sv[(i, j)]

        for row in X:
            sv.clear()
            for i in range(1, n + 1):
                x = row[i - 1]
                for j in range(max(1, w - (n - i)), min(i, w + 1) + 1):
                    s, a, b = S(i, j), S(i - 1, j), S(i - 1, j - 1)
                    add(-a, s)
                    add(-x, -b, s)
                    add(-s, a, x)
                    add(-s, b)

    # ---- pairwise distance: overlap <= t; t < w iff d_min >= 1 (codewords must differ)
    t = (2 * w - d) // 2
    strict = t < w
    hits = t == 0 or (1 <= t <= 3 and comb(n, t + 1) * 3 <= 2 * (M - 1) * n * (t + 1))
    if M >= 2 and t < 0:
        clauses.append([-1])
    elif M >= 2 and t < w - 1 and hits:
        for sub in combinations(range(n), t + 1):
            if not any(b in A[a] for a, b in combinations(sub, 2)):
                atmost([tuple(-row[c] for c in sub) for row in X], 1)
    elif M >= 2 and t < w - 1:
        for ra, rb in combinations(X, 2):
            atmost([(-a, -b) for a, b in zip(ra, rb)], t)

    # ---- row symmetry: increasing rows; distinct codewords differ in >= 2(w-t) positions,
    # so strictly ordered rows already differ within the first n - 2(w-t) + 1 coordinates
    L = max(0, n - 2 * (w - t) + 1) if strict else n
    for ra, rb in zip(X, X[1:]):
        lex(ra[:L], rb[:L], strict)

    # ---- implied Johnson bounds on column sums, and lower bounds by double counting
    if M >= 2 and 0 <= t < w <= n:
        bnd = [min(M, _johnson(n - 1 - len(A[i]), w - 1, t - 1)) for i in range(n)]
        slack = sum(bnd) - M * w
        for i in range(n):
            col, b = [row[i] for row in X], bnd[i]
            if b * (M - b) <= 64 * M and not (t == 0 and w > 1 and b >= 1):
                atmost([(-x,) for x in col], b)
            need = b - slack  # column sums add up to M * w
            if need > 0 and need * (M - need) <= 64 * M:
                atmost([(x,) for x in col], M - need)

    # ---- column symmetry: twins (equal open / closed neighbourhoods) give column-lex
    cls = list(range(n))
    for closed in (False, True):
        seen = {}
        for i in range(n):
            key = frozenset(A[i] | {i} if closed else A[i])
            if key in seen:
                lex([row[seen[key]] for row in X], [row[i] for row in X], False)
                cls[i] = cls[seen[key]]
            seen[key] = i

    # ---- lex-leader clauses for further automorphisms (heuristic search, exact verification)
    budget, gens = [30000], 0

    def auto(i, j):  # try to find an automorphism fixing 0..i-1 and mapping i -> j
        perm, used, left = list(range(i)), set(range(i)), [6 * n + 50]

        def ext(v):
            if v == n:
                return True
            f = j if v == i else perm.index(v) if v in used else v
            nb = [perm[u] for u in A[v] if u < v]
            for c in [f] + [c for c in range(i, n) if c != f and v != i]:
                if c in used or len(A[c]) != len(A[v]):
                    continue
                budget[0] -= 1
                left[0] -= 1
                if budget[0] < 0 or left[0] < 0:
                    return False
                if len(nb) == len(A[c] & used) and all(q in A[c] for q in nb):
                    perm.append(c)
                    used.add(c)
                    if ext(v + 1):
                        return True
                    perm.pop()
                    used.discard(c)
            return False

        return perm if ext(i) else None

    for i in range(n - 1 if n <= 120 else 0):
        orb = {i}
        for j in range(i + 1, n):
            if gens >= 64 or budget[0] < 0:
                break
            if j in orb or cls[j] == cls[i] or len(A[i]) != len(A[j]):
                continue
            p = auto(i, j)
            if p is None or sorted(p) != list(range(n)):
                continue
            if any({p[v] for v in A[u]} != A[p[u]] for u in range(n)):
                continue  # not an automorphism of the forbid graph
            keep = []  # moved points minus the largest point of each cycle (redundant there)
            for c in range(n):
                k, top = p[c], c
                while k != c:
                    top, k = max(top, k), p[k]
                if c != top:
                    keep.append(c)
            rows = X[:max(1, 128 // len(keep))]  # a prefix of the lex-leader is still implied
            lex([row[c] for row in rows for c in keep],
                [row[p[c]] for row in rows for c in keep], False)
            gens += 1
            k = p[i]
            while k != i:
                orb.update(c for c in range(n) if cls[c] == cls[k])
                k = p[k]

    return nv[0], clauses, meta


def decode(model_lits, instance, meta):
    true = {l for l in model_lits if l > 0}
    rows = meta.get("x") or []
    return {"codewords": [[1 if v in true else 0 for v in row] for row in rows]}
