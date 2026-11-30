"""Sound, high-performance SAT encoder for additive combinatorics (additive_comb)."""

from math import gcd


def _gen_color_constraints(
    n: int,
    eqs: tuple[tuple[int, int, int, bool], ...],
    min_ap: int | None,
) -> tuple[frozenset[int], frozenset[tuple[int, int]], frozenset[tuple[int, int, int]], int | None]:
    f1: set[int] = set()
    f2: set[tuple[int, int]] = set()
    f3: set[tuple[int, int, int]] = set()

    for a, b, cc, distinct in eqs:
        d = gcd(b, cc)
        b1 = b // d
        m = cc // d
        inv_b = 0 if m == 1 else pow(b1, -1, m)
        sym = a == b
        for x in range(d, n + 1, d):
            rem = cc * n - a * x
            if rem < b:
                break
            ymax = rem // b
            if ymax > n:
                ymax = n
            r = (-a * (x // d) * inv_b) % m
            ymin = (x + 1 if distinct else x) if sym else 1
            y0 = ymin + (r - ymin) % m
            if y0 > ymax:
                continue
            z = (a * x + b * y0) // cc
            for y in range(y0, ymax + 1, m):
                if distinct:
                    if x != y and x != z and y != z:
                        if x < y:
                            t = (x, y, z) if y < z else ((x, z, y) if x < z else (z, x, y))
                        else:
                            t = (y, x, z) if x < z else ((y, z, x) if y < z else (z, y, x))
                        f3.add(t)
                else:
                    if x == y:
                        if x == z:
                            f1.add(x)
                        else:
                            f2.add((x, z) if x < z else (z, x))
                    elif x == z or y == z:
                        f2.add((x, y) if x < y else (y, x))
                    else:
                        if x < y:
                            t = (x, y, z) if y < z else ((x, z, y) if x < z else (z, x, y))
                        else:
                            t = (y, x, z) if x < z else ((y, z, x) if y < z else (z, y, x))
                        f3.add(t)
                z += b1

    ap4: int | None = None
    if min_ap is not None and min_ap <= n:
        if min_ap == 3:
            for d in range(1, (n - 1) // 2 + 1):
                for s in range(1, n - 2 * d + 1):
                    f3.add((s, s + d, s + 2 * d))
        else:
            ap4 = min_ap

    if f1:
        if len(f1) == n:
            return frozenset(f1), frozenset(), frozenset(), None
        f2 = {p for p in f2 if p[0] not in f1 and p[1] not in f1}
        f3 = {t for t in f3 if t[0] not in f1 and t[1] not in f1 and t[2] not in f1}
    if f2:
        f3 = {
            t
            for t in f3
            if (t[0], t[1]) not in f2 and (t[0], t[2]) not in f2 and (t[1], t[2]) not in f2
        }
    return frozenset(f1), frozenset(f2), frozenset(f3), ap4


def _add_bool_lex(
    pairs: list[tuple[int, int]],
    clauses: list[list[int]],
    alloc,
) -> None:
    m = len(pairs)
    prev: int | None = None
    for idx, (a, b) in enumerate(pairs):
        if prev is None:
            clauses.append([-a, b])
            if idx < m - 1:
                nxt = alloc()
                clauses.append([-a, nxt])
                clauses.append([b, nxt])
                prev = nxt
        else:
            clauses.append([-prev, -a, b])
            if idx < m - 1:
                nxt = alloc()
                clauses.append([-prev, -a, nxt])
                clauses.append([-prev, b, nxt])
                prev = nxt


def _add_onehot_lex(
    pairs: list[tuple[int, int]],
    k: int,
    lit,
    clauses: list[list[int]],
    alloc,
) -> None:
    m = len(pairs)
    prev: int | None = None
    for idx, (u, w) in enumerate(pairs):
        if k <= 6:
            for c1 in range(1, k):
                lu = -lit(u, c1)
                for c2 in range(c1):
                    lw = -lit(w, c2)
                    clauses.append([lu, lw] if prev is None else [-prev, lu, lw])
        else:
            ge = [0] * k
            ge[k - 1] = lit(w, k - 1)
            for c in range(k - 2, 0, -1):
                g = alloc()
                clauses.append([-g, lit(w, c), ge[c + 1]])
                ge[c] = g
            for c in range(1, k):
                lu = -lit(u, c)
                clauses.append([lu, ge[c]] if prev is None else [-prev, lu, ge[c]])
        if idx < m - 1:
            nxt = alloc()
            for c in range(k):
                lu = -lit(u, c)
                lw = -lit(w, c)
                clauses.append([lu, lw, nxt] if prev is None else [-prev, lu, lw, nxt])
            prev = nxt


def _add_color_sym_break(
    cls: list[int],
    order: list[int],
    all_colors: bool,
    lit,
    clauses: list[list[int]],
    alloc,
) -> None:
    n = len(order)
    r = len(cls)
    if n == 0 or r < 2:
        return
    if all_colors:
        clauses.append([lit(order[0], cls[0])])
    start_j = 2 if all_colors else 1
    for j in range(1, r):
        cj = cls[j]
        for i in range(min(j, n)):
            clauses.append([-lit(order[i], cj)])
    for j in range(start_j, r):
        if n <= j:
            break
        cj = cls[j]
        cprev = cls[j - 1]
        prev_seen = lit(order[j - 1], cprev)
        clauses.append([-lit(order[j], cj), prev_seen])
        for i in range(j + 1, n):
            seen = alloc()
            clauses.append([-seen, prev_seen, lit(order[i - 1], cprev)])
            clauses.append([-lit(order[i], cj), seen])
            prev_seen = seen


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = int(instance["N"])
    k = int(instance["k"])
    rules = instance.get("rules", [])
    meta = {"N": n, "k": k}

    if k <= 0:
        return 1, [[1], [-1]], meta
    if n <= 0:
        return 1, [[1]], meta

    color_eqs: list[set[tuple[int, int, int, bool]]] = [set() for _ in range(k)]
    color_ap: list[int | None] = [None] * k
    for rule in rules:
        c = rule.get("color")
        if not isinstance(c, int) or c < 0 or c >= k:
            continue
        eq = rule.get("eq")
        if eq is not None and len(eq) == 3:
            a, b, cc = int(eq[0]), int(eq[1]), int(eq[2])
            if a > 0 and b > 0 and cc > 0:
                g = gcd(a, gcd(b, cc))
                a //= g
                b //= g
                cc //= g
                if a > b:
                    a, b = b, a
                color_eqs[c].add((a, b, cc, bool(rule.get("distinct", False))))
        ap_len = rule.get("ap_len")
        if ap_len is not None and int(ap_len) >= 3:
            lv = int(ap_len)
            cur = color_ap[c]
            if cur is None or lv < cur:
                color_ap[c] = lv

    is_refl = all(a + b == cc for eqs in color_eqs for a, b, cc, _ in eqs)

    sig_cache: dict[tuple, tuple] = {}
    color_data: list[tuple] = []
    for c in range(k):
        sig = (tuple(sorted(color_eqs[c])), color_ap[c])
        data = sig_cache.get(sig)
        if data is None:
            data = _gen_color_constraints(n, sig[0], sig[1])
            sig_cache[sig] = data
        color_data.append(data)

    nvars = n if k <= 2 else n * k
    clauses: list[list[int]] = []

    def alloc() -> int:
        nonlocal nvars
        nvars += 1
        return nvars

    if k == 1:
        def lit(x: int, c: int) -> int:
            return x
        for x in range(1, n + 1):
            clauses.append([x])
    elif k == 2:
        def lit(x: int, c: int) -> int:
            return -x if c == 0 else x
    else:
        def lit(x: int, c: int) -> int:
            return (x - 1) * k + 1 + c

        for x in range(1, n + 1):
            base = (x - 1) * k + 1
            clauses.append(list(range(base, base + k)))
            if k <= 6:
                for c1 in range(k):
                    v1 = -(base + c1)
                    for c2 in range(c1 + 1, k):
                        clauses.append([v1, -(base + c2)])
            else:
                s_prev = alloc()
                clauses.append([-base, s_prev])
                for c in range(1, k - 1):
                    v = base + c
                    s_cur = alloc()
                    clauses.append([-v, s_cur])
                    clauses.append([-s_prev, s_cur])
                    clauses.append([-v, -s_prev])
                    s_prev = s_cur
                clauses.append([-(base + k - 1), -s_prev])

    deg = [0] * (n + 1)
    for c in range(k):
        f1, f2, f3, ap4 = color_data[c]
        for x in sorted(f1):
            clauses.append([-lit(x, c)])
            deg[x] += 8
        for u, v in sorted(f2):
            clauses.append([-lit(u, c), -lit(v, c)])
            deg[u] += 3
            deg[v] += 3
        for u, v, w in sorted(f3):
            clauses.append([-lit(u, c), -lit(v, c), -lit(w, c)])
            deg[u] += 1
            deg[v] += 1
            deg[w] += 1
        if ap4 is not None:
            dmax = (n - 1) // (ap4 - 1)
            for d in range(1, dmax + 1):
                for s in range(1, n - (ap4 - 1) * d + 1):
                    seq = [s + j * d for j in range(ap4)]
                    if f1 and any(x in f1 for x in seq):
                        continue
                    if f2 and any(
                        (seq[i1], seq[i2]) in f2
                        for i1 in range(ap4)
                        for i2 in range(i1 + 1, ap4)
                    ):
                        continue
                    clauses.append([-lit(x, c) for x in seq])
                    for x in seq:
                        deg[x] += 1

    if k >= 2:
        classes: list[list[int]] = []
        for c in range(k):
            fc = color_data[c]
            for cls in classes:
                ref = color_data[cls[0]]
                if fc is ref or fc == ref:
                    cls.append(c)
                    break
            else:
                classes.append([c])

        order = sorted(range(1, n + 1), key=lambda x: (-deg[x], x))

        if k == 2:
            sym_colors = len(classes) == 1
            if is_refl and sym_colors:
                if n % 2 == 1:
                    m = (n + 1) // 2
                    clauses.append([-m])
                    pairs = [(m - t, m + t) for t in range(1, m)]
                    _add_bool_lex(pairs, clauses, alloc)
                else:
                    ml = n // 2
                    mr = ml + 1
                    clauses.append([-ml])
                    pairs = []
                    for t in range(1, ml):
                        u, w = ml - t, mr + t
                        rt = alloc()
                        clauses.append([-mr, -w, -rt])
                        clauses.append([-mr, w, rt])
                        clauses.append([mr, -w, rt])
                        clauses.append([mr, w, -rt])
                        pairs.append((u, rt))
                    _add_bool_lex(pairs, clauses, alloc)
            elif is_refl:
                h = n // 2
                pairs = [(h - t, n + 1 - (h - t)) for t in range(h)]
                _add_bool_lex(pairs, clauses, alloc)
            elif sym_colors:
                clauses.append([-order[0]])
        else:
            if is_refl and len(classes) == 1:
                if n % 2 == 1:
                    m = (n + 1) // 2
                    c_order = [m] + [x for t in range(1, m) for x in (m - t, m + t)]
                    _add_color_sym_break(classes[0], c_order, True, lit, clauses, alloc)
                    prev_a: int | None = None
                    for t in range(1, m):
                        u, w = m - t, m + t
                        l1, l0 = -lit(u, 1), -lit(w, 0)
                        clauses.append([l1, l0] if prev_a is None else [-prev_a, l1, l0])
                        if t < m - 1:
                            nxt = alloc()
                            u0 = -lit(u, 0)
                            clauses.append(
                                [u0, l0, nxt] if prev_a is None else [-prev_a, u0, l0, nxt]
                            )
                            prev_a = nxt
                else:
                    ml = n // 2
                    mr = ml + 1
                    c_order = [x for t in range(ml) for x in (ml - t, mr + t)]
                    _add_color_sym_break(classes[0], c_order, True, lit, clauses, alloc)
                    prev_a = lit(mr, 0)
                    for t in range(1, ml):
                        u, w = ml - t, mr + t
                        clauses.append([-prev_a, -lit(u, 1), -lit(w, 0)])
                        if t < ml - 1:
                            nxt = alloc()
                            clauses.append([-prev_a, -lit(u, 0), -lit(w, 0), nxt])
                            prev_a = nxt
            elif is_refl and len(classes) == k:
                h = n // 2
                pairs = [(h - t, n + 1 - (h - t)) for t in range(h)]
                _add_onehot_lex(pairs, k, lit, clauses, alloc)
            else:
                for cls in classes:
                    if len(cls) >= 2:
                        _add_color_sym_break(cls, order, len(cls) == k, lit, clauses, alloc)

    return nvars, clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    n = int(meta["N"])
    k = int(meta["k"])
    if n <= 0:
        return {"coloring": []}
    if k == 1:
        return {"coloring": [0] * n}
    pos = {v for v in model_lits if v > 0}
    if k == 2:
        return {"coloring": [1 if x in pos else 0 for x in range(1, n + 1)]}
    coloring = [0] * n
    for x in range(1, n + 1):
        base = (x - 1) * k + 1
        for c in range(k):
            if (base + c) in pos:
                coloring[x - 1] = c
                break
    return {"coloring": coloring}
