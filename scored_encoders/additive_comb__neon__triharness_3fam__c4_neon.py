from collections import defaultdict
from math import gcd, isqrt

_UNRESTRICTED = ((), (), 0)


def _parse_color(n: int, rules: list[dict]):
    equations: set[tuple[int, int, int]] = set()
    ratios: set[tuple[int, int]] = set()
    ap = 0
    for rule in rules:
        ap_raw = rule.get("ap_len")
        if ap_raw is not None:
            length = int(ap_raw)
            if 3 <= length <= n and (ap == 0 or length < ap):
                ap = length

        eq = rule.get("eq")
        if not eq or len(eq) < 3:
            continue
        a, b, c = int(eq[0]), int(eq[1]), int(eq[2])
        if min(a, b, c) <= 0 or a + b > c * n or c > (a + b) * n:
            continue
        distinct = bool(rule.get("distinct", False))
        if not distinct and a + b == c:
            return None

        g = gcd(a, b, c)
        a, b, c = a // g, b // g, c // g
        if a > b:
            a, b = b, a
        if distinct and a == 1 and b == 1 and c == 2:
            if n >= 3:
                ap = 3
            continue
        if n >= 3 and (a + b != c or c < n):
            equations.add((a, b, c))
        if not distinct:
            for u, v in ((a + b, c), (b, c - a), (a, c - b)):
                if v > 0:
                    d = gcd(u, v)
                    lo, hi = (u // d, v // d) if u < v else (v // d, u // d)
                    if hi <= n:
                        ratios.add((lo, hi))

    if ap and any(a + b == c and c < ap for a, b, c in equations):
        ap = 0
    if not equations and not ratios and not ap:
        return _UNRESTRICTED
    return tuple(sorted(equations)), tuple(sorted(ratios)), ap


def _triples(n: int, a: int, b: int, c: int):
    if a + b == c:
        offsets = (a,) if a == b else (a, b)
        for step in range(1, (n - 1) // c + 1):
            span = c * step
            for offset in offsets:
                mid = offset * step
                for x in range(1, n - span + 1):
                    yield x, x + mid, x + span
        return

    symmetric = a == b
    p, q, t = (a, b, c) if symmetric or c >= b else (-a, c, b)
    div = gcd(q, t)
    stride = t // div
    z_stride = q // div
    residue = -p * pow(z_stride, -1, stride) % stride if stride > 1 else 0

    if p > 0:
        first = max(1, -((q * n - t) // p))
        last = min(n, (t * n - q) // p)
        if symmetric:
            last = min(last, (t * n - q) // (p + q))
    else:
        first = max(1, -((t * n - q) // -p))
        last = min(n, (q * n - t) // -p)

    ordered = symmetric and c <= a
    for x in range(first + (-first % div), last + 1, div):
        px = p * x
        low = max(x + 1 if symmetric else 1, -((px - t) // q))
        high = min(n, (t * n - px) // q)
        if stride > 1:
            low += (residue * (x // div) - low) % stride
        if low > high:
            continue
        z_start = (px + q * low) // t
        for y, z in zip(range(low, high + 1, stride), range(z_start, n + 1, z_stride)):
            if x != y and x != z and y != z:
                yield (x, y, z) if ordered else tuple(sorted((x, y, z)))


def _build_color_data(n: int, sig: tuple):
    equations, ratios, ap = sig
    f2_set: set[tuple[int, int]] = set()
    for lo, hi in ratios:
        for scale in range(1, n // hi + 1):
            f2_set.add((lo * scale, hi * scale))
    forb2 = tuple(sorted(f2_set))

    dedup = len(equations) > 1 or any(
        a != b and c > a and a + b != c for a, b, c in equations
    )
    seen: set[tuple[int, int, int]] | None = set() if dedup else None
    forb3: list[tuple[int, int, int]] = []
    nonbal_produced = False
    for a, b, c in equations:
        bal = a + b == c
        for edge in _triples(n, a, b, c):
            x, y, z = edge
            if ap == 3 and y - x == z - y:
                continue
            if f2_set and ((x, y) in f2_set or (x, z) in f2_set or (y, z) in f2_set):
                continue
            if seen is not None:
                if edge in seen:
                    continue
                seen.add(edge)
            forb3.append(edge)
            if not bal:
                nonbal_produced = True

    if ap == 3:
        for step in range(1, (n - 1) // 2 + 1):
            for x in range(1, n - 2 * step + 1):
                y, z = x + step, x + 2 * step
                if not f2_set or (
                    (x, y) not in f2_set
                    and (x, z) not in f2_set
                    and (y, z) not in f2_set
                ):
                    forb3.append((x, y, z))

    aps: list[tuple[int, ...]] = []
    if ap >= 4:
        f3_set = (seen if seen is not None else set(forb3)) if (forb3 and ap <= 8) else None
        for step in range(1, (n - 1) // (ap - 1) + 1):
            span = (ap - 1) * step
            for s in range(1, n - span + 1):
                tup = tuple(range(s, s + span + 1, step))
                if f2_set and any(
                    (tup[i], tup[j]) in f2_set
                    for i in range(ap)
                    for j in range(i + 1, ap)
                ):
                    continue
                if f3_set and any(
                    (tup[i], tup[j], tup[m]) in f3_set
                    for i in range(ap)
                    for j in range(i + 1, ap)
                    for m in range(j + 1, ap)
                ):
                    continue
                aps.append(tup)

    if not f2_set and not nonbal_produced:
        is_refl = True
    elif len(forb2) + len(forb3) <= 20000:
        f3_chk = seen if (seen is not None and ap != 3) else set(forb3)
        is_refl = all((n + 1 - v, n + 1 - u) in f2_set for u, v in forb2) and all(
            (n + 1 - w, n + 1 - v, n + 1 - u) in f3_chk for u, v, w in forb3
        )
    else:
        is_refl = False

    return forb2, forb3, tuple(aps), is_refl


def _degrees(n: int, forb2, forb3, aps) -> list[int]:
    deg = [0] * (n + 1)
    for u, v in forb2:
        deg[u] += 4
        deg[v] += 4
    for u, v, w in forb3:
        deg[u] += 2
        deg[v] += 2
        deg[w] += 2
    for tup in aps:
        for x in tup:
            deg[x] += 1
    return deg


def _add_amo(vars_x: list[int], clauses: list[list[int]], nv: int) -> int:
    m = len(vars_x)
    if m <= 6:
        for i in range(m):
            vi = -vars_x[i]
            for j in range(i + 1, m):
                clauses.append([vi, -vars_x[j]])
        return nv
    w = isqrt(m - 1) + 1
    h = (m + w - 1) // w
    rows = list(range(nv, nv + h))
    nv += h
    cols = list(range(nv, nv + w))
    nv += w
    for i, v in enumerate(vars_x):
        r, c = divmod(i, w)
        clauses.append([-v, rows[r]])
        clauses.append([-v, cols[c]])
    nv = _add_amo(rows, clauses, nv)
    return _add_amo(cols, clauses, nv)


def _add_k2_lex(pairs, clauses, nv: int, prev: int | None = None) -> int:
    last = len(pairs) - 1
    for i, (lv, rv) in enumerate(pairs):
        pre = [] if prev is None else [-prev]
        clauses.append(pre + [-lv, rv])
        if i < last:
            eq = nv
            nv += 1
            clauses.append(pre + [lv, rv, eq])
            clauses.append(pre + [-lv, -rv, eq])
            if prev is not None:
                clauses.append([prev, -eq])
            clauses.append([lv, -rv, -eq])
            prev = eq
    return nv


def _add_k2_anti(pairs, clauses, nv: int, prev: int) -> int:
    last = len(pairs) - 1
    for i, (lv, rv) in enumerate(pairs):
        clauses.append([-prev, -lv, -rv])
        if i < last:
            cur = nv
            nv += 1
            clauses.append([-prev, -lv, rv, cur])
            clauses.append([-prev, lv, -rv, cur])
            clauses.append([prev, -cur])
            clauses.append([lv, rv, -cur])
            prev = cur
    return nv


def _add_color_sym(grp, order, count: int, clauses, nv: int) -> int:
    m, n = len(grp), len(order)
    for j in range(1, m):
        cj = grp[j]
        for idx in range(min(j, n)):
            clauses.append([-((order[idx] - 1) * count + cj + 1)])
    if m == count and n >= 1:
        clauses.append([(order[0] - 1) * count + grp[0] + 1])
    for j in range(1 if m == count else 0, m - 1):
        if j + 1 >= n:
            break
        cp, cn = grp[j], grp[j + 1]
        seen = (order[j] - 1) * count + cp + 1
        clauses.append([-((order[j + 1] - 1) * count + cn + 1), seen])
        for idx in range(j + 2, n):
            ve = (order[idx - 1] - 1) * count + cp + 1
            cur = nv
            nv += 1
            clauses.append([-cur, ve, seen])
            clauses.append([-ve, cur])
            clauses.append([-seen, cur])
            clauses.append([-((order[idx] - 1) * count + cn + 1), cur])
            seen = cur
    return nv


def _add_mk_lex(pairs, c_order, count: int, clauses, nv: int) -> int:
    p_use = min(len(pairs), 32 if count <= 4 else 16 if count <= 6 else 8)
    prev: int | None = None
    for idx in range(p_use):
        lx, rx = pairs[idx]
        lb = (lx - 1) * count + 1
        rb = (rx - 1) * count + 1
        pre = [] if prev is None else [-prev]
        for a in range(1, count):
            la = -(lb + c_order[a])
            for b in range(a):
                clauses.append(pre + [la, -(rb + c_order[b])])
        if idx < p_use - 1:
            eq = nv
            nv += 1
            if prev is not None:
                clauses.append([prev, -eq])
            for a in range(count):
                la = -(lb + c_order[a])
                clauses.append(pre + [la, -(rb + c_order[a]), eq])
                for b in range(a + 1, count):
                    clauses.append([la, -(rb + c_order[b]), -eq])
            prev = eq
    return nv


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = int(instance.get("N", 0) or 0)
    k = int(instance.get("k", 0) or 0)
    if n <= 0:
        return 0, [], {"N": 0, "colors": []}
    if k <= 0:
        return 1, [[1], [-1]], {"N": n, "colors": []}

    by_color: dict[int, list[dict]] = defaultdict(list)
    for rule in instance.get("rules") or ():
        c_raw = rule.get("color")
        if c_raw is None:
            continue
        c = int(c_raw)
        if 0 <= c < k:
            by_color[c].append(rule)

    raw_sigs: dict[int, tuple] = {}
    for c, rules in by_color.items():
        sig = _parse_color(n, rules)
        if sig != _UNRESTRICTED:
            raw_sigs[c] = sig

    surviving: list[tuple[int, tuple]] = [
        (c, sig) for c, sig in sorted(raw_sigs.items()) if sig is not None
    ]
    if len(raw_sigs) < k:
        free_c = next(c for c in range(len(raw_sigs) + 1) if c not in raw_sigs)
        surviving.append((free_c, _UNRESTRICTED))
        surviving.sort()

    if not surviving:
        clauses = [[x] for x in range(1, n + 1)] + [[-x] for x in range(1, n + 1)]
        return n, clauses, {"N": n, "colors": [0]}

    cache: dict[tuple, tuple] = {}
    for _, sig in surviving:
        if sig not in cache:
            cache[sig] = _build_color_data(n, sig)

    multi_sig = len(cache) > 1
    key_cache: dict[tuple, tuple] = {}
    for sig, dat in cache.items():
        if not dat[0] and not dat[1] and not dat[2]:
            key_cache[sig] = _UNRESTRICTED
        elif multi_sig:
            key_cache[sig] = (dat[0], frozenset(dat[1]), dat[2])
        else:
            key_cache[sig] = sig

    groups: dict[tuple, list[tuple[int, tuple]]] = defaultdict(list)
    for c, sig in surviving:
        gkey = key_cache[sig]
        cap = 1 if gkey == _UNRESTRICTED else n
        if len(groups[gkey]) < cap:
            groups[gkey].append((c, cache[sig]))

    active = sorted(item for grp in groups.values() for item in grp)
    colors = [c for c, _ in active]
    data = [dat for _, dat in active]
    count = len(colors)
    clauses: list[list[int]] = []

    if count == 1:
        f2, f3, aps, _ = data[0]
        for x in range(1, n + 1):
            clauses.append([x])
        for u, v in f2:
            clauses.append([-u, -v])
        for u, v, w in f3:
            clauses.append([-u, -v, -w])
        for tup in aps:
            clauses.append([-x for x in tup])
        return n, clauses, {"N": n, "colors": colors}

    all_refl = all(dat[3] for dat in data)

    if count == 2:
        nv = n + 1
        for ci, sign in ((0, 1), (1, -1)):
            f2, f3, aps, _ = data[ci]
            for u, v in f2:
                clauses.append([sign * u, sign * v])
            for u, v, w in f3:
                clauses.append([sign * u, sign * v, sign * w])
            for tup in aps:
                clauses.append([sign * x for x in tup])
        same = len(groups) == 1
        if all_refl:
            if n % 2 == 1:
                m = (n + 1) // 2
                pairs = [(m - t, m + t) for t in range(1, min(m, 129))]
                if same:
                    clauses.append([-m])
                nv = _add_k2_lex(pairs, clauses, nv)
            else:
                h = n // 2
                pairs = [(h + 1 - t, h + t) for t in range(1, min(h + 1, 129))]
                if same:
                    clauses.append([-h])
                    if len(pairs) > 1:
                        r0 = pairs[0][1]
                        nv = _add_k2_lex(pairs[1:], clauses, nv, -r0)
                        nv = _add_k2_anti(pairs[1:], clauses, nv, r0)
                else:
                    nv = _add_k2_lex(pairs, clauses, nv)
        elif same:
            deg = _degrees(n, *data[0][:3])
            best = max(range(1, n + 1), key=lambda x: (deg[x], -x))
            clauses.append([-best])
        return nv - 1, clauses, {"N": n, "colors": colors}

    nv = n * count + 1
    for x in range(1, n + 1):
        base = (x - 1) * count + 1
        vx = [base + ci for ci in range(count)]
        clauses.append(vx)
        nv = _add_amo(vx, clauses, nv)

    for ci in range(count):
        f2, f3, aps, _ = data[ci]
        off = ci + 1
        for u, v in f2:
            clauses.append([-((u - 1) * count + off), -((v - 1) * count + off)])
        for u, v, w in f3:
            clauses.append(
                [-((u - 1) * count + off), -((v - 1) * count + off), -((w - 1) * count + off)]
            )
        for tup in aps:
            clauses.append([-((x - 1) * count + off) for x in tup])

    idx_of = {c: ci for ci, c in enumerate(colors)}
    classes = sorted(
        ([idx_of[c] for c, _ in grp] for grp in groups.values()), key=lambda g: g[0]
    )

    if all_refl:
        if n % 2 == 1:
            m = (n + 1) // 2
            pairs = [(m - t, m + t) for t in range(1, m)]
            order = [m]
        else:
            h = n // 2
            pairs = [(h + 1 - t, h + t) for t in range(1, h + 1)]
            order = []
        for lx, rx in pairs:
            order.append(lx)
            order.append(rx)
        c_order = [ci for grp in classes for ci in grp]
        for grp in classes:
            if len(grp) >= 2:
                nv = _add_color_sym(grp, order, count, clauses, nv)
        nv = _add_mk_lex(pairs, c_order, count, clauses, nv)
        if len(classes) == 1:
            v = lambda x, ci: (x - 1) * count + ci + 1
            c0, c1, c2 = c_order[0], c_order[1], c_order[2]
            if n % 2 == 0 and n >= 4:
                h = n // 2
                clauses.append([-v(h + 1, c1), -v(h + 2, c1), v(h - 1, c0)])
                clauses.append([-v(h + 1, c1), -v(h + 2, c0), -v(h - 1, c2)])
            elif n % 2 == 1 and n >= 5:
                m = (n + 1) // 2
                clauses.append([-v(m - 1, c1), -v(m + 1, c2), -v(m + 2, c0), v(m - 2, c0)])
                clauses.append([-v(m - 1, c1), -v(m + 1, c2), -v(m - 2, c2), -v(m + 2, c2)])
                if count >= 4:
                    c3 = c_order[3]
                    clauses.append([-v(m - 1, c1), -v(m + 1, c2), -v(m - 2, c3), -v(m + 2, c1)])
                    clauses.append([-v(m - 1, c1), -v(m + 1, c2), -v(m - 2, c3), -v(m + 2, c2)])
    else:
        for grp in classes:
            if len(grp) < 2:
                continue
            deg = _degrees(n, *data[grp[0]][:3])
            order = sorted(range(1, n + 1), key=lambda x: (-deg[x], x))
            nv = _add_color_sym(grp, order, count, clauses, nv)

    return nv - 1, clauses, {"N": n, "colors": colors}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    n = int(meta.get("N", instance.get("N", 0)) or 0)
    colors = meta.get("colors") or []
    count = len(colors)
    if n <= 0 or count == 0:
        return {"coloring": []}
    if count == 1:
        return {"coloring": [colors[0]] * n}
    if count == 2:
        coloring = [colors[0]] * n
        for lit in model_lits:
            if 0 < lit <= n:
                coloring[lit - 1] = colors[1]
        return {"coloring": coloring}
    coloring = [colors[0]] * n
    limit = n * count
    for lit in model_lits:
        if 0 < lit <= limit:
            pos, ci = divmod(lit - 1, count)
            coloring[pos] = colors[ci]
    return {"coloring": coloring}
