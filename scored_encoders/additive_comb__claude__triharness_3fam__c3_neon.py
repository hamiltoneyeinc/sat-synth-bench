"""High-performance, 100% sound SAT encoder for additive_comb."""

from math import gcd


def _gen_eq_forbidden(
    N: int, eq_list: tuple
) -> tuple[list[tuple[int, int]], list[tuple[int, int, int]]]:
    binary = set()
    ternary = set()
    for a, b, cc, distinct in eq_list:
        g_bc = gcd(b, cc)
        b_p = b // g_bc
        cc_p = cc // g_bc
        inv_b = pow(b_p, -1, cc_p) if cc_p > 1 else 0
        same_ab = a == b
        x_max = min(N, (cc * N - b) // a)
        for x in range(1, x_max + 1):
            ax = a * x
            if g_bc > 1 and (ax % g_bc) != 0:
                continue
            y_min = (x + 1 if distinct else x) if same_ab else 1
            y_max = min(N, (cc * N - ax) // b)
            if y_min > y_max:
                if same_ab:
                    break
                continue
            if cc_p == 1:
                y_start = y_min
            else:
                rhs = (-(ax // g_bc)) % cc_p
                y0 = (rhs * inv_b) % cc_p
                y_start = y_min + ((y0 - y_min) % cc_p)
            if y_start > y_max:
                continue
            z = (ax + b * y_start) // cc
            for y in range(y_start, y_max + 1, cc_p):
                if x == y or x == z or y == z:
                    if not distinct:
                        if x == y:
                            if x != z:
                                binary.add((x, z) if x < z else (z, x))
                        else:
                            binary.add((x, y) if x < y else (y, x))
                else:
                    if x < y:
                        if y < z:
                            ternary.add((x, y, z))
                        elif x < z:
                            ternary.add((x, z, y))
                        else:
                            ternary.add((z, x, y))
                    else:
                        if x < z:
                            ternary.add((y, x, z))
                        elif y < z:
                            ternary.add((y, z, x))
                        else:
                            ternary.add((z, y, x))
                z += b_p
    if binary:
        ternary = {
            t
            for t in ternary
            if (t[0], t[1]) not in binary
            and (t[0], t[2]) not in binary
            and (t[1], t[2]) not in binary
        }
    return sorted(binary), sorted(ternary)


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    N = int(instance["N"])
    k = int(instance["k"])
    rules = instance.get("rules", [])
    meta = {"N": N, "k": k}

    if N <= 0:
        if k < 0:
            return 1, [[1], [-1]], meta
        return 1, [[1]], meta
    if k <= 0:
        return 1, [[1], [-1]], meta

    eqs: list[set] = [set() for _ in range(k)]
    min_ap: list[int | None] = [None] * k
    forbid_all = [False] * k

    for rule in rules:
        c = rule.get("color")
        if c is None or not (0 <= c < k):
            continue
        ap_len = rule.get("ap_len")
        if ap_len is not None and ap_len >= 3:
            ap_i = int(ap_len)
            if ap_i <= N and (min_ap[c] is None or ap_i < min_ap[c]):
                min_ap[c] = ap_i
        eq = rule.get("eq")
        if eq and len(eq) == 3:
            a, b, cc = int(eq[0]), int(eq[1]), int(eq[2])
            if a > 0 and b > 0 and cc > 0:
                distinct = bool(rule.get("distinct", False))
                g = gcd(gcd(a, b), cc)
                a, b, cc = a // g, b // g, cc // g
                if a > b:
                    a, b = b, a
                if not distinct and a + b == cc:
                    forbid_all[c] = True
                elif distinct and a == 1 and b == 1 and cc == 2:
                    if 3 <= N and (min_ap[c] is None or 3 < min_ap[c]):
                        min_ap[c] = 3
                else:
                    eqs[c].add((a, b, cc, distinct))

    eq_tuples: list[tuple] = []
    for c in range(k):
        if forbid_all[c]:
            eqs[c].clear()
            min_ap[c] = None
            eq_tuples.append(())
        else:
            filtered = [
                (a, b, cc, d)
                for (a, b, cc, d) in eqs[c]
                if not (d and (a, b, cc, False) in eqs[c])
            ]
            eq_tuples.append(tuple(sorted(filtered)))

    sig_groups: dict = {}
    for c in range(k):
        sig = ("FORBID_ALL",) if forbid_all[c] else ("RULES", eq_tuples[c], min_ap[c])
        sig_groups.setdefault(sig, []).append(c)
    groups = list(sig_groups.values())
    all_sym = len(groups) == 1

    reversal_valid = all(
        a + b == cc for c in range(k) for (a, b, cc, _) in eq_tuples[c]
    )

    eq_cache: dict[tuple, tuple[list, list]] = {}
    for et in eq_tuples:
        if et and et not in eq_cache:
            eq_cache[et] = _gen_eq_forbidden(N, et)

    clauses: list[list[int]] = []
    nvars = N if k <= 2 else N * k

    def new_var() -> int:
        nonlocal nvars
        nvars += 1
        return nvars

    def emit_lex_ge(cond: list[int], a_lits: list[int], b_lits: list[int]) -> None:
        m_len = len(a_lits)
        if m_len == 0:
            return
        neg_cond = [-lit for lit in cond]
        e_prev = 0
        for i in range(m_len):
            a_l, b_l = a_lits[i], b_lits[i]
            prefix = neg_cond if i == 0 else [-e_prev]
            clauses.append(prefix + [a_l, -b_l])
            if i < m_len - 1:
                e_cur = new_var()
                clauses.append(prefix + [a_l, e_cur])
                clauses.append(prefix + [-b_l, e_cur])
                e_prev = e_cur

    if k == 1:
        for x in range(1, N + 1):
            clauses.append([x])
    elif k >= 3:
        for x in range(1, N + 1):
            base = (x - 1) * k + 1
            clauses.append(list(range(base, base + k)))
            if k <= 8:
                for c1 in range(k):
                    v1 = -(base + c1)
                    for c2 in range(c1 + 1, k):
                        clauses.append([v1, -(base + c2)])
            else:
                s_prev = new_var()
                clauses.append([-base, s_prev])
                for j in range(1, k - 1):
                    vj = base + j
                    s_cur = new_var()
                    clauses.append([-vj, s_cur])
                    clauses.append([-s_prev, s_cur])
                    clauses.append([-vj, -s_prev])
                    s_prev = s_cur
                clauses.append([-(base + k - 1), -s_prev])

    if reversal_valid:
        if N % 2 == 1:
            mid = (N + 1) // 2
            order = [mid]
            for d in range(1, mid):
                order.append(mid - d)
                order.append(mid + d)
        else:
            mid = N // 2
            order = []
            for d in range(mid):
                order.append(mid - d)
                order.append(mid + 1 + d)
    else:
        deg = [0] * (N + 1)
        for c in range(k):
            if eq_tuples[c]:
                b_list, t_list = eq_cache[eq_tuples[c]]
                for u, v in b_list:
                    deg[u] += 4
                    deg[v] += 4
                for u, v, w in t_list:
                    deg[u] += 1
                    deg[v] += 1
                    deg[w] += 1
            L_ap = min_ap[c]
            if L_ap is not None:
                diff = [0] * (N + 2)
                for d in range(1, (N - 1) // (L_ap - 1) + 1):
                    span = N - (L_ap - 1) * d
                    for i in range(L_ap):
                        diff[1 + i * d] += 1
                        diff[span + i * d + 1] -= 1
                acc = 0
                for x in range(1, N + 1):
                    acc += diff[x]
                    deg[x] += acc
        order = sorted(range(1, N + 1), key=lambda x: (-deg[x], x))

    if k == 2:
        if all_sym:
            clauses.append([order[0]])
            if reversal_valid and N >= 3:
                if N % 2 == 1:
                    mid = (N + 1) // 2
                    emit_lex_ge([], [mid - d for d in range(1, mid)], [mid + d for d in range(1, mid)])
                else:
                    mid = N // 2
                    left = [mid - d for d in range(1, mid)]
                    right = [mid + 1 + d for d in range(1, mid)]
                    emit_lex_ge([mid + 1], left, right)
                    emit_lex_ge([-(mid + 1)], left, [-r for r in right])
        elif reversal_valid and N >= 2:
            mid = N // 2
            emit_lex_ge([], [mid - d for d in range(mid)], [N + 1 - (mid - d) for d in range(mid)])
    elif k >= 3:
        for grp in groups:
            s = len(grp)
            if s < 2:
                continue
            if all_sym:
                clauses.append([(order[0] - 1) * k + grp[0] + 1])
                for j in range(1, s):
                    clauses.append([-((order[0] - 1) * k + grp[j] + 1)])
                start_j = 2
            else:
                start_j = 1
            for j in range(start_j, s):
                cj, c_prev = grp[j], grp[j - 1]
                for t in range(min(j, N)):
                    if not (all_sym and t == 0):
                        clauses.append([-((order[t] - 1) * k + cj + 1)])
                if j < N:
                    u_prev = (order[j - 1] - 1) * k + c_prev + 1
                    clauses.append([-((order[j] - 1) * k + cj + 1), u_prev])
                    for t in range(j, N - 1):
                        u_cur = new_var()
                        vp = (order[t] - 1) * k + c_prev + 1
                        clauses.append([-u_cur, u_prev, vp])
                        clauses.append([-u_prev, u_cur])
                        clauses.append([-vp, u_cur])
                        clauses.append([-((order[t + 1] - 1) * k + cj + 1), u_cur])
                        u_prev = u_cur

        if reversal_valid and N >= 2:
            if all_sym:
                if N % 2 == 1 and N >= 3:
                    mid = (N + 1) // 2
                    emit_lex_ge(
                        [],
                        [(mid - d - 1) * k + 1 for d in range(1, mid)],
                        [(mid + d - 1) * k + 1 for d in range(1, mid)],
                    )
                elif N % 2 == 0 and N >= 4:
                    mid = N // 2
                    left = [(mid - d - 1) * k + 1 for d in range(1, mid)]
                    r0 = [(mid + d) * k + 1 for d in range(1, mid)]
                    r1 = [(mid + d) * k + 2 for d in range(1, mid)]
                    emit_lex_ge([mid * k + 1], left, r0)
                    emit_lex_ge([mid * k + 2], left, r1)
            elif len(groups) == k:
                mid = N // 2
                cap = min(mid, 40)
                left = [(mid - d - 1) * k + c + 1 for d in range(cap) for c in range(k - 1)]
                right = [(N - mid + d) * k + c + 1 for d in range(cap) for c in range(k - 1)]
                emit_lex_ge([], left, right)
            else:
                g0 = min(groups, key=len)
                mid = N // 2
                if len(g0) == 1:
                    c0 = g0[0]
                    emit_lex_ge(
                        [],
                        [(mid - d - 1) * k + c0 + 1 for d in range(mid)],
                        [(N - mid + d) * k + c0 + 1 for d in range(mid)],
                    )
                else:
                    cap = min(mid, 64)
                    y_left, y_right = [], []
                    for d in range(cap):
                        xl, xr = mid - d, N + 1 - (mid - d)
                        yl, yr = new_var(), new_var()
                        for c in g0:
                            clauses.append([-((xl - 1) * k + c + 1), yl])
                            clauses.append([-((xr - 1) * k + c + 1), yr])
                        clauses.append([-yl] + [(xl - 1) * k + c + 1 for c in g0])
                        clauses.append([-yr] + [(xr - 1) * k + c + 1 for c in g0])
                        y_left.append(yl)
                        y_right.append(yr)
                    emit_lex_ge([], y_left, y_right)

    for c in range(k):
        if forbid_all[c]:
            if k == 1 or (k == 2 and c == 0):
                clauses.extend([[-x] for x in range(1, N + 1)])
            elif k == 2:
                clauses.extend([[x] for x in range(1, N + 1)])
            else:
                off = c + 1
                clauses.extend([[-((x - 1) * k + off)] for x in range(1, N + 1)])
            continue

        et = eq_tuples[c]
        b_list, t_list = eq_cache[et] if et else ([], [])
        if et:
            if k == 1 or (k == 2 and c == 0):
                clauses.extend([[-u, -v] for u, v in b_list])
                clauses.extend([[-u, -v, -w] for u, v, w in t_list])
            elif k == 2:
                clauses.extend([[u, v] for u, v in b_list])
                clauses.extend([[u, v, w] for u, v, w in t_list])
            else:
                off = c + 1
                clauses.extend([[-((u - 1) * k + off), -((v - 1) * k + off)] for u, v in b_list])
                clauses.extend(
                    [[-((u - 1) * k + off), -((v - 1) * k + off), -((w - 1) * k + off)] for u, v, w in t_list]
                )

        L_ap = min_ap[c]
        if L_ap is not None:
            max_d = (N - 1) // (L_ap - 1)
            if not et:
                if k == 1 or (k == 2 and c == 0):
                    for d in range(1, max_d + 1):
                        span = -L_ap * d
                        for s in range(1, N - (L_ap - 1) * d + 1):
                            clauses.append(list(range(-s, -s + span, -d)))
                elif k == 2:
                    for d in range(1, max_d + 1):
                        span = L_ap * d
                        for s in range(1, N - (L_ap - 1) * d + 1):
                            clauses.append(list(range(s, s + span, d)))
                else:
                    off = c + 1
                    for d in range(1, max_d + 1):
                        dk = d * k
                        span = -L_ap * dk
                        for s in range(1, N - (L_ap - 1) * d + 1):
                            v0 = (s - 1) * k + off
                            clauses.append(list(range(-v0, -v0 + span, -dk)))
            else:
                bin_set = set(b_list)
                tern_set = set(t_list) if L_ap == 3 else None
                for d in range(1, max_d + 1):
                    for s in range(1, N - (L_ap - 1) * d + 1):
                        pts = tuple(range(s, s + L_ap * d, d))
                        if tern_set is not None and pts in tern_set:
                            continue
                        if bin_set and any(
                            (pts[i], pts[j]) in bin_set
                            for i in range(L_ap)
                            for j in range(i + 1, L_ap)
                        ):
                            continue
                        if k == 1 or (k == 2 and c == 0):
                            clauses.append([-x for x in pts])
                        elif k == 2:
                            clauses.append(list(pts))
                        else:
                            off = c + 1
                            clauses.append([-((x - 1) * k + off) for x in pts])

    if not clauses:
        clauses.append([1])
    return nvars, clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    N = int(instance["N"])
    k = int(instance["k"])
    if N <= 0:
        return {"coloring": []}
    if k == 1:
        return {"coloring": [0] * N}
    true_vars = {lit for lit in model_lits if lit > 0}
    if k == 2:
        return {"coloring": [0 if x in true_vars else 1 for x in range(1, N + 1)]}
    coloring = []
    for x in range(1, N + 1):
        base = (x - 1) * k + 1
        col = 0
        for c in range(k):
            if (base + c) in true_vars:
                col = c
                break
        coloring.append(col)
    return {"coloring": coloring}
