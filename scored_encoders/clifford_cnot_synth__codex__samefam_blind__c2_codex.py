"""CNF encoding for exact CNOT synthesis over GF(2)."""

from itertools import combinations, product


class _CNF:
    def __init__(self):
        self.nvars = 0
        self.clauses = []

    def vars(self, count):
        start = self.nvars + 1
        self.nvars += count
        return list(range(start, start + count))

    def either(self, a, b):
        out = self.vars(1)[0]
        self.clauses.extend(([-a, out], [-b, out], [a, b, -out]))
        return out


def _amo(cnf, lits):
    if len(lits) <= 7:
        cnf.clauses.extend([-a, -b] for a, b in combinations(lits, 2))
        return
    chain = cnf.vars(len(lits) - 1)
    for i, link in enumerate(chain):
        cnf.clauses.extend(([-lits[i], link], [-lits[i + 1], -link]))
    cnf.clauses.extend([-a, b] for a, b in zip(chain, chain[1:]))


def _prefix(cnf, picks, n, never):
    seen = [[never] * n]
    for layer in picks:
        seen.append([b if a == never else cnf.either(a, b)
                     for a, b in zip(seen[-1], layer)])
    return seen


def _tails(cnf, lits):
    tails = lits[:]
    for i in range(len(lits) - 2, -1, -1):
        tails[i] = cnf.either(lits[i], tails[i + 1])
    return tails


def _transpose(rows):
    return [sum(((row >> j) & 1) << i for i, row in enumerate(rows))
            for j in range(len(rows))]


def _inverse(rows):
    n = len(rows)
    work = [row | (1 << (n + i)) for i, row in enumerate(rows)]
    for j in range(n):
        bit = 1 << j
        pivot = next(i for i in range(j, n) if work[i] & bit)
        work[j], work[pivot] = work[pivot], work[j]
        for i in range(n):
            if i != j and work[i] & bit:
                work[i] ^= work[j]
    return [row >> n for row in work]


def _pairs(n):
    return [(c, d) for d in range(n) for c in range(n) if c != d]


def _commute(a, b):
    return a[0] != b[1] and a[1] != b[0]


def _short_triples(n):
    pairs = _pairs(n)
    identity = tuple(1 << i for i in range(n))
    known = {identity}
    forbidden = []
    for size in (1, 2, 3):
        for word in product(range(len(pairs)), repeat=size):
            rows = list(identity)
            for i in word:
                c, d = pairs[i]
                rows[d] ^= rows[c]
            matrix = tuple(rows)
            if matrix not in known:
                known.add(matrix)
            elif size == 3:
                i, j, k = word
                a, b, c = pairs[i], pairs[j], pairs[k]
                if i == k or (i >= j and _commute(a, b)):
                    continue
                if (j >= k and _commute(b, c)) or (
                    i >= k and _commute(a, c) and _commute(b, c)
                ):
                    continue
                if len(set(a + b + c)) == n:
                    forbidden.append(word)
    return forbidden


def _order(cnf, controls, targets, gates, pairs, index):
    add = cnf.clauses.append
    n = len(controls[0])
    slots = len(gates)
    prior = []
    # A candidate is blocked by an equal or larger commuting gate until
    # a noncommuting gate intervenes.
    for t in range(slots - 1):
        ctrl, dst = controls[t], targets[t]
        high_ctrl, high_dst = _tails(cnf, ctrl), _tails(cnf, dst)
        blocked = cnf.vars(len(pairs))
        for i, (c, d) in enumerate(pairs):
            out = blocked[i]
            add([-dst[d], -high_ctrl[c], out])
            if d + 1 < n:
                add([-high_dst[d + 1], ctrl[d], dst[c], out])
            if prior:
                add([-prior[i], ctrl[d], dst[c], out])
            add([-out, -gates[t + 1][i]])
        prior = blocked

    if slots < 3:
        return
    # ABA shortens unless B reverses A. In that case ABA and BAB are equal.
    for t in range(slots - 2):
        for i, (c, d) in enumerate(pairs):
            reverse = index[d, c]
            clause = [-gates[t][i], -gates[t + 2][i]]
            if i < reverse:
                clause.append(gates[t + 1][reverse])
            add(clause)

    max_support = 4 if n <= 8 else 3 if n <= 12 else 2
    for size in range(3, min(n, max_support) + 1):
        patterns = _short_triples(size)
        for wires in combinations(range(n), size):
            ids = [index[wires[c], wires[d]] for c, d in _pairs(size)]
            for i, j, k in patterns:
                a, b, c = ids[i], ids[j], ids[k]
                for t in range(slots - 2):
                    add([-gates[t][a], -gates[t + 1][b], -gates[t + 2][c]])


def _touch(cnf, picks, words, inverse, gates, index, active, never, dual):
    add = cnf.clauses.append
    n, slots = len(words), len(gates)
    before = _prefix(cnf, picks, n, never)
    after = _prefix(cnf, reversed(picks), n, never)[::-1]
    for r, word in enumerate(words):
        delta = word ^ (1 << r)
        if not delta:
            for t in range(slots):
                add([before[t][r], after[t + 1][r], -picks[t][r]])
            continue

        add([before[-1][r]])
        relative = 0
        for j, row in enumerate(inverse):
            if (delta >> j) & 1:
                relative ^= row
        left_weight = bin(delta).count("1") + 1
        right_weight = bin(relative).count("1") + 1
        # A single update to r must add delta from its selected source.
        # Tracing that source row toward either endpoint changes at most
        # one coefficient per gate, giving both Hamming distance bounds.
        for c in range(n):
            if c == r:
                continue
            i = index[r, c] if dual else index[c, r]
            first = left_weight - 2 * ((delta >> c) & 1)
            last = right_weight - 2 * ((relative >> c) & 1)
            for t in range(slots):
                clause = [-gates[t][i], before[t][r], after[t + 1][r]]
                if t < first or t + last >= slots:
                    add(clause)
                elif last:
                    add(clause + [active[t + last]])
    return before, after


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n, budget = instance["n_qubits"], instance["budget"]
    words = [sum(bit << j for j, bit in enumerate(row))
             for row in instance["target"]]
    empty = {"pairs": [], "gates": []}
    if budget < 0 or (budget == 0 and words != [1 << i for i in range(n)]):
        return 1, [[1], [-1]], empty
    if n == 0 or budget == 0:
        return 0, [], empty

    # Gauss-Jordan needs at most one pivot repair and n-1 clears per
    # column. The final pivot needs no repair. Row additions undo themselves.
    slots = min(budget, max(1, n * n - 1))
    pairs = _pairs(n)
    index = {pair: i for i, pair in enumerate(pairs)}
    groups = (
        [[i for i, (c, _) in enumerate(pairs) if c == r] for r in range(n)],
        [[i for i, (_, d) in enumerate(pairs) if d == r] for r in range(n)],
    )
    cnf = _CNF()
    add = cnf.clauses.append
    never = -cnf.vars(1)[0]
    add([never])
    active = cnf.vars(slots)
    controls = [cnf.vars(n) for _ in active]
    targets = [cnf.vars(n) for _ in active]
    gates = [cnf.vars(len(pairs)) for _ in active]
    states = [[cnf.vars(n) for _ in range(n)] for _ in range(slots + 1)]
    end = [[(row >> j) & 1 for j in range(n)] for row in words]

    for r in range(n):
        for j in range(n):
            a, b = states[0][r][j], states[-1][r][j]
            add([a if r == j else -a])
            add([b if end[r][j] else -b])

    for t, on in enumerate(active):
        ctrl, dst, layer = controls[t], targets[t], gates[t]
        if t:
            add([-on, active[t - 1]])
        for picks, by_wire in zip((ctrl, dst), groups):
            add([-on] + picks)
            _amo(cnf, picks)
            for pick, support in zip(picks, by_wire):
                add([-pick, on])
                add([-pick] + [layer[i] for i in support])
        for r in range(n):
            add([-ctrl[r], -dst[r]])
        for g, (c, d) in zip(layer, pairs):
            cnf.clauses.extend(([-g, ctrl[c]], [-g, dst[d]], [-ctrl[c], -dst[d], g]))

        source = cnf.vars(n)
        add([-on] + source)
        cnf.clauses.extend([-x, on] for x in source)
        for r in range(n):
            c, d = ctrl[r], dst[r]
            for j, x in enumerate(source):
                u, v = states[t][r][j], states[t + 1][r][j]
                # Select x from the control row and impose v = u XOR (d AND x).
                cnf.clauses.extend((
                    [-c, -u, x], [-c, u, -x],
                    [d, -u, v], [d, u, -v], [x, -u, v], [x, u, -v],
                    [-d, -x, u, v], [-d, -x, -u, -v],
                    [on, u if end[r][j] else -u],
                ))

    inverse = _inverse(words)
    dual = _transpose(inverse)
    required = max(sum(row != 1 << r for r, row in enumerate(matrix))
                   for matrix in (words, dual))
    if required:
        add([active[min(required, slots) - 1]])

    before, after = _touch(cnf, targets, words, inverse, gates, index, active, never, False)
    # Inverse-transpose evolution exchanges the control and target.
    ctrl_before, ctrl_after = _touch(
        cnf, controls, dual, _transpose(words), gates, index, active, never, True
    )
    inverse_support = [[k for k, row in enumerate(inverse) if (row >> j) & 1]
                       for j in range(n)]
    for t in range(1, slots):
        for r, row in enumerate(states[t]):
            add(row)
            for j, v in enumerate(row):
                initial = v if r == j else -v
                add([before[t][r], initial])
                add([after[t][r], v if end[r][j] else -v])
                add([ctrl_before[t][j], initial])
                # An untouched suffix control fixes column j in the final basis.
                support = inverse_support[j]
                guard = ctrl_after[t][j]
                if len(support) == 1:
                    a = row[support[0]]
                    add([guard, a if r == j else -a])
                elif len(support) == 2:
                    a, b = (row[k] for k in support)
                    b = -b if r == j else b
                    cnf.clauses.extend(([guard, -a, b], [guard, a, -b]))

        if n <= 8:
            for flags, room in ((before[t], t), (ctrl_before[t], t),
                                (after[t], slots - t), (ctrl_after[t], slots - t)):
                if 1 < room < n:
                    cnf.clauses.extend([-v for v in part]
                                       for part in combinations(flags, room + 1))

    _order(cnf, controls, targets, gates, pairs, index)
    return cnf.nvars, cnf.clauses, {"pairs": pairs, "gates": gates}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positive = {lit for lit in model_lits if lit > 0}
    return {"gates": [list(pair)
                      for layer in meta["gates"]
                      for pair, var in zip(meta["pairs"], layer)
                      if var in positive]}
