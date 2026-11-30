"""SAT encoding of bounded CNOT synthesis over GF(2)."""

from itertools import permutations


class _CNF:
    def __init__(self):
        self.nvars = 0
        self.false = -self.new(1)[0]
        self.clauses = [[-self.false]]

    def new(self, count):
        first = self.nvars + 1
        self.nvars += count
        return list(range(first, self.nvars + 1))

    def either(self, a, b):
        out = self.new(1)[0]
        self.clauses.extend(([-a, out], [-b, out], [-out, a, b]))
        return out


def _selector(cnf, n, active):
    picks = cnf.new(n)
    tails = [active] + cnf.new(n - 2) + picks[-1:]
    for pick, here, later in zip(picks, tails, tails[1:]):
        cnf.clauses.extend((
            [-pick, here], [-later, here], [-pick, -later], [-here, pick, later],
        ))
    return picks, tails


def _history(cnf, picks):
    seen = [[cnf.false] * len(picks[0]), picks[0]]
    for layer in picks[1:]:
        seen.append([cnf.either(a, b) for a, b in zip(seen[-1], layer)])
    return seen


def _track(cnf, active, controls, targets, start, finish, writes, columns, forward):
    n = len(start)
    states = [[cnf.new(n) for _ in start] for _ in range(len(active) + 1)]
    add = cnf.clauses.append
    for state, words in ((states[0], start), (states[-1], finish)):
        for row, word in zip(state, words):
            for j, bit in enumerate(row):
                add([bit if (word >> j) & 1 else -bit])
    past, future = writes
    for t, (on, ctrl, dst) in enumerate(zip(active, controls, targets)):
        old, new = states[t], states[t + 1]
        mask = cnf.new(n)
        add([-on, *mask])
        cnf.clauses.extend([-bit, on] for bit in mask)
        if t:
            cnf.clauses.extend(old)
            cnf.clauses.extend(list(column) for column in zip(*old))
        for i, (old_row, new_row) in enumerate(zip(old, new)):
            c, d = ctrl[i], dst[i]
            for j, (a, b, x) in enumerate(zip(old_row, new_row, mask)):
                # The control row supplies x on both sides. b = a XOR (d AND x).
                cnf.clauses.extend((
                    [-c, -a, x], [-c, a, -x], [-c, -b, x], [-c, b, -x],
                    [d, -a, b], [d, a, -b], [x, -a, b], [x, a, -b],
                    [-d, -x, a, b], [-d, -x, -a, -b],
                ))
                if t:
                    initial = a if (start[i] >> j) & 1 else -a
                    final = a if (finish[i] >> j) & 1 else -a
                    add([past[t][i], initial])
                    add([future[t][i], final])
                    add([columns[t][j], initial if forward else final])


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


def _rank(rows):
    pivots = {}
    for row in rows:
        while row:
            pivot = row.bit_length()
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    return len(pivots)


def _at_least(cnf, lits, count):
    add = cnf.clauses.append
    if count > len(lits):
        add([cnf.false])
    elif count == 1:
        add(lits)
    elif count == len(lits):
        cnf.clauses.extend([lit] for lit in lits)
    elif count > 1:
        previous = {}
        for i, lit in enumerate(lits, 1):
            current = {}
            low = max(1, count - (len(lits) - i))
            for k in range(low, min(i, count) + 1):
                enough = current[k] = cnf.new(1)[0]
                skip = [previous[k]] if k in previous else []
                add([-enough, lit, *skip])
                if k > 1:
                    add([-enough, previous[k - 1], *skip])
            previous = current
        add([previous[count]])


def _distance(delta, inverse, target):
    relative = 0
    for j, row in enumerate(inverse):
        if (delta >> j) & 1:
            relative ^= row
    near = [j for j in range(len(inverse)) if j != target and (relative >> j) & 1]
    return bin(relative).count("1") - 1, near


def _coverage(cnf, active, sources, targets, history, initial, final):
    past, future = history
    start, start_inv = initial
    finish, finish_inv = final
    slots, n = len(active), len(start)
    add = cnf.clauses.append
    required = []
    for r, (a, b) in enumerate(zip(start, finish)):
        delta = a ^ b
        if delta:
            required.append(r)
            add([past[-1][r]])
            first, first_near = _distance(delta, start_inv, r)
            last, last_near = _distance(delta, finish_inv, r)
        for t, (src, dst) in enumerate(zip(sources, targets)):
            guard = [-dst[r], past[t][r], future[t + 1][r]]
            # A lone write adds delta. In either endpoint basis, tracing its
            # control row through a gate can change at most one coefficient.
            if not delta or t < first or t + last >= slots:
                add(guard)
                continue
            if t < first + 2:
                add(guard + [src[c] for c in first_near])
            if last:
                add(guard + [active[t + last]])
            if len(last_near) < n - 1:
                far = t + last + 2
                enough = active[far] if far < slots else cnf.false
                add(guard + [enough] + [src[c] for c in last_near])
    if 0 <= slots - len(required) < len(required):
        first_uses = cnf.new(slots)
        for t, first_use in enumerate(first_uses):
            add([-first_use] + [targets[t][r] for r in required])
            cnf.clauses.extend(
                [-first_use, -targets[t][r], -past[t][r]] for r in required
            )
        _at_least(cnf, first_uses, len(required))
    return len(required)


def _cuts(cnf, words, controls, targets):
    n, slots = len(words), len(controls)
    if n < 4 or slots < 2:
        return 0
    full = (1 << n) - 1
    masks = range(1, full, 2)
    if n > 8:
        window = (1 << (n // 2)) - 1
        rotated = [((window << i) | (window >> (n - i))) & full for i in range(n)]
        masks = {mask if mask & 1 else full ^ mask for mask in rotated}
    cuts = []
    for mask in masks:
        left = [i for i in range(n) if (mask >> i) & 1]
        right = [i for i in range(n) if not (mask >> i) & 1]
        if min(len(left), len(right)) < 2:
            continue
        a = _rank(words[i] & (full ^ mask) for i in left)
        b = _rank(words[i] & mask for i in right)
        if a or b:
            cuts.append((-(a + b), -min(a, b), mask, left, right, a, b))
    cuts.sort()
    # Only an incoming crossing can increase an off-diagonal block's rank.
    for _, _, _, left, right, a, b in cuts[:min(12, 2 * n)]:
        for src, dst, bound in ((right, left, a), (left, right, b)):
            if bound:
                crosses = cnf.new(slots)
                for cross, control, target in zip(crosses, controls, targets):
                    cnf.clauses.append([-cross] + [control[i] for i in src])
                    cnf.clauses.append([-cross] + [target[i] for i in dst])
                _at_least(cnf, crosses, bound)
    return -cuts[0][0] if cuts else 0


def _order(cnf, controls, targets, control_tails, target_tails):
    # Use target-major order in the lexicographically first shortest word.
    n = len(controls[0])
    add = cnf.clauses.append
    blocked = {}
    for t in range(len(controls) - 1):
        following = {}
        for c in range(n):
            for d in range(n):
                if c == d:
                    continue
                out = following[c, d] = cnf.new(1)[0]
                crossing = [controls[t][d], targets[t][c]]
                add([-targets[t][d], -control_tails[t][c], out])
                if d + 1 < n:
                    add([-target_tails[t][d + 1], out, *crossing])
                if (c, d) in blocked:
                    add([-blocked[c, d], out, *crossing])
                add([-out, -controls[t + 1][c], -targets[t + 1][d]])
        blocked = following


def _triples(cnf, controls, targets, target_tails):
    steps = len(controls)
    if steps < 3:
        return
    add = cnf.clauses.append
    layers = list(zip(controls, targets))
    matches = {}
    for j in range(1, steps):
        for i in range(max(0, j - 2), j):
            for a in range(2):
                for b in range(2):
                    same = matches[i, a, j, b] = cnf.new(1)[0]
                    for x, y in zip(layers[i][a], layers[j][b]):
                        add([-x, -y, same])
                        if j == i + 1 and a != b:
                            add([-same, -x, y])

    def match(i, a, j, b):
        return matches[i, a, j, b] if i < j else matches[j, b, i, a]

    orders = list(permutations(range(3)))
    for t in range(steps - 2):
        ends = [-match(t, 0, t + 2, 0), -match(t, 1, t + 2, 1)]
        # ABA shortens unless B reverses A. The reverse pair obeys ABA = BAB.
        add(ends + [match(t, 0, t + 1, 1)])
        add(ends + [match(t, 1, t + 1, 0)])
        for c, tail in enumerate(target_tails[t][1:]):
            add(ends + [-controls[t][c], -tail])
        # The shortcut commutes with both path edges and can be absorbed.
        for a, b, c in orders:
            i, j, k = t + a, t + b, t + c
            add([-match(i, 1, j, 0), -match(i, 0, k, 0), -match(j, 1, k, 1)])


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n, budget = instance["n_qubits"], instance["budget"]
    controls, targets = [], []
    meta = {"controls": controls, "targets": targets}
    if budget < 0:
        return 1, [[1], [-1]], meta
    words = [sum(bit << j for j, bit in enumerate(row)) for row in instance["target"]]
    identity = [1 << i for i in range(n)]
    # Gauss-Jordan needs at most n(n-1) clears and n-1 pivot repairs.
    steps = min(budget, max(0, n * n - 1))
    if steps == 0:
        return (0, [], meta) if words == identity else (1, [[1], [-1]], meta)

    cnf = _CNF()
    add = cnf.clauses.append
    active = cnf.new(steps)
    control_tails, target_tails = [], []
    for on in active:
        ctrl, ct = _selector(cnf, n, on)
        dst, dt = _selector(cnf, n, on)
        controls.append(ctrl)
        targets.append(dst)
        control_tails.append(ct)
        target_tails.append(dt)
        cnf.clauses.extend([-c, -d] for c, d in zip(ctrl, dst))
    cnf.clauses.extend([-b, a] for a, b in zip(active, active[1:]))

    reads = (_history(cnf, controls), _history(cnf, controls[::-1])[::-1])
    writes = (_history(cnf, targets), _history(cnf, targets[::-1])[::-1])
    inverse, transpose = _inverse(words), _transpose(words)
    _track(cnf, active, controls, targets, identity, words, writes, reads[0], True)
    # If the forward state is A, the other state is A^(-T) target^T.
    _track(cnf, active, targets, controls, transpose, identity, reads, writes[1], False)
    unit = (identity, identity)
    lower = max(
        _rank(a ^ b for a, b in zip(words, identity)),
        _coverage(cnf, active, controls, targets, writes, unit, (words, inverse)),
        _coverage(cnf, active, targets, controls, reads, (transpose, _transpose(inverse)), unit),
        _cuts(cnf, words, controls, targets),
    )
    if lower:
        add([active[lower - 1] if lower <= steps else cnf.false])
    _order(cnf, controls, targets, control_tails, target_tails)
    _triples(cnf, controls, targets, target_tails)
    return cnf.nvars, cnf.clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positive = {lit for lit in model_lits if lit > 0}
    gates = []
    for controls, targets in zip(meta["controls"], meta["targets"]):
        c = next((i for i, lit in enumerate(controls) if lit in positive), None)
        if c is None:
            break
        d = next(i for i, lit in enumerate(targets) if lit in positive)
        gates.append([c, d])
    return {"gates": gates}
