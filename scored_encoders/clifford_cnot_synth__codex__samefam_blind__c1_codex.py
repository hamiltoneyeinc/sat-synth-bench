"""SAT encoding of bounded CNOT synthesis over GF(2)."""


class _CNF:
    def __init__(self):
        self.nvars = 0
        self.clauses = []

    def new(self, count):
        first = self.nvars + 1
        self.nvars += count
        return list(range(first, self.nvars + 1))

    def var(self):
        self.nvars += 1
        return self.nvars


def _choice(cnf, n, idle):
    choices = cnf.new(n)
    suffix = choices[:]
    for i in range(n - 2, -1, -1):
        choice, higher = choices[i], suffix[i + 1]
        selected = suffix[i] = cnf.var()
        cnf.clauses.extend((
            [-choice, selected], [-higher, selected],
            [-selected, choice, higher], [-choice, -higher],
        ))
    cnf.clauses.extend(([idle, suffix[0]], [-idle, -suffix[0]]))
    return choices, suffix


def _fix(cnf, rows, values):
    for row, value in zip(rows, values):
        for j, bit in enumerate(row):
            cnf.clauses.append([bit if (value >> j) & 1 else -bit])


def _track(cnf, sources, destinations, idle, start, finish):
    n = len(start)
    before = [cnf.new(n) for _ in start]
    _fix(cnf, before, start)
    for step, (source, dest, noop) in enumerate(zip(sources, destinations, idle)):
        after = [cnf.new(n) for _ in start]
        mask = cnf.new(n)
        cnf.clauses.append([noop, *mask])
        cnf.clauses.extend([-noop, bit] for bit in (-value for value in mask))
        for control, target, old_row, new_row in zip(source, dest, before, after):
            for old, new, bit in zip(old_row, new_row, mask):
                # The selected control row equals the mask on both sides.
                # Each output bit is old XOR (target AND bit).
                cnf.clauses.extend((
                    [-control, -old, bit], [-control, old, -bit],
                    [-control, -new, bit], [-control, new, -bit],
                    [target, -old, new], [target, old, -new],
                    [bit, -old, new], [bit, old, -new],
                    [-target, -bit, -old, -new], [-target, -bit, old, new],
                ))
        if step + 1 < len(idle):
            cnf.clauses.extend(after)
            cnf.clauses.extend(list(column) for column in zip(*after))
        before = after
    _fix(cnf, before, finish)


def _symmetry(cnf, controls, targets, control_suffixes, target_suffixes, n):
    # In the lexicographically first shortest word, a gate cannot pass a
    # larger commuting gate, or meet an identical gate it could cancel.
    blocked = {}
    for t, (control, target) in enumerate(zip(controls, targets)):
        following = {}
        for c in range(n):
            for d in range(n):
                if c == d:
                    continue
                previous = blocked.get((c, d))
                if previous is not None:
                    cnf.clauses.append([-previous, -control[c], -target[d]])
                if t + 1 == len(controls):
                    continue
                flag = following[c, d] = cnf.var()
                if previous is not None:
                    cnf.clauses.append([-previous, control[d], target[c], flag])
                if c + 1 < n:
                    cnf.clauses.append([
                        -control_suffixes[t][c + 1], control[d], target[c], flag,
                    ])
                cnf.clauses.append([-control[c], -target_suffixes[t][d], flag])
                if t == 0:
                    continue
                # For a one-sided noncommuting pair, g h g is h followed
                # by the CNOT on the outer endpoints of the directed chain.
                # Reversed edges instead satisfy g h g = h g h.
                ends = [
                    -controls[t - 1][c], -targets[t - 1][d],
                    -controls[t + 1][c], -targets[t + 1][d],
                ]
                if c > d:
                    cnf.clauses.extend((ends + [-control[d]], ends + [-target[c]]))
                else:
                    cnf.clauses.extend((
                        ends + [-control[d], target[c]],
                        ends + [-target[c], control[d]],
                    ))
        blocked = following


def _prefix_or(cnf, literals):
    prefix = []
    for literal in literals:
        if not prefix:
            prefix.append(literal)
            continue
        previous = prefix[-1]
        current = cnf.var()
        cnf.clauses.extend((
            [-previous, current], [-literal, current], [previous, literal, -current],
        ))
        prefix.append(current)
    return prefix


def _at_most(cnf, literals, limit):
    if limit == 0:
        cnf.clauses.extend([-literal] for literal in literals)
        return
    previous = []
    for i, literal in enumerate(literals):
        if len(previous) == limit:
            cnf.clauses.append([-literal, -previous[-1]])
        if i + 1 == len(literals):
            break
        current = cnf.new(min(limit, i + 1))
        cnf.clauses.append([-literal, current[0]])
        for j, threshold in enumerate(previous):
            cnf.clauses.append([-threshold, current[j]])
            if j + 1 < len(current):
                cnf.clauses.append([-literal, -threshold, current[j + 1]])
        previous = current


def _coverage(cnf, choices, idle, required):
    # A changed row needs a write. An unchanged row cannot be written
    # exactly once, since a CNOT always adds a nonzero row.
    for i, hits in enumerate(zip(*choices)):
        if i in required:
            cnf.clauses.append(list(hits))
        elif len(hits) <= 12:
            for t, hit in enumerate(hits):
                cnf.clauses.append([-hit, *hits[:t], *hits[t + 1:]])
        else:
            past = _prefix_or(cnf, hits[:-1])
            future = _prefix_or(cnf, hits[:0:-1])[::-1]
            for t, hit in enumerate(hits):
                clause = [-hit]
                if t:
                    clause.append(past[t - 1])
                if t + 1 < len(hits):
                    clause.append(future[t])
                cnf.clauses.append(clause)

    # Every required role consumes a distinct first-use slot.
    slack = len(idle) - len(required)
    if 0 <= slack < len(required):
        extras = cnf.new(len(idle))
        cnf.clauses.extend([-noop, extra] for noop, extra in zip(idle, extras))
        for i, hits in enumerate(zip(*choices)):
            if i in required:
                past = _prefix_or(cnf, hits[:-1])
                cnf.clauses.extend(
                    [-seen, -hit, extra]
                    for seen, hit, extra in zip(past, hits[1:], extras[1:])
                )
            else:
                cnf.clauses.extend([-hit, extra] for hit, extra in zip(hits, extras))
        _at_most(cnf, extras, slack)


def _inverse_diagonal(matrix, identity):
    left, right = matrix[:], identity[:]
    n = len(left)
    for i, bit in enumerate(identity):
        if not left[i] & bit:
            pivot = next(j for j in range(i + 1, n) if left[j] & bit)
            left[i] ^= left[pivot]
            right[i] ^= right[pivot]
        for j in range(n):
            if j != i and left[j] & bit:
                left[j] ^= left[i]
                right[j] ^= right[i]
    return [bool(row & bit) for row, bit in zip(right, identity)]


def _precedes(cnf, earlier, later):
    past = _prefix_or(cnf, earlier[:-1])
    witnesses = cnf.new(len(past))
    for witness, seen, hit in zip(witnesses, past, later[1:]):
        cnf.clauses.extend(([-witness, seen], [-witness, hit]))
    cnf.clauses.append(witnesses)


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = instance["n_qubits"]
    budget = instance["budget"]
    controls, targets = [], []
    meta = {"controls": controls, "targets": targets}
    if budget < 0:
        return 1, [[1], [-1]], meta
    if n == 0:
        return 0, [], meta

    matrix = [sum(bit << j for j, bit in enumerate(row)) for row in instance["target"]]
    identity = [1 << i for i in range(n)]
    # Gauss-Jordan takes at most n(n-1) clears and n-1 pivot repairs.
    steps = min(budget, n * n - 1)
    cnf = _CNF()
    idle = cnf.new(steps)
    control_suffixes, target_suffixes = [], []
    for noop in idle:
        control, control_suffix = _choice(cnf, n, noop)
        target, target_suffix = _choice(cnf, n, noop)
        controls.append(control)
        targets.append(target)
        control_suffixes.append(control_suffix)
        target_suffixes.append(target_suffix)
        cnf.clauses.extend([-c, -d] for c, d in zip(control, target))
    cnf.clauses.extend([-a, b] for a, b in zip(idle, idle[1:]))

    _track(cnf, controls, targets, idle, identity, matrix)
    if steps:
        transpose = [
            sum(((row >> i) & 1) << j for j, row in enumerate(matrix))
            for i in range(n)
        ]
        # If A is the first track and M is the target, the second track
        # is A^{-T} M^T. Swapping each gate's roles gives its transition.
        _track(cnf, targets, controls, idle, transpose, identity)
        changed_rows = {i for i in range(n) if matrix[i] != identity[i]}
        changed_cols = {i for i in range(n) if transpose[i] != identity[i]}
        minimum = max(len(changed_rows), len(changed_cols))
        cnf.clauses.extend([-noop] for noop in idle[:minimum])
        _coverage(cnf, targets, idle, changed_rows)
        _coverage(cnf, controls, idle, changed_cols)
        _symmetry(cnf, controls, targets, control_suffixes, target_suffixes, n)

    if steps >= 2:
        inverse_diag = _inverse_diagonal(matrix, identity)
        for i, bit in enumerate(identity):
            # Column i stays e_i until the first control on i. A zero
            # diagonal needs a later write to i. Reverse the word for M^{-1}.
            c = [row[i] for row in controls]
            d = [row[i] for row in targets]
            if not matrix[i] & bit:
                _precedes(cnf, c, d)
            if not inverse_diag[i]:
                _precedes(cnf, d, c)

    return cnf.nvars, cnf.clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positive = {literal for literal in model_lits if literal > 0}
    gates = []
    for control, target in zip(meta["controls"], meta["targets"]):
        c = next((i for i, literal in enumerate(control) if literal in positive), None)
        if c is None:
            break
        d = next(i for i, literal in enumerate(target) if literal in positive)
        gates.append([c, d])
    return {"gates": gates}
