"""CNF encoding of bounded CNOT synthesis over GF(2)."""

from itertools import permutations


def _selector(n, active, fresh, add):
    """Choose one index when active and expose suffix disjunctions."""
    choice = fresh(n)
    tail = [active] + fresh(n - 2) + choice[-1:]
    for i in range(n - 1):
        value, here, later = choice[i], tail[i], tail[i + 1]
        add([-value, here])
        add([-later, here])
        add([-value, -later])
        add([-here, value, later])
    return choice, tail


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


def _at_least(lits, required, fresh, add):
    if required == 1:
        add(lits)
        return
    if required == len(lits):
        for lit in lits:
            add([lit])
        return

    # A demanded prefix count can be met by skipping or taking this literal.
    previous = {}
    for i, lit in enumerate(lits, 1):
        current = {}
        low = max(1, required - (len(lits) - i))
        for count in range(low, min(i, required) + 1):
            enough = fresh(1)[0]
            skip = [previous[count]] if count in previous else []
            add([-enough, lit] + skip)
            if count > 1:
                add([-enough, previous[count - 1]] + skip)
            current[count] = enough
        previous = current
    add([previous[required]])


def _cut_bounds(target, controls, targets, fresh, add):
    """Each directed crossing increases its off-diagonal block rank by at most one."""
    n, steps = len(target), len(controls)
    if n < 4 or steps < 2:
        return

    full = (1 << n) - 1
    rows = [sum(bit << i for i, bit in enumerate(row)) for row in target]
    if n <= 8:
        masks = range(1, full, 2)
    else:
        window = (1 << (n // 2)) - 1
        samples = set()
        for i in range(n):
            shifted = window << i
            mask = (shifted & full) | (shifted >> n)
            samples.add(mask if mask & 1 else full ^ mask)
        masks = sorted(samples)

    cuts = []
    for mask in masks:
        size = mask.bit_count()
        if min(size, n - size) < 2:
            continue
        left = [i for i in range(n) if mask & (1 << i)]
        right = [i for i in range(n) if not mask & (1 << i)]
        other = full ^ mask
        into_left = _rank(rows[i] & other for i in left)
        into_right = _rank(rows[i] & mask for i in right)
        if max(into_left, into_right) >= 2:
            cuts.append((-(into_left + into_right), -min(into_left, into_right),
                         mask, left, right, into_left, into_right))

    for _, _, _, left, right, into_left, into_right in sorted(cuts)[:min(12, 2 * n)]:
        for source, dest, bound in ((right, left, into_left),
                                    (left, right, into_right)):
            if not 1 <= bound <= steps:
                continue
            crossings = fresh(steps)
            for crossing, control, target_row in zip(crossings, controls, targets):
                add([-crossing] + [control[i] for i in source])
                add([-crossing] + [target_row[i] for i in dest])
            _at_least(crossings, bound, fresh, add)


def _commuting_order(controls, targets, control_tails, target_tails, fresh, add):
    """Keep the lexicographically first shortest word, ordered by target then control."""
    n = len(controls[0])
    previous = [None] * (n * n)
    for s in range(len(controls) - 1):
        following = [None] * (n * n)
        for t in range(n):
            for c in range(n):
                if c == t:
                    continue
                index = t * n + c
                blocked = fresh(1)[0]
                following[index] = blocked
                # The current gate commutes with c -> t if it avoids both crossings.
                noncommutes = [targets[s][c], controls[s][t]]
                if t + 1 < n:
                    add([-target_tails[s][t + 1], blocked] + noncommutes)
                add([-targets[s][t], -control_tails[s][c], blocked])
                if previous[index] is not None:
                    add([-previous[index], blocked] + noncommutes)
                add([-blocked, -controls[s + 1][c], -targets[s + 1][t]])
        previous = following


def _short_words(controls, targets, target_tails, fresh, add):
    """Remove reducible triples and orient the two three-gate swap words."""
    steps = len(controls)
    if steps < 3:
        return
    selectors = list(zip(controls, targets))
    matches = {}

    for j in range(1, steps):
        for i in range(max(0, j - 2), j):
            for a in range(2):
                for b in range(2):
                    match = fresh(1)[0]
                    matches[i, a, j, b] = match
                    for x, y in zip(selectors[i][a], selectors[j][b]):
                        add([-x, -y, match])
                        if j == i + 1 and a != b:
                            add([-x, y, -match])

    def same(i, a, j, b):
        if i < j:
            return matches[i, a, j, b]
        return matches[j, b, i, a]

    orders = list(permutations(range(3)))
    for s in range(steps - 2):
        last = s + 2
        different_ends = [-same(s, 0, last, 0), -same(s, 1, last, 1)]
        first_control = same(s, 0, s + 1, 1)
        first_target = same(s, 1, s + 1, 0)

        # A B A shortens when exactly one of the two crossings is present.
        add(different_ends + [-first_control, first_target])
        add(different_ends + [first_control, -first_target])

        # Opposite gates give A B A = B A B.
        opposite = different_ends + [-first_control, -first_target]
        for c, higher_target in enumerate(target_tails[s][1:]):
            add(opposite + [-controls[s][c], -higher_target])

        # Two directed path edges and their shortcut shorten in any order.
        for a, b, shortcut in orders:
            i, j, k = s + a, s + b, s + shortcut
            add([-same(i, 1, j, 0), -same(i, 0, k, 0), -same(j, 1, k, 1)])


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = instance["n_qubits"]
    budget = instance["budget"]
    target = instance["target"]
    controls, targets = [], []
    meta = {"controls": controls, "targets": targets}
    if budget < 0:
        return 1, [[1], [-1]], meta

    # Row reduction needs at most n-1 pivot additions and n(n-1) clearings.
    steps = min(budget, max(0, n * n - 1))
    clauses = []
    add = clauses.append
    nvars = 0

    def fresh(count):
        nonlocal nvars
        first = nvars + 1
        nvars += count
        return list(range(first, nvars + 1))

    state = [fresh(n) for _ in range(n)]
    for r, row in enumerate(state):
        for j, bit in enumerate(row):
            add([bit if r == j else -bit])

    control_tails, target_tails = [], []
    active_steps = fresh(steps)
    for s, active in enumerate(active_steps):
        if s:
            add([-active, active_steps[s - 1]])
        control, control_tail = _selector(n, active, fresh, add)
        write, write_tail = _selector(n, active, fresh, add)
        controls.append(control)
        targets.append(write)
        control_tails.append(control_tail)
        target_tails.append(write_tail)

        following = [fresh(n) for _ in range(n)]
        source = fresh(n)
        add([-active] + source)
        for value in source:
            add([-value, active])
        for r in range(n):
            read, change = control[r], write[r]
            add([-read, -change])
            for before, after, value in zip(state[r], following[r], source):
                # The control row is identical on both sides of the gate.
                add([-read, -before, value])
                add([-read, before, -value])
                add([-read, -after, value])
                add([-read, after, -value])

                # after = before XOR (change AND value).
                add([change, -before, after])
                add([change, before, -after])
                add([value, -before, after])
                add([value, before, -after])
                add([-change, -value, before, after])
                add([-change, -value, -before, -after])
        state = following

    for row, values in zip(state, target):
        for bit, value in zip(row, values):
            add([bit if value else -bit])

    if steps:
        changed_rows = changed_columns = 0
        for i in range(n):
            if any(target[i][j] != (i == j) for j in range(n)):
                add([write[i] for write in targets])
                changed_rows += 1
            if any(target[j][i] != (i == j) for j in range(n)):
                add([control[i] for control in controls])
                changed_columns += 1
        minimum = max(changed_rows, changed_columns)
        if 0 < minimum <= steps:
            add([active_steps[minimum - 1]])

        _commuting_order(controls, targets, control_tails, target_tails, fresh, add)
        _short_words(controls, targets, target_tails, fresh, add)
        _cut_bounds(target, controls, targets, fresh, add)

    return nvars, clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    model = set(model_lits)
    gates = []
    for controls, targets in zip(meta["controls"], meta["targets"]):
        control = next((i for i, lit in enumerate(controls) if lit in model), None)
        if control is None:
            break
        target = next(i for i, lit in enumerate(targets) if lit in model)
        gates.append([control, target])
    return {"gates": gates}
