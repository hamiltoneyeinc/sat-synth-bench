from functools import lru_cache
from itertools import combinations, product


def _gates(n):
    return tuple((c, r) for r in range(n) for c in range(n) if c != r)


@lru_cache(maxsize=2)
def _local_rules(n):
    """Generate short rewrites on two or three wires, independent of the target."""
    gates = _gates(n)
    commute = [
        [c != s and d != r for d, s in gates]
        for c, r in gates
    ]
    identity = tuple(1 << r for r in range(n))
    seen = {identity}
    forbidden = set()
    rules = []

    for length in range(1, 5):
        for word in product(range(len(gates)), repeat=length):
            rows = list(identity)
            for index in word:
                c, r = gates[index]
                rows[r] ^= rows[c]
            matrix = tuple(rows)
            dominated = matrix in seen
            seen.add(matrix)
            if length < 3 or not dominated:
                continue

            trace_reduced = True
            for i, gate in enumerate(word):
                for earlier in reversed(word[:i]):
                    if not commute[gate][earlier]:
                        break
                    if earlier >= gate:
                        trace_reduced = False
                        break
                if not trace_reduced:
                    break
            if not trace_reduced:
                continue
            if length == 4 and (word[:3] in forbidden or word[1:] in forbidden):
                continue

            pattern = tuple(gates[index] for index in word)
            if len({wire for gate in pattern for wire in gate}) == n:
                forbidden.add(word)
                rules.append(pattern)
    return tuple(rules)


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = instance["n_qubits"]
    target = instance["target"]
    budget = instance["budget"]
    if budget < 0:
        return 1, [[1], [-1]], {}

    identity = [[int(r == j) for j in range(n)] for r in range(n)]
    # Gauss-Jordan uses at most n(n-1) clearings and n-1 pivot additions.
    steps = min(budget, max(0, n * n - 1))
    if steps == 0:
        if all(target[r][j] == identity[r][j] for r in range(n) for j in range(n)):
            return 0, [], {}
        return 1, [[1], [-1]], {}

    false = 1
    nvars = 1
    clauses = [[-false]]

    def new_var():
        nonlocal nvars
        nvars += 1
        return nvars

    def emit(*literals):
        if -false not in literals:
            clauses.append([lit for lit in literals if lit != false] or [false])

    def disjoin(literals):
        if not literals:
            return false
        if len(literals) == 1:
            return literals[0]
        output = new_var()
        for lit in literals:
            emit(-lit, output)
        emit(-output, *literals)
        return output

    def ordered_choices(enabled):
        choices = [new_var() for _ in range(n)]
        suffix = [enabled] + [new_var() for _ in range(n - 2)] + [choices[-1], false]
        for i in range(n - 1):
            choice, rest, total = choices[i], suffix[i + 1], suffix[i]
            emit(-choice, -rest)
            emit(-choice, total)
            emit(-rest, total)
            emit(-total, choice, rest)
        return choices, suffix

    alphabet = _gates(n)
    enabled = [new_var() for _ in range(steps)]
    controls, targets = [], []
    control_suffixes, target_suffixes = [], []
    gates = []
    for active in enabled:
        control, control_suffix = ordered_choices(active)
        dest, target_suffix = ordered_choices(active)
        controls.append(control)
        targets.append(dest)
        control_suffixes.append(control_suffix)
        target_suffixes.append(target_suffix)
        layer = {}
        for r in range(n):
            emit(-control[r], -dest[r])
        for c, r in alphabet:
            gate = new_var()
            layer[c, r] = gate
            emit(-gate, control[c])
            emit(-gate, dest[r])
            emit(-control[c], -dest[r], gate)
        gates.append(layer)

    # Fill from the two endpoints alternately, leaving all padding in the middle.
    order = [i // 2 if i % 2 == 0 else steps - 1 - i // 2 for i in range(steps)]
    for earlier, later in zip(order, order[1:]):
        emit(-enabled[later], enabled[earlier])

    changed_rows = [r for r in range(n) if any(
        target[r][j] != identity[r][j] for j in range(n)
    )]
    changed_columns = [j for j in range(n) if any(
        target[r][j] != identity[r][j] for r in range(n)
    )]
    for r in changed_rows:
        emit(*(dest[r] for dest in targets))
    # Until wire j is a control, column j stays equal to the j-th basis vector.
    for j in changed_columns:
        emit(*(control[j] for control in controls))
    for t in order[:max(len(changed_rows), len(changed_columns))]:
        emit(enabled[t])

    # The first transition from identity toggles exactly the entry (target, control).
    first = [
        [-false if r == j else gates[0][j, r] for j in range(n)]
        for r in range(n)
    ]
    if steps == 1:
        for r in range(n):
            for j, bit in enumerate(first[r]):
                emit(bit if target[r][j] else -bit)
    else:
        states = [None, first]
        for _ in range(2, steps):
            states.append([[new_var() for _ in range(n)] for _ in range(n)])

        for t in range(1, steps - 1):
            before, after = states[t], states[t + 1]
            # The control row is unchanged, so either side can supply its bits.
            source = before if t < (steps + 1) // 2 else after
            selected = [new_var() for _ in range(n)]
            emit(-enabled[t], *selected)
            for j, bit in enumerate(selected):
                emit(enabled[t], -bit)
                for c, control in enumerate(controls[t]):
                    value = source[c][j]
                    emit(-control, -value, bit)
                    emit(-control, value, -bit)

            for r, dest in enumerate(targets[t]):
                for j, bit in enumerate(selected):
                    a, b = before[r][j], after[r][j]
                    # a XOR b is equivalent to dest AND bit.
                    emit(dest, -a, b)
                    emit(dest, a, -b)
                    emit(bit, -a, b)
                    emit(bit, a, -b)
                    emit(-dest, -bit, a, b)
                    emit(-dest, -bit, -a, -b)

        # Read the last control row from the fixed target and run the gate backward.
        for j in range(n):
            sources = [controls[-1][c] for c in range(n) if target[c][j]]
            bit = enabled[-1] if len(sources) == n else disjoin(sources)
            for r, dest in enumerate(targets[-1]):
                value = states[-1][r][j]
                flip = -value if target[r][j] else value
                emit(-flip, dest)
                emit(-flip, bit)
                emit(-dest, -bit, flip)

        def add_coverage(roles, endpoint, backward=False, columns=False):
            used = None
            indices = range(steps - 1, 0, -1) if backward else range(steps - 1)
            for t in indices:
                choices = roles[t]
                used = choices if used is None else [
                    disjoin((earlier, choice)) for earlier, choice in zip(used, choices)
                ]
                state = states[t if backward else t + 1]
                for r, row in enumerate(state):
                    for j, bit in enumerate(row):
                        emit(used[j if columns else r], bit if endpoint[r][j] else -bit)

        add_coverage(targets, identity)
        add_coverage(targets, target, backward=True)
        add_coverage(controls, identity, columns=True)
        for state in states[2:]:
            for row in state:
                emit(*row)
            for column in zip(*state):
                emit(*column)

    # A shortest, lexicographically first circuit cannot move a gate left past
    # commuting gates to precede a larger gate, or cancel an identical gate.
    blocked = {}
    for t in range(steps):
        following = {}
        for c, r in alphabet:
            if t:
                emit(-blocked[c, r], -gates[t][c, r])
            if t == steps - 1:
                continue
            flag = new_var()
            following[c, r] = flag
            control_conflict, target_conflict = controls[t][r], targets[t][c]
            if t:
                emit(-blocked[c, r], control_conflict, target_conflict, flag)
            emit(-target_suffixes[t][r + 1], control_conflict, target_conflict, flag)
            emit(-targets[t][r], -control_suffixes[t][c], flag)
        blocked = following

    # Every forbidden word has a shorter or lexicographically smaller replacement.
    if steps >= 3:
        for size in range(2, min(3, n) + 1):
            rules = _local_rules(size)
            for wires in combinations(range(n), size):
                for pattern in rules:
                    word = tuple((wires[c], wires[r]) for c, r in pattern)
                    for t in range(steps - len(word) + 1):
                        emit(*(-gates[t + i][gate] for i, gate in enumerate(word)))

    return nvars, clauses, {"controls": controls, "targets": targets}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positive = {lit for lit in model_lits if lit > 0}
    gates = []
    for controls, targets in zip(meta.get("controls", ()), meta.get("targets", ())):
        control = next((c for c, lit in enumerate(controls) if lit in positive), None)
        if control is not None:
            target = next(r for r, lit in enumerate(targets) if lit in positive)
            gates.append([control, target])
    return {"gates": gates}
