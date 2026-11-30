from itertools import permutations


class _CNF:
    def __init__(self):
        self.nvars = 1
        self.clauses = [[1]]

    def var(self):
        self.nvars += 1
        return self.nvars

    def add(self, *lits):
        if 1 not in lits:
            self.clauses.append([lit for lit in lits if lit != -1] or [-1])

    def either(self, a, b):
        if a == -1:
            return b
        if b == -1:
            return a
        out = self.var()
        self.add(-a, out)
        self.add(-b, out)
        self.add(a, b, -out)
        return out

    def choice(self, bits, active):
        """Select exactly one bit when active and expose suffix disjunctions."""
        suffix = [-1] * (len(bits) + 1)
        for i in range(len(bits) - 1, -1, -1):
            self.add(-bits[i], -suffix[i + 1])
            suffix[i] = self.either(bits[i], suffix[i + 1])
        self.add(-active, suffix[0])
        self.add(active, -suffix[0])
        return suffix


def _at_most(cnf, lits, limit):
    counts = [1]
    for i, lit in enumerate(lits):
        if len(counts) > limit:
            cnf.add(-lit, -counts[limit])
        if i + 1 == len(lits):
            break
        updated = [1]
        for j in range(1, min(limit, i + 1) + 1):
            out = cnf.var()
            if j < len(counts):
                cnf.add(-counts[j], out)
            cnf.add(-lit, -counts[j - 1], out)
            updated.append(out)
        counts = updated


def _inverse_transpose(target):
    n = len(target)
    rows = [(1 << (n + i)) | sum(bit << j for j, bit in enumerate(row))
            for i, row in enumerate(target)]
    upper = 0
    for col in range(n):
        mask = 1 << col
        if not rows[col] & mask:
            pivot = next((r for r in range(col + 1, n) if rows[r] & mask), -1)
            if pivot == -1:
                return None, 0
            rows[col] ^= rows[pivot]
            upper += 1
        for r in range(n):
            if r != col and rows[r] & mask:
                rows[r] ^= rows[col]
                upper += 1
    return [[(row >> (n + col)) & 1 for row in rows] for col in range(n)], upper


def _delta(cnf, a, b):
    if abs(a) == 1:
        return -b if a == 1 else b
    if abs(b) == 1:
        return -a if b == 1 else a
    out = cnf.var()
    cnf.add(-a, -b, -out)
    cnf.add(a, b, -out)
    cnf.add(-a, b, out)
    cnf.add(a, -b, out)
    return out


def _prefix_hits(cnf, writes):
    prefix = [[-1] * len(writes[0])]
    for write in writes:
        prefix.append([cnf.either(a, b) for a, b in zip(prefix[-1], write)])
    return prefix


def _anchors(cnf, states, start, goal, writes, active):
    steps = len(writes)
    prefix = _prefix_hits(cnf, writes)
    suffix = _prefix_hits(cnf, writes[::-1])[::-1]
    required = [a != b for a, b in zip(start, goal)]
    for r, needed in enumerate(required):
        if needed:
            cnf.add(prefix[-1][r])
        else:
            for t, write in enumerate(writes):
                cnf.add(-write[r], prefix[t][r], suffix[t + 1][r])

    for t in range(1, steps):
        for r, row in enumerate(states[t]):
            before, after = prefix[t][r], suffix[t][r]
            if required[r]:
                cnf.add(before, after)
            for bit, initial, final in zip(row, start[r], goal[r]):
                cnf.add(before, bit if initial else -bit)
                cnf.add(after, bit if final else -bit)

    count = sum(required)
    if count > steps:
        _at_most(cnf, [hit for hit, need in zip(prefix[-1], required) if need], steps)
        return
    if count:
        cnf.add(active[count - 1])

    slack = steps - count
    optional = [hit for hit, need in zip(prefix[-1], required) if not need]
    if slack < 2 * len(optional):
        _at_most(cnf, optional, slack // 2)

    if slack < count:
        # Exactly count slots are first hits of required rows, in either direction.
        for previous in (prefix[:-1], suffix[1:]):
            penalties = []
            for enabled, write, seen in zip(active, writes, previous):
                penalty = cnf.var()
                penalties.append(penalty)
                cnf.add(enabled, penalty)
                for r, hit in enumerate(write):
                    cnf.add(-hit, -seen[r] if required[r] else -1, penalty)
            _at_most(cnf, penalties, slack)


def _frame(cnf, start, goal, reads, writes, active):
    n = len(start)
    states = [[[1 if bit else -1 for bit in row] for row in start]]
    for _ in range(len(active) - 1):
        states.append([[cnf.var() for _ in range(n)] for _ in range(n)])
    states.append([[1 if bit else -1 for bit in row] for row in goal])

    for t, (read, write, enabled) in enumerate(zip(reads, writes, active)):
        before, after = states[t], states[t + 1]
        source = [cnf.var() for _ in range(n)]
        cnf.add(-enabled, *source)
        deltas = []
        for r, (old, new) in enumerate(zip(before, after)):
            changes = []
            for a, b, s in zip(old, new, source):
                cnf.add(-read[r], -s, a)
                cnf.add(-read[r], s, -a)
                cnf.add(-read[r], -s, b)
                cnf.add(-read[r], s, -b)
                d = _delta(cnf, a, b)
                changes.append(d)
                cnf.add(-d, write[r])
                cnf.add(-d, s)
                cnf.add(d, -write[r], -s)
            cnf.add(-write[r], *changes)
            cnf.add(*new)
            deltas.append(changes)
        for j, s in enumerate(source):
            cnf.add(-s, enabled)
            cnf.add(-s, *(row[j] for row in deltas))

    _anchors(cnf, states, start, goal, writes, active)


def _symmetry(cnf, gates, control, target, control_ge, target_ge):
    steps = len(gates)
    # A shortest lexicographically least word has no sortable commuting
    # inversion, cancellable repeat, or repeat with a single chain blocker.
    for gate in gates[0]:
        r, c = gate
        reverse = (c, r)
        forbidden = seen = blocked = -1
        for t, choice in enumerate(gates):
            selected = choice[gate]
            cnf.add(-forbidden, -selected)
            cnf.add(-blocked, -selected)
            if t + 2 < steps:
                middle = gates[t + 1][reverse] if gate < reverse else -1
                cnf.add(-selected, -gates[t + 2][gate], middle)
            if t + 1 == steps:
                break

            into_control, out_of_target = target[t][c], control[t][r]
            f, s, b = cnf.var(), cnf.var(), cnf.var()
            cnf.add(-forbidden, into_control, out_of_target, f)
            cnf.add(-target_ge[t][r + 1], into_control, out_of_target, f)
            cnf.add(-target[t][r], -control_ge[t][c], f)
            cnf.add(-selected, s)
            cnf.add(-seen, into_control, out_of_target, s)
            cnf.add(-blocked, into_control, out_of_target, b)
            cnf.add(-seen, -into_control, choice[reverse], b)
            cnf.add(-seen, -out_of_target, choice[reverse], b)
            forbidden, seen, blocked = f, s, b

    n = len(control[0])
    if steps >= 3 and n <= 12:
        windows = list(zip(gates, gates[1:], gates[2:]))
        for i, j, k in permutations(range(n), 3):
            # The shortcut commutes with both chain gates. Including it
            # reverses the chain product, so two gates suffice.
            a, b, shortcut = (j, i), (k, j), (k, i)
            for x, y in ((a, b), (b, a)):
                if shortcut < x:
                    first, second, third = shortcut, x, y
                elif shortcut < y:
                    first, second, third = x, shortcut, y
                else:
                    first, second, third = x, y, shortcut
                for left, middle, right in windows:
                    cnf.add(-left[first], -middle[second], -right[third])


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = instance["n_qubits"]
    goal = instance["target"]
    budget = instance["budget"]
    empty = {"steps": []}
    if budget < 0:
        return 1, [[1], [-1]], empty
    start = [[int(r == c) for c in range(n)] for r in range(n)]
    if not n or not budget:
        return (0, [], empty) if goal == start else (1, [[1], [-1]], empty)

    dual_goal, upper = _inverse_transpose(goal)
    if dual_goal is None:
        return 1, [[1], [-1]], empty
    # Reversing the elimination row additions yields a feasible circuit.
    steps = min(budget, max(1, upper))
    cnf = _CNF()
    active = [cnf.var() for _ in range(steps)]
    control, target, control_ge, target_ge, gates = [], [], [], [], []
    pairs = [(r, c) for r in range(n) for c in range(n) if r != c]
    for t, enabled in enumerate(active):
        if t:
            cnf.add(-enabled, active[t - 1])
        read = [cnf.var() for _ in range(n)]
        write = [cnf.var() for _ in range(n)]
        control.append(read)
        target.append(write)
        control_ge.append(cnf.choice(read, enabled))
        target_ge.append(cnf.choice(write, enabled))
        for c, r in zip(read, write):
            cnf.add(-c, -r)
        choice = {pair: cnf.var() for pair in pairs}
        for (r, c), gate in choice.items():
            cnf.add(-gate, read[c])
            cnf.add(-gate, write[r])
            cnf.add(-read[c], -write[r], gate)
        gates.append(choice)

    _frame(cnf, start, goal, control, target, active)
    # Left multiplication by a CNOT acts on the inverse transpose with
    # its control and target exchanged.
    _frame(cnf, start, dual_goal, target, control, active)
    _symmetry(cnf, gates, control, target, control_ge, target_ge)
    return cnf.nvars, cnf.clauses, {"steps": list(zip(active, control, target))}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positive = {lit for lit in model_lits if lit > 0}
    gates = []
    for enabled, control, target in meta["steps"]:
        if enabled in positive:
            c = next(i for i, var in enumerate(control) if var in positive)
            r = next(i for i, var in enumerate(target) if var in positive)
            gates.append([c, r])
    return {"gates": gates}
