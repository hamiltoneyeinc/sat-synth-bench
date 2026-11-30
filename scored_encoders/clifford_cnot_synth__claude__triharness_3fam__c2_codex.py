class _CNF:
    # Literal 1 is true and literal -1 is false.
    def __init__(self):
        self.nvars = 1
        self.clauses = [[1]]

    def var(self):
        self.nvars += 1
        return self.nvars

    def add(self, *lits):
        clause = []
        seen = set()
        for lit in lits:
            if lit == 1 or -lit in seen:
                return
            if lit != -1 and lit not in seen:
                seen.add(lit)
                clause.append(lit)
        self.clauses.append(clause or [-1])

    def either(self, lits):
        if 1 in lits:
            return 1
        args = [lit for lit in lits if lit != -1]
        if not args:
            return -1
        if len(args) == 1:
            return args[0]
        out = self.var()
        self.add(-out, *args)
        for lit in args:
            self.add(-lit, out)
        return out

    def both(self, a, b):
        if a == -1 or b == -1 or a == -b:
            return -1
        if a == 1 or a == b:
            return b
        if b == 1:
            return a
        out = self.var()
        self.add(-out, a)
        self.add(-out, b)
        self.add(out, -a, -b)
        return out


def _choice(cnf, active, n):
    # A monotone threshold chain has one falling edge when active.
    ge = [active] + [cnf.var() for _ in range(n - 1)] + [-1]
    selected = []
    for a, b in zip(ge, ge[1:]):
        cnf.add(a, -b)
        selected.append(cnf.both(a, -b))
    return selected, ge


def _symmetry(cnf, choices, n):
    # Take the lexicographically first shortest word, ordered by target
    # then control. A gate can move left across any commuting suffix.
    blocked = {}
    for t, (ctrl, dst, ctrl_ge, dst_ge) in enumerate(choices):
        following = {}
        for d in range(n):
            for c in range(n):
                if c == d:
                    continue
                gate = (c, d)
                if t:
                    cnf.add(-blocked[gate], -ctrl[c], -dst[d])
                if t + 1 < len(choices):
                    flag = following[gate] = cnf.var()
                    cnf.add(-dst[d], -ctrl_ge[c], flag)
                    cnf.add(-dst_ge[d + 1], dst[c], ctrl[d], flag)
                    if t:
                        cnf.add(-blocked[gate], dst[c], ctrl[d], flag)

                # ABA cancels for commuting gates. With exactly one shared
                # endpoint across control and target, conjugation replaces
                # ABA by B and the CNOT joining the ends of the chain.
                # Opposite gates give a SWAP, with ABA = BAB.
                if t >= 2:
                    old_ctrl, old_dst = choices[t - 2][:2]
                    mid_ctrl, mid_dst = choices[t - 1][:2]
                    guard = (-old_ctrl[c], -old_dst[d], -ctrl[c], -dst[d])
                    if d < c:
                        cnf.add(*guard, mid_ctrl[d])
                        cnf.add(*guard, mid_dst[c])
                    else:
                        cnf.add(*guard)
        blocked = following


def _transition(cnf, states, choices, active, n):
    last = len(choices) - 1
    for t, (ctrl, dst, _, _) in enumerate(choices):
        before, after = states[t:t + 2]
        # The selected control row has the same value on both sides.
        if t == 0:
            data = ctrl
        elif t == last:
            data = [
                cnf.either([ctrl[r] for r in range(n) if after[r][j] == 1])
                for j in range(n)
            ]
        else:
            source = before if 2 * t <= last else after
            data = [cnf.var() for _ in range(n)]
            for r, row in enumerate(source):
                for bit, q in zip(row, data):
                    cnf.add(-ctrl[r], -bit, q)
                    cnf.add(-ctrl[r], bit, -q)
            for q in data:
                cnf.add(active[t], -q)
            cnf.add(-active[t], *data)

        for r, selected in enumerate(dst):
            for x, y, q in zip(before[r], after[r], data):
                cnf.add(selected, -x, y)
                cnf.add(selected, x, -y)
                cnf.add(q, -x, y)
                cnf.add(q, x, -y)
                cnf.add(-selected, -q, x, y)
                cnf.add(-selected, -q, -x, -y)


def _earlier(cnf, choices):
    result = [-1]
    for lit in choices[:-1]:
        result.append(cnf.either([result[-1], lit]))
    return result


def _uses(cnf, choices, earlier, later, changed):
    if changed:
        cnf.add(*choices)
    else:
        for lit, left, right in zip(choices, earlier, later):
            cnf.add(-lit, left, right)


def _endpoint_bounds(cnf, states, choices, changed_rows, changed_cols):
    initial, final = states[0], states[-1]
    for i in range(len(initial)):
        targets = [dst[i] for _, dst, _, _ in choices]
        earlier = _earlier(cnf, targets)
        later = _earlier(cnf, targets[::-1])[::-1]
        # Every target operation adds a nonzero row.
        _uses(cnf, targets, earlier, later, changed_rows[i])
        for t in range(1, len(choices)):
            left, right = earlier[t], later[t - 1]
            if changed_rows[i]:
                cnf.add(left, right)
            for bit, start, end in zip(states[t][i], initial[i], final[i]):
                cnf.add(left, bit if start == 1 else -bit)
                cnf.add(right, bit if end == 1 else -bit)

        controls = [ctrl[i] for ctrl, _, _, _ in choices]
        earlier = _earlier(cnf, controls)
        if changed_cols[i]:
            cnf.add(*controls)
        else:
            # A single use introduces a nonzero projection of column i
            # outside row i. Subsequent gates preserve its nonzeroness
            # because they act invertibly on that projection.
            later = _earlier(cnf, controls[::-1])[::-1]
            _uses(cnf, controls, earlier, later, False)
        for t in range(1, len(choices)):
            for r, row in enumerate(states[t]):
                cnf.add(earlier[t], row[i] if r == i else -row[i])


def _rank(rows):
    basis = {}
    for row in rows:
        while row:
            pivot = row.bit_length()
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]
    return len(basis)


def _pair_cuts(cnf, choices, target):
    n = len(target)
    if not (4 <= n <= 9 and len(choices) <= 2 * n):
        return
    masks = [sum(bit << j for j, bit in enumerate(row)) for row in target]
    full = (1 << n) - 1
    for i in range(n):
        for j in range(i + 1, n):
            if n == 4 and i != 0:
                continue
            inside = (1 << i) | (1 << j)
            outside = full ^ inside
            # Each crossing gate can increase the corresponding block's
            # rank by at most one. Operations on its rows from within
            # the same side preserve rank.
            into = _rank([masks[i] & outside, masks[j] & outside])
            out = _rank(masks[r] & inside for r in range(n) if r not in (i, j))
            if not (into or out):
                continue
            entering, leaving = [], []
            for ctrl, dst, _, _ in choices:
                c = cnf.either([ctrl[i], ctrl[j]])
                d = cnf.either([dst[i], dst[j]])
                if into:
                    entering.append(cnf.both(d, -c))
                if out:
                    leaving.append(cnf.both(c, -d))
            for need, crossing in ((into, entering), (out, leaving)):
                if need:
                    cnf.add(*crossing)
                if need == 2:
                    for t, lit in enumerate(crossing):
                        cnf.add(-lit, *crossing[:t], *crossing[t + 1:])


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = instance["n_qubits"]
    target = instance["target"]
    budget = instance["budget"]
    cnf = _CNF()

    identity = [[int(i == j) for j in range(n)] for i in range(n)]
    if n == 0 or budget <= 0:
        if budget < 0 or target != identity:
            cnf.add(-1)
        return cnf.nvars, cnf.clauses, {"choices": []}

    # Gauss-Jordan reduction needs at most one row addition to establish
    # each pivot and at most n - 1 more to clear its column.
    steps = min(budget, n * n)
    changed_rows = [row != expected for row, expected in zip(target, identity)]
    changed_cols = [any(a != b for a, b in zip(col, expected))
                    for col, expected in zip(zip(*target), zip(*identity))]
    lower = max(sum(changed_rows), sum(changed_cols))

    active = []
    choices = []
    for t in range(steps):
        used = 1 if t < lower else cnf.var()
        if active:
            cnf.add(-used, active[-1])
        active.append(used)
        ctrl, ctrl_ge = _choice(cnf, used, n)
        dst, dst_ge = _choice(cnf, used, n)
        for c, d in zip(ctrl, dst):
            cnf.add(-c, -d)
        choices.append((ctrl, dst, ctrl_ge, dst_ge))

    states = [[[1 if bit else -1 for bit in row] for row in identity]]
    for t in range(1, steps):
        # The first gate changes exactly one off-diagonal entry.
        states.append([[1 if t == 1 and i == j else cnf.var()
                        for j in range(n)] for i in range(n)])
    states.append([[1 if bit else -1 for bit in row] for row in target])

    _transition(cnf, states, choices, active, n)
    _endpoint_bounds(cnf, states, choices, changed_rows, changed_cols)
    _symmetry(cnf, choices, n)
    _pair_cuts(cnf, choices, target)
    return cnf.nvars, cnf.clauses, {
        "choices": [[ctrl, dst] for ctrl, dst, _, _ in choices]
    }


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    assigned = set(model_lits)
    assigned.add(1)
    gates = []
    for ctrl, dst in meta["choices"]:
        c = next((i for i, lit in enumerate(ctrl) if lit in assigned), None)
        if c is None:
            break
        d = next(i for i, lit in enumerate(dst) if lit in assigned)
        gates.append([c, d])
    return {"gates": gates}
