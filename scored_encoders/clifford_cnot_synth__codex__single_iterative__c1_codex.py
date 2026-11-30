"""Exact SAT encoding of bounded CNOT synthesis over GF(2)."""

from itertools import combinations


class _CNF:
    def __init__(self):
        self.nvars = 0
        self.clauses = []
        self.false = self.new(1)[0]
        self.clauses.append([-self.false])

    def new(self, count):
        first = self.nvars + 1
        self.nvars += count
        return list(range(first, first + count))

    def amo(self, lits):
        if len(lits) <= 8:
            self.clauses.extend([-a, -b] for a, b in combinations(lits, 2))
            return
        prefix = self.new(len(lits) - 1)
        self.clauses.append([-lits[0], prefix[0]])
        for i in range(1, len(lits) - 1):
            self.clauses.extend((
                [-lits[i], prefix[i]],
                [-prefix[i - 1], prefix[i]],
                [-lits[i], -prefix[i - 1]],
            ))
        self.clauses.append([-lits[-1], -prefix[-1]])


def _transpose(rows, n):
    return [sum(((row >> j) & 1) << i for i, row in enumerate(rows))
            for j in range(n)]


def _inverse_transpose(rows, n):
    work = [row | (1 << (n + i)) for i, row in enumerate(rows)]
    for j in range(n):
        bit = 1 << j
        pivot = next(i for i in range(j, n) if work[i] & bit)
        work[j], work[pivot] = work[pivot], work[j]
        for i in range(n):
            if i != j and work[i] & bit:
                work[i] ^= work[j]
    return _transpose([row >> n for row in work], n)


def _prefix(f, selectors):
    n = len(selectors[0])
    seen = [[f.false] * n, selectors[0]]
    for layer in selectors[1:]:
        current = f.new(n)
        for old, event, new in zip(seen[-1], layer, current):
            f.clauses.extend(([-old, new], [-event, new], [-new, old, event]))
        seen.append(current)
    return seen


def _trajectory(f, goal, active, source, dest, sent, written, remaining):
    clauses = f.clauses
    n, length = len(goal), len(active)
    state = [[f.new(n) for _ in range(n)] for _ in range(length + 1)]

    for i, row in enumerate(goal):
        changed = row ^ (1 << i)
        for j in range(n):
            bit = state[0][i][j]
            clauses.append([bit if i == j else -bit])
            bit = state[-1][i][j]
            clauses.append([bit if row & (1 << j) else -bit])
            if changed & (1 << j):
                # The first send from j precedes or coincides with a write to i.
                for t in range(length + 1):
                    clauses.append([sent[t][j], remaining[t][i]])
        if not changed:
            # One write alone adds a nonzero source row.
            for t in range(length):
                clauses.append([-dest[t][i], written[t][i], remaining[t + 1][i]])

    for t in range(1, length):
        for i, row in enumerate(state[t]):
            clauses.append(row)
            clauses.append([state[t][j][i] for j in range(n)])
            for j, bit in enumerate(row):
                initial = bit if i == j else -bit
                final = bit if goal[i] & (1 << j) else -bit
                clauses.extend((
                    [written[t][i], initial],
                    [sent[t][j], initial],
                    [remaining[t][i], final],
                ))

    for t, enabled in enumerate(active):
        mask = f.new(n)
        clauses.append([-enabled, *mask])
        for p in mask:
            clauses.append([enabled, -p])
        for i in range(n):
            c, d = source[t][i], dest[t][i]
            for x, y, p in zip(state[t][i], state[t + 1][i], mask):
                # A selected source is unchanged, so either boundary gives its mask.
                clauses.extend((
                    [-c, -x, p], [-c, x, -p],
                    [-c, -y, p], [-c, y, -p],
                    [d, -x, y], [d, x, -y],
                    [p, -x, y], [p, x, -y],
                    [-d, -p, x, y], [-d, -p, -x, -y],
                ))


def _canonical(f, active, controls, targets):
    n, length = len(controls[0]), len(active)
    if n < 2 or length < 2:
        return
    clauses = f.clauses
    pairs = [(c, d) for d in range(n) for c in range(n) if c != d]
    index = {pair: j for j, pair in enumerate(pairs)}
    width = len(pairs)
    gates = [f.new(width) for _ in active]

    for gate, ctrl, targ in zip(gates, controls, targets):
        for g, (c, d) in zip(gate, pairs):
            clauses.extend(([-g, ctrl[c]], [-g, targ[d]], [-ctrl[c], -targ[d], g]))
        for i in range(n):
            clauses.extend((
                [-ctrl[i], *(gate[index[i, j]] for j in range(n) if j != i)],
                [-targ[i], *(gate[index[j, i]] for j in range(n) if j != i)],
            ))

    # A larger commuting gate would violate lexicographic minimality.
    # An equal gate across a commuting interval would cancel.
    previous = [f.false] * width
    for t in range(length - 1):
        current = f.new(width)
        threshold = gates[t][-1]
        for j in range(width - 1, -1, -1):
            c, d = pairs[j]
            if j == 0:
                threshold = active[t]
            elif j < width - 1:
                above = threshold
                threshold = f.new(1)[0]
                g = gates[t][j]
                clauses.extend(([-g, threshold], [-above, threshold],
                                [-threshold, g, above]))
            x, y = targets[t][c], controls[t][d]
            old, new = previous[j], current[j]
            clauses.extend((
                [-threshold, x, y, new],
                [-old, x, y, new],
                [-new, -x], [-new, -y],
                [-new, threshold, old],
                [-new, -gates[t + 1][j]],
            ))
        previous = current

    if length < 3:
        return
    triangles = []
    if n <= 12:
        for c, d in pairs:
            for e in range(n):
                if e == c or e == d:
                    continue
                a, b, z = index[c, d], index[d, e], index[c, e]
                # z commutes with a and b. Only its least insertion can survive.
                for first, second in ((a, b), (b, a)):
                    if z < first:
                        triangles.append((z, first, second))
                    elif z < second:
                        triangles.append((first, z, second))
                    else:
                        triangles.append((first, second, z))

    for left, middle, right in zip(gates, gates[1:], gates[2:]):
        for j, (c, d) in enumerate(pairs):
            opposite = index[d, c]
            # A B A shortens unless B is opposite to A. In that case it equals B A B.
            clause = [-left[j], -right[j]]
            if j < opposite:
                clause.append(middle[opposite])
            clauses.append(clause)
        for a, b, z in triangles:
            clauses.append([-left[a], -middle[b], -right[z]])


def _cut_bounds(f, rows, cols, controls, targets):
    n, length = len(rows), len(controls)
    if not 4 <= n <= 10 or not 2 <= length <= 32:
        return
    full = (1 << n) - 1
    for i, j in combinations(range(n), 2):
        if n == 4 and i != 0:
            continue
        outside = full ^ ((1 << i) | (1 << j))
        for matrix, inside, other in ((rows, targets, controls),
                                      (cols, controls, targets)):
            a, b = matrix[i] & outside, matrix[j] & outside
            if not (a or b):
                continue
            # The off-diagonal block starts at zero. Its rank can increase
            # by at most one per gate crossing the cut in this direction.
            crossing = f.new(length)
            for z, u, v in zip(crossing, inside, other):
                f.clauses.extend((
                    [-z, u[i], u[j]], [-z, -v[i]], [-z, -v[j]],
                    [-u[i], v[i], v[j], z], [-u[j], v[i], v[j], z],
                ))
            if a and b and a != b:
                for t in range(length):
                    f.clauses.append(crossing[:t] + crossing[t + 1:])
            else:
                f.clauses.append(crossing)


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n, budget = instance["n_qubits"], instance["budget"]
    rows = [sum(bit << j for j, bit in enumerate(row)) for row in instance["target"]]
    identity = [1 << i for i in range(n)]
    if budget < 0 or (budget == 0 and rows != identity):
        return 1, [[1], [-1]], {}
    if n == 0 or budget == 0:
        return 0, [], {}

    # Gauss-Jordan uses at most n-1 pivot additions and n(n-1) eliminations.
    length = min(budget, max(1, n * n - 1))
    dual = _inverse_transpose(rows, n)
    f = _CNF()
    active = f.new(length)
    controls = [f.new(n) for _ in active]
    targets = [f.new(n) for _ in active]

    for enabled, ctrl, targ in zip(active, controls, targets):
        for group in (ctrl, targ):
            f.clauses.append([-enabled, *group])
            f.clauses.extend([-lit, enabled] for lit in group)
            f.amo(group)
        f.clauses.extend([-c, -d] for c, d in zip(ctrl, targ))
    f.clauses.extend([a, -b] for a, b in zip(active, active[1:]))

    writes = sum(row != bit for row, bit in zip(rows, identity))
    sends = sum(row != bit for row, bit in zip(dual, identity))
    # Two zero diagonals require both temporal orders of send and write.
    extra = sum(not ((a | b) & bit) for a, b, bit in zip(rows, dual, identity))
    lower = max(writes, sends, (writes + sends + extra + 1) // 2)
    f.clauses.extend([lit] for lit in active[:lower])

    sent = _prefix(f, controls)
    written = _prefix(f, targets)
    control_suffix = _prefix(f, controls[::-1])[::-1]
    target_suffix = _prefix(f, targets[::-1])[::-1]
    _trajectory(f, rows, active, controls, targets, sent, written, target_suffix)
    # Inverse-transpose evolves under the same gates with their directions flipped.
    _trajectory(f, dual, active, targets, controls, written, sent, control_suffix)
    _canonical(f, active, controls, targets)
    _cut_bounds(f, rows, _transpose(rows, n), controls, targets)
    return f.nvars, f.clauses, {"controls": controls, "targets": targets}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positive = {lit for lit in model_lits if lit > 0}
    gates = []
    for ctrl, targ in zip(meta.get("controls", []), meta.get("targets", [])):
        c = next((i for i, lit in enumerate(ctrl) if lit in positive), None)
        if c is None:
            break
        d = next(i for i, lit in enumerate(targ) if lit in positive)
        gates.append([c, d])
    return {"gates": gates}
