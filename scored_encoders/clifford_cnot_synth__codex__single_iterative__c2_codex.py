"""Bounded exact synthesis of CNOT circuits over GF(2)."""

from __future__ import annotations

from itertools import combinations


class _CNF:
    def __init__(self):
        self.nvars = 0
        self.clauses = []
        self.zero = self.new(1)[0]
        self.clauses.append([-self.zero])

    def new(self, count):
        first = self.nvars + 1
        self.nvars += count
        return list(range(first, first + count))

    def add(self, *lits):
        if -self.zero not in lits:
            self.clauses.append([lit for lit in lits if lit != self.zero] or [self.zero])

    def amo(self, lits):
        if len(lits) <= 8:
            self.clauses.extend([-a, -b] for a, b in combinations(lits, 2))
            return
        prefix = self.new(len(lits) - 1)
        self.clauses.append([-lits[0], prefix[0]])
        for lit, before, after in zip(lits[1:], prefix, prefix[1:]):
            self.clauses.extend(([-lit, after], [-before, after], [-lit, -before]))
        self.clauses.append([-lits[-1], -prefix[-1]])


def _transpose(rows):
    return [sum(((row >> j) & 1) << i for i, row in enumerate(rows))
            for j in range(len(rows))]

def _dual_and_upper_bound(rows):
    n = len(rows)
    work = [row | (1 << (n + i)) for i, row in enumerate(rows)]
    count = 0
    for j in range(n):
        bit = 1 << j
        if not work[j] & bit:
            pivot = next(i for i in range(j + 1, n) if work[i] & bit)
            work[j] ^= work[pivot]
            count += 1
        for i in range(n):
            if i != j and work[i] & bit:
                work[i] ^= work[j]
                count += 1
    return _transpose([row >> n for row in work]), count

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

def _prefix(f, layers):
    seen = [[f.zero] * len(layers[0]), layers[0]]
    for layer in layers[1:]:
        current = f.new(len(layer))
        for old, event, new in zip(seen[-1], layer, current):
            f.clauses.extend(([-old, new], [-event, new], [-new, old, event]))
        seen.append(current)
    return seen

def _trajectory(f, identity, goal, active, source, dest, sent, written, remaining):
    n, length = len(goal), len(active)
    first, last = (
        [[-f.zero if row & (1 << j) else f.zero for j in range(n)] for row in endpoint]
        for endpoint in (identity, goal)
    )
    state = [first] + [[f.new(n) for _ in goal] for _ in active[1:]] + [last]
    clauses = f.clauses
    for i, row in enumerate(goal):
        changed = row ^ identity[i]
        if changed:
            clauses.append([remaining[0][i]])
            for j in range(n):
                if changed & (1 << j):
                    clauses.extend([sent[t][j], remaining[t][i]] for t in range(1, length))
        else:
            # A single write adds a nonzero row and cannot restore the initial row.
            for t in range(length):
                f.add(-dest[t][i], written[t][i], remaining[t + 1][i])

    for t in range(1, length):
        for i, row in enumerate(state[t]):
            clauses.extend((row, [state[t][j][i] for j in range(n)]))
            for j, bit in enumerate(row):
                initial = bit if i == j else -bit
                final = bit if goal[i] & (1 << j) else -bit
                clauses.extend(([written[t][i], initial], [sent[t][j], initial],
                                [remaining[t][i], final]))

    for t, enabled in enumerate(active):
        # At identity the selected source row equals the source selector vector.
        mask = source[t] if t == 0 else f.new(n)
        if t:
            clauses.append([-enabled, *mask])
            clauses.extend([enabled, -bit] for bit in mask)
        for i, (control, target) in enumerate(zip(source[t], dest[t])):
            for x, y, bit in zip(state[t][i], state[t + 1][i], mask):
                transition = ([target, -x, y], [target, x, -y],
                              [bit, -x, y], [bit, x, -y],
                              [-target, -bit, x, y], [-target, -bit, -x, -y])
                if t:
                    transition += ([-control, -x, bit], [-control, x, -bit],
                                   [-control, -y, bit], [-control, y, -bit])
                if 0 < t < length - 1:
                    clauses.extend(transition)
                else:
                    for clause in transition:
                        f.add(*clause)
    return state

def _sparse_dual_constraints(f, goal, remaining, opposite_state):
    # Each row has dot product delta(i,k) with row k of the inverse transpose.
    for i, row in enumerate(goal):
        low = row & -row
        high = row ^ low
        if high & (high - 1):
            continue
        j = low.bit_length() - 1
        for t, matrix in enumerate(opposite_state[1:-1], 1):
            future = remaining[t][i]
            for k, other in enumerate(matrix):
                signed = other[j] if k == i else -other[j]
                if high:
                    y = other[high.bit_length() - 1]
                    f.clauses.extend(([future, signed, y], [future, -signed, -y]))
                else:
                    f.clauses.append([future, signed])

def _canonical(f, active, controls, targets):
    n, length = len(controls[0]), len(active)
    if n < 2 or length < 2:
        return
    pairs = [(c, d) for d in range(n) for c in range(n) if c != d]
    index = {pair: j for j, pair in enumerate(pairs)}
    width = len(pairs)
    gates = [f.new(width) for _ in active]
    clauses = f.clauses
    for layer, ctrl, targ in zip(gates, controls, targets):
        for g, (c, d) in zip(layer, pairs):
            clauses.extend(([-g, ctrl[c]], [-g, targ[d]], [-ctrl[c], -targ[d], g]))
        for i in range(n):
            clauses.extend((
                [-ctrl[i], *(layer[index[i, j]] for j in range(n) if j != i)],
                [-targ[i], *(layer[index[j, i]] for j in range(n) if j != i)],
            ))

    # A commuting larger predecessor can be passed, and an equal one cancels.
    previous = [f.zero] * width
    for t in range(length - 1):
        current = f.new(width)
        threshold = gates[t][-1]
        for j in range(width - 1, -1, -1):
            if j == 0:
                threshold = active[t]
            elif j < width - 1:
                above, threshold = threshold, f.new(1)[0]
                g = gates[t][j]
                clauses.extend(([-g, threshold], [-above, threshold], [-threshold, g, above]))
            c, d = pairs[j]
            x, y = targets[t][c], controls[t][d]
            old, new = previous[j], current[j]
            clauses.extend(([-threshold, x, y, new], [-old, x, y, new],
                            [-new, -x], [-new, -y], [-new, threshold, old],
                            [-new, -gates[t + 1][j]]))
        previous = current

    triangles = []
    if length >= 3 and n <= 12:
        for c, d in pairs:
            for e in range(n):
                if e == c or e == d:
                    continue
                a, b, z = index[c, d], index[d, e], index[c, e]
                # The commutator gate z commutes with both and can shorten the triple.
                for p, q in ((a, b), (b, a)):
                    triangles.append((z, p, q) if z < p else ((p, z, q) if z < q else (p, q, z)))
    for t, (left, middle, right) in enumerate(zip(gates, gates[1:], gates[2:])):
        for j, (c, d) in enumerate(pairs):
            opposite = index[d, c]
            # A B A shortens unless B is opposite. Opposite gates satisfy the braid.
            clause = [-left[j], -right[j]]
            if j < opposite:
                clause.append(middle[opposite])
            clauses.append(clause)
            for end in range(t + 3, min(t + 5, length)):
                interior = range(t + 1, end)
                # Commute the two copies together around the sole possible blocker.
                for k in interior:
                    clauses.append([-left[j], -gates[end][j], gates[k][opposite],
                                    *(lit for s in interior if s != k
                                      for lit in (targets[s][c], controls[s][d]))])
        clauses.extend([-left[a], -middle[b], -right[z]] for a, b, z in triangles)

def _require_count(f, lits, count):
    if count == 1:
        f.add(*lits)
        return
    if count == 2:
        for i in range(len(lits)):
            f.add(*lits[:i], *lits[i + 1:])
        return
    previous = [f.zero] * count
    for i, lit in enumerate(lits, 1):
        current = f.new(min(i, count))
        for j, result in enumerate(current):
            stay = previous[j]
            take = previous[j - 1] if j else -f.zero
            f.add(-stay, result)
            f.add(-lit, -take, result)
            f.add(-result, stay, lit)
            f.add(-result, stay, take)
        previous = current + [f.zero] * (count - len(current))
    f.add(previous[-1])

def _cut_bounds(f, rows, cols, controls, targets):
    n, length = len(rows), len(controls)
    if not 4 <= n <= 10 or not 2 <= length <= 32:
        return
    full = (1 << n) - 1
    triples_left = 2 * n
    for size in range(2, min(3, n // 2) + 1):
        for subset in combinations(range(n), size):
            if 2 * size == n and subset[0] != 0:
                continue
            outside = full ^ sum(1 << i for i in subset)
            ranks = [_rank(matrix[i] & outside for i in subset) for matrix in (rows, cols)]
            if size == 3:
                if not triples_left:
                    break
                if min(ranks) != 3:
                    continue
                triples_left -= 1
            # Each incoming crossing increases off-diagonal block rank by at most one.
            for rank, inside, other in zip(ranks, (targets, controls), (controls, targets)):
                if rank == 0:
                    continue
                crossing = f.new(length)
                for z, u, v in zip(crossing, inside, other):
                    f.clauses.append([-z, *(u[i] for i in subset)])
                    f.clauses.extend([-z, -v[i]] for i in subset)
                    f.clauses.extend([-u[i], z, *(v[j] for j in subset)] for i in subset)
                _require_count(f, crossing, rank)

def _relabeling(f, rows, controls, targets, sent, written):
    n = len(rows)
    for a, b in combinations(range(n), 2):
        mask = (1 << a) | (1 << b)
        perm = list(range(n))
        perm[a], perm[b] = b, a
        if any((row ^ (mask if (row & mask) not in (0, mask) else 0)) != rows[j]
               for row, j in zip(rows, perm)):
            continue
        for t, (ctrl, targ) in enumerate(zip(controls, targets)):
            earlier = (sent[t][a], sent[t][b], written[t][a], written[t][b])
            f.add(-targ[b], *earlier)
            f.add(-ctrl[b], targ[a], *earlier)

def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n, budget = instance["n_qubits"], instance["budget"]
    rows = [sum(bit << j for j, bit in enumerate(row)) for row in instance["target"]]
    identity = [1 << i for i in range(n)]
    if budget < 0 or (budget == 0 and rows != identity):
        return 1, [[1], [-1]], {}
    if n == 0 or budget == 0:
        return 0, [], {}

    dual, upper = _dual_and_upper_bound(rows)
    f = _CNF()
    active = f.new(min(budget, max(1, upper)))
    controls, targets = ([f.new(n) for _ in active] for _ in range(2))
    for enabled, ctrl, targ in zip(active, controls, targets):
        for group in (ctrl, targ):
            f.clauses.append([-enabled, *group])
            f.clauses.extend([-lit, enabled] for lit in group)
            f.amo(group)
        f.clauses.extend([-c, -d] for c, d in zip(ctrl, targ))
    f.clauses.extend([a, -b] for a, b in zip(active, active[1:]))

    writes = sum(a != bit for a, bit in zip(rows, identity))
    sends = sum(b != bit for b, bit in zip(dual, identity))
    # Two zero diagonals require both temporal orders of control and target.
    extra = sum(not ((a | b) & bit) for a, b, bit in zip(rows, dual, identity))
    lower = max(writes, sends, (writes + sends + extra + 1) // 2)
    f.add(active[lower - 1] if lower <= len(active) else f.zero) if lower else None

    sent, written = (_prefix(f, layers) for layers in (controls, targets))
    control_suffix, target_suffix = (_prefix(f, layers[::-1])[::-1] for layers in (controls, targets))
    primal = _trajectory(f, identity, rows, active, controls, targets, sent, written, target_suffix)
    inverse_t = _trajectory(f, identity, dual, active, targets, controls, written, sent, control_suffix)
    _sparse_dual_constraints(f, rows, target_suffix, inverse_t)
    _sparse_dual_constraints(f, dual, control_suffix, primal)
    _canonical(f, active, controls, targets)
    _relabeling(f, rows, controls, targets, sent, written)
    if rows == dual:
        f.clauses.extend([-controls[0][c], -targets[0][d]] for c, d in combinations(range(n), 2))
    _cut_bounds(f, rows, _transpose(rows), controls, targets)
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
