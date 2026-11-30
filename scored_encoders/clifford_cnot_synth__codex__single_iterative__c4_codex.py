"""Bounded exact synthesis of CNOT circuits over GF(2)."""

from itertools import combinations, product

class _CNF:
    def __init__(self):
        self.nvars = self.zero = 1
        self.clauses = [[-self.zero]]
    def new(self, count):
        start = self.nvars + 1
        self.nvars += count
        return list(range(start, start + count))
    def add(self, *lits):
        if -self.zero not in lits:
            self.clauses.append([lit for lit in lits if lit != self.zero] or [self.zero])
    def disjunction(self, lits):
        if len(lits) < 2:
            return lits[0] if lits else self.zero
        result, = self.new(1)
        self.clauses.extend([-lit, result] for lit in lits)
        self.clauses.append([-result, *lits])
        return result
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

def _dual_and_upper(rows):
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

def _prefix(f, layers):
    result = [[f.zero] * len(layers[0]), layers[0]]
    for layer in layers[1:]:
        result.append([f.disjunction([a, b]) for a, b in zip(result[-1], layer)])
    return result

def _trajectory(f, goal, first, active, source, dest, sent, written, remaining):
    n, length = len(goal), len(active)
    last = [[-f.zero if row & (1 << j) else f.zero for j in range(n)] for row in goal]
    if length == 1:
        for xrow, yrow in zip(first, last):
            for x, y in zip(xrow, yrow):
                f.add(x if y < 0 else -x)
        return [None, last]
    state = [None, first] + [[f.new(n) for _ in goal] for _ in range(2, length)] + [last]
    slack = length - sum(row != 1 << i for i, row in enumerate(goal))
    for i, row in enumerate(goal):
        changed = row ^ (1 << i)
        if changed:
            f.add(remaining[0][i])
            if slack == 0:
                f.amo([layer[i] for layer in dest])
            if changed & (1 << i):
                # The first send must precede a write that changes the diagonal.
                for before, after in zip(sent, remaining[1:]):
                    f.add(before[i], after[i])
            for t in range(1, length):
                f.clauses.extend([sent[t][j], remaining[t][i]]
                                 for j in range(n) if j != i and changed & (1 << j))
        elif slack <= 1:
            f.add(-remaining[0][i])
        else:
            # A shortest circuit must read a restored row while it is changed.
            witnesses = f.new(length - 2)
            for t, w in enumerate(witnesses, 1):
                f.clauses.extend(([-w, source[t][i]], [-w, written[t][i]],
                                  [-w, remaining[t + 1][i]]))
                f.add(-w, *(-x if i == j else x for j, x in enumerate(state[t][i])))
            f.add(-remaining[0][i], *witnesses)
    for t, matrix in enumerate(state[1:-1], 1):
        if t > 1:
            f.clauses.extend(matrix)
            f.clauses.extend(list(col) for col in zip(*matrix))
        for i, row in enumerate(matrix):
            for j, bit in enumerate(row):
                if t > 1:
                    initial = bit if i == j else -bit
                    f.clauses.extend(([written[t][i], initial], [sent[t][j], initial]))
                f.add(remaining[t][i], bit if goal[i] & (1 << j) else -bit)
    for t in range(1, length):
        enabled = active[t]
        if t == length - 1:
            mask = []
            for j in range(n):
                ones, zeros = [], []
                for i, lit in enumerate(source[t]):
                    (ones if goal[i] & (1 << j) else zeros).append(lit)
                mask.append(f.disjunction(ones) if len(ones) <= len(zeros) + 1
                            else -f.disjunction([-enabled, *zeros]))
        else:
            mask = f.new(n)
            f.clauses.append([-enabled, *mask])
            f.clauses.extend([enabled, -bit] for bit in mask)
        for i, (control, target) in enumerate(zip(source[t], dest[t])):
            for x, y, bit in zip(state[t][i], state[t + 1][i], mask):
                clauses = ([target, -x, y], [target, x, -y], [bit, -x, y], [bit, x, -y],
                           [-target, -bit, x, y], [-target, -bit, -x, -y])
                if t < length - 1:
                    clauses += ([-control, -x, bit], [-control, x, -bit],
                                [-control, -y, bit], [-control, y, -bit])
                for clause in clauses:
                    f.add(*clause)
    return state

def _settled_rows(f, goal, remaining, opposite):
    for i, row in enumerate(goal):
        columns = [j for j in range(len(goal)) if row & (1 << j)]
        if len(columns) > 3:
            continue
        for t, matrix in enumerate(opposite[1:-1], 1):
            for k, other in enumerate(matrix):
                for bits in product((0, 1), repeat=len(columns)):
                    if sum(bits) % 2 != (i == k):
                        f.add(remaining[t][i], *(-other[j] if bit else other[j]
                                                for j, bit in zip(columns, bits)))

def _canonical(f, active, gates, controls, targets):
    pairs = list(gates[0])
    width = len(pairs)
    order = clean = single = [f.zero] * width
    for t, (layer, right) in enumerate(zip(gates, gates[1:])):
        next_order = f.new(width)
        next_clean = f.new(width) if t else list(layer.values())
        next_single = f.new(width) if t else single
        threshold = f.zero
        for j in reversed(range(width)):
            c, d = pairs[j]
            g, following = layer[c, d], right[c, d]
            threshold = (active[t] if j == 0 else g if j == width - 1
                         else f.disjunction([g, threshold]))
            x, y = targets[t][c], controls[t][d]
            f.add(-threshold, x, y, next_order[j])
            f.add(-order[j], x, y, next_order[j])
            f.add(-next_order[j], -following)
            if t:
                # Move equal gates across commuting gates to shorten their conjugation.
                f.clauses.extend(([-g, next_clean[j]], [-clean[j], x, y, next_clean[j]],
                                  [-single[j], x, y, next_single[j]],
                                  [-clean[j], -x, y, next_single[j]],
                                  [-clean[j], x, -y, next_single[j]],
                                  [-next_single[j], -following]))
        order, clean, single = next_order, next_clean, next_single
    for left, middle, right in zip(gates, gates[1:], gates[2:]):
        f.clauses.extend([-left[c, d], -middle[d, c], -right[c, d]] for c, d in pairs if c < d)

def _relabel(f, rows, controls, targets, sent, written):
    n = len(rows)
    for a, b in combinations(range(n), 2):
        mask = (1 << a) | (1 << b)
        swapped = list(rows)
        swapped[a], swapped[b] = swapped[b], swapped[a]
        if any((row ^ (mask if (row & mask) not in (0, mask) else 0)) != other
               for row, other in zip(rows, swapped)):
            continue
        for t, (ctrl, dest) in enumerate(zip(controls, targets)):
            earlier = (sent[t][a], sent[t][b], written[t][a], written[t][b])
            f.add(-dest[b], *earlier)
            f.add(-ctrl[b], dest[a], *earlier)

def _bound(rows, dual):
    writes = sum(row != 1 << i for i, row in enumerate(rows))
    sends = sum(row != 1 << i for i, row in enumerate(dual))
    # Two zero diagonals on one wire require a repeated send or write.
    extra = sum(not ((a | b) & (1 << i)) for i, (a, b) in enumerate(zip(rows, dual)))
    return max(writes, sends, (writes + sends + extra + 1) // 2)

def _endpoint_bounds(f, rows, dual, active, gates, lower):
    length = len(active)
    for c, d in gates[0]:
        after = _bound([row ^ (((row >> d) & 1) << c) for row in rows],
                       [row ^ (((row >> c) & 1) << d) for row in dual])
        if after >= lower:
            f.add(-gates[0][c, d], active[after] if after < length else f.zero)
        before = _bound(rows[:d] + [rows[d] ^ rows[c]] + rows[d + 1:],
                        dual[:c] + [dual[c] ^ dual[d]] + dual[c + 1:])
        for t in range(max(0, lower - 1), min(before, length)):
            f.add(-gates[t][c, d], active[t + 1] if t + 1 < length else f.zero)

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

def _cut_count(f, lits, rank):
    if rank == 1:
        f.add(*lits)
        return
    if rank < 3:
        for i, lit in enumerate(lits):
            guard = [] if rank else [-lit]
            f.add(*guard, *lits[:i], *lits[i + 1:])
        return
    old = [f.zero] * rank
    for lit in lits:
        new = f.new(rank)
        for result, stay, take in zip(new, old, [-f.zero, *old]):
            f.add(-result, stay, lit)
            f.add(-result, stay, take)
        old = new
    f.add(old[-1])

def _cuts(f, rows, cols, controls, targets):
    n, length = len(rows), len(controls)
    if not 4 <= n <= 10 or not 2 <= length <= 32:
        return
    full, triples_left = (1 << n) - 1, 2 * n
    for size in range(2, min(3, n // 2) + 1):
        for subset in combinations(range(n), size):
            if 2 * size == n and subset[0] != 0:
                continue
            outside = full ^ sum(1 << i for i in subset)
            ranks = [_rank(matrix[i] & outside for i in subset) for matrix in (rows, cols)]
            if size == 3 and (sum(ranks) < 5 or not triples_left):
                continue
            triples_left -= size == 3
            for rank, inside, other in zip(ranks, (targets, controls), (controls, targets)):
                crossing = f.new(length)
                for z, u, v in zip(crossing, inside, other):
                    f.clauses.append([-z, *(u[i] for i in subset)])
                    f.clauses.extend([-z, -v[i]] for i in subset)
                    f.clauses.extend([-u[i], z, *(v[j] for j in subset)] for i in subset)
                _cut_count(f, crossing, rank)

def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n, budget = instance["n_qubits"], instance["budget"]
    rows = [sum(bit << j for j, bit in enumerate(row)) for row in instance["target"]]
    if budget < 0 or (budget == 0 and rows != [1 << i for i in range(n)]):
        return 1, [[1], [-1]], {}
    if n == 0 or budget == 0:
        return 0, [], {}
    dual, upper = _dual_and_upper(rows)
    f = _CNF()
    active = f.new(min(budget, max(1, upper)))
    controls, targets = ([f.new(n) for _ in active] for _ in range(2))
    pairs = [(c, d) for d in range(n) for c in range(n) if c != d]
    gates = [dict(zip(pairs, f.new(len(pairs)))) for _ in active]
    for enabled, ctrl, dest, layer in zip(active, controls, targets, gates):
        for group in (ctrl, dest):
            f.clauses.append([-enabled, *group])
            f.clauses.extend([-x, enabled] for x in group)
            f.amo(group)
        f.clauses.extend([-c, -d] for c, d in zip(ctrl, dest))
        for (c, d), g in layer.items():
            f.clauses.extend(([-g, ctrl[c]], [-g, dest[d]], [-ctrl[c], -dest[d], g]))
        for i in range(n):
            f.clauses.extend(([-ctrl[i], *(layer[i, j] for j in range(n) if j != i)],
                              [-dest[i], *(layer[j, i] for j in range(n) if j != i)]))
    f.clauses.extend([a, -b] for a, b in zip(active, active[1:]))
    lower = _bound(rows, dual)
    if lower:
        f.add(active[lower - 1] if lower <= len(active) else f.zero)
    if len(active) > 1:
        _endpoint_bounds(f, rows, dual, active, gates, lower)
    sent, written = (_prefix(f, group) for group in (controls, targets))
    future_c, future_d = (_prefix(f, group[::-1])[::-1] for group in (controls, targets))
    first = [[-f.zero if i == j else gates[0][j, i] for j in range(n)] for i in range(n)]
    primal = _trajectory(f, rows, first, active, controls, targets, sent, written, future_d)
    inverse_t = _trajectory(f, dual, list(zip(*first)), active, targets, controls, written, sent, future_c)
    _settled_rows(f, rows, future_d, inverse_t)
    _settled_rows(f, dual, future_c, primal)
    _canonical(f, active, gates, controls, targets)
    _relabel(f, rows, controls, targets, sent, written)
    if rows == dual:
        f.clauses.extend([-gates[0][c, d]] for c, d in pairs if c < d)
    _cuts(f, rows, _transpose(rows), controls, targets)
    return f.nvars, f.clauses, {"controls": controls, "targets": targets}

def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positive = {lit for lit in model_lits if lit > 0}
    gates = []
    for ctrl, dest in zip(meta.get("controls", []), meta.get("targets", [])):
        c = next((i for i, lit in enumerate(ctrl) if lit in positive), None)
        if c is None:
            break
        gates.append([c, next(i for i, lit in enumerate(dest) if lit in positive)])
    return {"gates": gates}
