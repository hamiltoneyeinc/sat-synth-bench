"""Bounded exact synthesis of CNOT circuits over GF(2)."""

from itertools import combinations, product


class _CNF:
    def __init__(self):
        self.nvars = 1
        self.zero = 1
        self.clauses = [[-self.zero]]

    def new(self, count):
        start = self.nvars + 1
        self.nvars += count
        return list(range(start, start + count))

    def add(self, *lits):
        if -self.zero not in lits:
            self.clauses.append([x for x in lits if x != self.zero] or [self.zero])

    def disjunction(self, lits):
        if len(lits) == 1:
            return lits[0]
        result = self.new(1)[0]
        self.clauses.extend([-x, result] for x in lits)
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
            for t in range(1, length):
                f.clauses.extend([sent[t][j], remaining[t][i]]
                                 for j in range(n) if changed & (1 << j))
        elif slack <= 1:
            f.add(-remaining[0][i])
        else:
            # Writes to a restored row are dispensable unless a gate reads it while changed.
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
            # The gate leaves its control row unchanged, so read it from the endpoint.
            mask = []
            for j in range(n):
                ones, zeros = [], []
                for i, lit in enumerate(source[t]):
                    (ones if goal[i] & (1 << j) else zeros).append(lit)
                if len(ones) <= len(zeros) + 1:
                    mask.append(f.disjunction(ones))
                else:
                    mask.append(-f.disjunction([-enabled, *zeros]))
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
                if t == 1 or t == length - 1:
                    for clause in clauses:
                        f.add(*clause)
                else:
                    f.clauses.extend(clauses)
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

def _three_wire_rules():
    # Fixed identities in GL(3, 2), ordered by length and then by (target, control).
    pairs = [(c, d) for d in range(3) for c in range(3) if c != d]
    seen, forbidden = set(), set()
    for size in range(4):
        for word in product(pairs, repeat=size):
            rows = [1, 2, 4]
            for c, d in word:
                rows[d] ^= rows[c]
            key = tuple(rows)
            if key in seen and word[:-1] not in forbidden and word[1:] not in forbidden:
                forbidden.add(word)
                if size == 3 and word[0] != word[2] and len({q for gate in word for q in gate}) == 3:
                    yield word
            seen.add(key)

def _canonical(f, active, gates, controls, targets):
    pairs, n = list(gates[0]), len(controls[0])
    width = len(pairs)
    order = clean = single = [f.zero] * width
    for t, layer in enumerate(gates[:-1]):
        next_order = f.new(width)
        next_clean = f.new(width) if t else list(layer.values())
        next_single = f.new(width) if t else single
        threshold = f.zero
        for j in reversed(range(width)):
            c, d = pairs[j]
            g, following = layer[c, d], gates[t + 1][c, d]
            if j == 0:
                threshold = active[t]
            elif j == width - 1:
                threshold = g
            else:
                threshold = f.disjunction([g, threshold])
            x, y = targets[t][c], controls[t][d]
            f.add(-threshold, x, y, next_order[j])
            f.add(-order[j], x, y, next_order[j])
            f.add(-next_order[j], -following)
            if t:
                # Repeated gates shorten across one noncommuting, nonreverse gate.
                f.clauses.extend(([-g, next_clean[j]], [-clean[j], x, y, next_clean[j]],
                                  [-single[j], x, y, next_single[j]],
                                  [-clean[j], -x, y, next_single[j]],
                                  [-clean[j], x, -y, next_single[j]],
                                  [-next_single[j], -following]))
        order, clean, single = next_order, next_clean, next_single
    rules = list(_three_wire_rules()) if len(gates) >= 3 and n <= 12 else []
    triples = [tuple((q[c], q[d]) for c, d in word)
               for q in combinations(range(n), 3) for word in rules] if rules else []
    for left, middle, right in zip(gates, gates[1:], gates[2:]):
        f.clauses.extend([-left[c, d], -middle[d, c], -right[c, d]] for c, d in pairs if c < d)
        f.clauses.extend([-left[a], -middle[b], -right[c]] for a, b, c in triples)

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

def _at_least(f, lits, count):
    if count == 1:
        f.add(*lits)
        return
    if count == 2:
        for i in range(len(lits)):
            f.add(*lits[:i], *lits[i + 1:])
        return
    old = [f.zero] * count
    for i, lit in enumerate(lits, 1):
        new = f.new(min(i, count))
        for j, result in enumerate(new):
            stay, take = old[j], old[j - 1] if j else -f.zero
            f.add(-stay, result)
            f.add(-lit, -take, result)
            f.add(-result, stay, lit)
            f.add(-result, stay, take)
        old = new + [f.zero] * (count - len(new))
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
            if size == 3:
                if not triples_left:
                    break
                if min(ranks) != 3:
                    continue
                triples_left -= 1
            for rank, inside, other in zip(ranks, (targets, controls), (controls, targets)):
                crossing = f.new(length)
                for z, u, v in zip(crossing, inside, other):
                    f.clauses.append([-z, *(u[i] for i in subset)])
                    f.clauses.extend([-z, -v[i]] for i in subset)
                    f.clauses.extend([-u[i], z, *(v[j] for j in subset)] for i in subset)
                if rank:
                    _at_least(f, crossing, rank)
                else:
                    # A sole incoming crossing introduces a nonzero off-diagonal block.
                    for i, z in enumerate(crossing):
                        f.add(-z, *crossing[:i], *crossing[i + 1:])

def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n, budget = instance["n_qubits"], instance["budget"]
    rows = [sum(bit << j for j, bit in enumerate(row)) for row in instance["target"]]
    identity = [1 << i for i in range(n)]
    if budget < 0 or (budget == 0 and rows != identity):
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
    writes, sends = (sum(a != b for a, b in zip(goal, identity)) for goal in (rows, dual))
    extra = sum(not ((a | b) & bit) for a, b, bit in zip(rows, dual, identity))
    lower = max(writes, sends, (writes + sends + extra + 1) // 2)
    if lower:
        f.add(active[lower - 1] if lower <= len(active) else f.zero)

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
