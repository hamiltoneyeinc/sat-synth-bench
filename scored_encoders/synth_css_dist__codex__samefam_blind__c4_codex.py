from __future__ import annotations

from itertools import combinations

_weight = getattr(int, "bit_count", lambda value: bin(value).count("1"))


def _bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def _key(row):
    return _weight(row), row


def _echelon(rows, high=False):
    pivots, chosen = {}, []
    for original in rows:
        row = original
        while row:
            pivot = 1 << (row.bit_length() - 1) if high else row & -row
            if pivot not in pivots:
                pivots[pivot] = row
                chosen.append(original)
                break
            row ^= pivots[pivot]
    return pivots, chosen


def _clear(row, basis, pivots):
    for bit in _bits(row & pivots):
        row ^= basis[bit]
    return row


def _rref(rows):
    basis, _ = _echelon(rows)
    done = 0
    for pivot in sorted(basis, reverse=True):
        basis[pivot] = _clear(basis[pivot], basis, done)
        done |= pivot
    return basis


def _split(mask):
    lo = (mask & -mask).bit_length() - 1
    hi = mask.bit_length() - 1
    shift = (lo ^ hi).bit_length() - 1
    boundary = (hi >> shift) << shift
    left = mask & ((1 << boundary) - 1)
    return left, mask ^ left


class _CNF:
    def __init__(self, nvars):
        self.nvars = nvars
        self.clauses = []
        self.parities = {}

    def new(self):
        self.nvars += 1
        return self.nvars

    def parity(self, mask):
        if mask & (mask - 1) == 0:
            return mask.bit_length()
        out = self.parities.get(mask)
        if out is None:
            left, right = _split(mask)
            a, b = self.parity(left), self.parity(right)
            out = self.new()
            self.parities[mask] = out
            self.clauses.extend((
                [a, b, -out], [-a, -b, -out], [a, -b, out], [-a, b, out],
            ))
        return out

    def require(self, mask, guard, odd=False):
        parts = [mask]
        while len(parts) < 3:
            index = max(range(len(parts)), key=lambda i: _weight(parts[i]))
            part = parts[index]
            if part & (part - 1) == 0:
                break
            parts[index:index + 1] = _split(part)
        terms = [self.parity(part) for part in parts]
        for pattern in range(1 << len(terms)):
            if _weight(pattern) % 2 != odd:
                self.clauses.append(guard + [
                    -lit if pattern & (1 << i) else lit
                    for i, lit in enumerate(terms)
                ])

    def cap(self, lits, bound):
        size = len(lits)
        if bound >= size:
            return
        if bound == 0 or bound == size - 1 or size <= 5 or (bound == 1 and size <= 8):
            self.clauses.extend(
                [-lit for lit in group] for group in combinations(lits, bound + 1)
            )
            return

        # Use forward implications for an upper bound, or backward
        # implications for a lower bound on the number of false leaves.
        lower = size - bound < bound + 1
        cap = size - bound if lower else bound + 1

        def merge(start, stop):
            length = stop - start
            if length == 1:
                return [-lits[start] if lower else lits[start]]
            mid = (start + stop) // 2
            left, right = merge(start, mid), merge(mid, stop)
            root = length == size
            limit = 0 if root else min(length, cap if lower else cap - 1)
            outputs = [self.new() for _ in range(limit)]
            self.clauses.extend([-hi, lo] for lo, hi in zip(outputs, outputs[1:]))
            thresholds = (cap,) if root else range(1, min(length, cap) + 1)
            for threshold in thresholds:
                head = []
                if threshold <= limit:
                    out = outputs[threshold - 1]
                    head = [-out if lower else out]
                total = threshold - int(lower)
                for i in range(max(0, total - len(right)), min(total, len(left)) + 1):
                    j = total - i
                    clause = head.copy()
                    if lower:
                        if i < len(left):
                            clause.append(left[i])
                        if j < len(right):
                            clause.append(right[j])
                    else:
                        if i:
                            clause.append(-left[i - 1])
                        if j:
                            clause.append(-right[j - 1])
                    self.clauses.append(clause)
            return outputs

        merge(0, size)


def _checks(rows, active, bound):
    rows = sorted({row & active for row in rows} - {0}, key=_key)
    if bound <= 2:
        if bound == 0:
            return []
        syndromes = {}
        for i, row in enumerate(rows):
            for bit in _bits(row):
                syndromes[bit] = syndromes.get(bit, 0) | (1 << i)
        if bound == 1:
            return list(syndromes)
        # Two selected qubits cancel exactly when their syndromes agree.
        groups = {}
        for bit, syndrome in syndromes.items():
            groups[syndrome] = groups.get(syndrome, 0) | bit
        return list(groups.values())

    pool = set(rows)
    for high in (False, True):
        pivots, _ = _echelon(rows, high)
        pool.update(pivots.values())
    for a, b in combinations(rows[:48], 2):
        row = a ^ b
        size = _weight(row)
        if size <= 4 or (size <= 8 and size < min(_weight(a), _weight(b))):
            pool.add(row)
    _, chosen = _echelon(sorted(pool, key=_key))
    extra = sorted((row for row in pool.difference(chosen) if _weight(row) <= 6), key=_key)
    return chosen + extra[:len(chosen)]


def _logical_tests(own, active, checks):
    # Coordinates after clearing the own pivots test the stabilizer quotient.
    tests = {bit: bit for bit in _bits(active & ~sum(own))}
    for pivot, row in own.items():
        if pivot & active:
            for bit in _bits(row ^ pivot):
                tests[bit] = tests.get(bit, bit & active) | pivot

    # Opposite checks vanish on commuting supports. Retain a sparse
    # independent set of tests modulo the span of those checks.
    basis = _rref(checks)
    pivots = sum(basis)
    best = {}
    for row in tests.values():
        reduced = _clear(row, basis, pivots)
        if reduced:
            shortest = min((row, reduced), key=_key)
            for check in checks:
                trial = shortest ^ check
                if _weight(trial) < _weight(shortest):
                    shortest = trial
            if reduced not in best or _key(shortest) < _key(best[reduced]):
                best[reduced] = shortest
    _, chosen = _echelon(sorted(best, key=lambda row: (_key(best[row]), row)))
    return [best[row] for row in chosen]


def _pairs(cnf, reps, guard, bound):
    labels = {bit.bit_length(): label for label, bit in reps.items()}
    variables = sorted(labels)
    best, twins = {}, []
    # Equal-label pairs are disjoint. Descending first index picks the
    # lexicographically least binary vector with that pair label.
    for i in range(len(variables) - 2, -1, -1):
        a = variables[i]
        for b in variables[i + 1:]:
            label = labels[a] ^ labels[b]
            if label in reps:
                cnf.clauses.append(guard + [-a, -b])
                continue
            c, d = best.setdefault(label, (a, b))
            if a != c:
                cnf.clauses.append(guard + [-a, -b])
                if bound >= 3:
                    twins.append((a, b, c, d))
    for a, b, c, d in twins:
        for q in (a, b):
            if all(best.get(labels[q] ^ labels[r]) == (min(q, r), max(q, r))
                   for r in (c, d)):
                cnf.clauses.append(guard + [-c, -d, -q])


def _cosets(cnf, rows, labels, reps, guard, bound, paired):
    low, high = (5 if paired else 3), min(8, 2 * bound)
    if high < low:
        return
    projection = [reps.get(label, 0) for label in labels]
    projected = set()
    for row in rows:
        image = 0
        for bit in _bits(row):
            image ^= projection[bit.bit_length() - 1]
        if image:
            projected.add(image)

    seeds = sorted(projected, key=_key)[:48]
    extra = {a ^ b for a, b in combinations(seeds, 2)
             if low <= _weight(a ^ b) <= high and _weight(a ^ b) < max(_weight(a), _weight(b))}
    projected.update(sorted(extra, key=_key)[:2 * len(reps)])
    for row in sorted(projected, key=_key):
        size = _weight(row)
        if low <= size <= high:
            lits = [bit.bit_length() for bit in _bits(row)]
            half = size // 2
            # A minimum-weight witness prefers zero at the first tie position.
            if size % 2 == 0:
                first, *lits = lits
                cnf.clauses.extend(guard + [-first] + [-v for v in group]
                                   for group in combinations(lits, half - 1))
            if half < bound:
                cnf.clauses.extend(guard + [-v for v in group]
                                   for group in combinations(lits, half + 1))


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n, bound = instance["n"], instance["max_weight"]
    if n <= 0 or instance["k"] <= 0 or bound < 0:
        return 1, [[1], [-1]], {"selector": 0}

    hx, hz = (sorted({sum(1 << q for q in row) for row in instance[name]} - {0}, key=_key)
              for name in ("HX", "HZ"))
    bx, bz = _rref(hx), _rref(hz)
    cnf = _CNF(n)
    selector = cnf.new() if bx != bz else 0
    if selector:
        branches = [(hx, hz, bx, [-selector]), (hz, hx, bz, [selector])]
    else:
        rows = sorted(set(hx) | set(hz), key=_key)
        branches = [(rows, rows, bx, [])]

    universe = (1 << n) - 1
    usable, equations = 0, {}
    for own, opposite, basis, guard in branches:
        # Removing zero labels and keeping the last qubit per label
        # preserves every coset and its least minimum-weight representative.
        labels = [basis.get(bit, 0) ^ bit for bit in _bits(universe)]
        reps = {label: 1 << q for q, label in enumerate(labels) if label}
        active = sum(reps.values())
        usable |= active
        limit = min(bound, len(reps))
        cnf.clauses.extend(guard + [-bit.bit_length()] for bit in _bits(universe ^ active))
        checks = _checks(opposite, active, limit)
        for row in set(checks):
            equations[row] = [] if row in equations else guard
        paired = 2 <= limit and len(reps) <= 512
        if paired:
            _pairs(cnf, reps, guard, limit)
        _cosets(cnf, own + list(basis.values()), labels, reps, guard, limit, paired)

        # A zero-label triple contains a pair equal to a singleton.
        # A zero-label quadruple contains two equal-label pairs.
        if limit > 2 and (not paired or limit > 4):
            tests = _logical_tests(basis, active, checks)
            if len(tests) == 1:
                cnf.require(tests[0], guard, odd=True)
            else:
                cnf.clauses.append(guard + [cnf.parity(row) for row in tests])

    for row in sorted(equations, key=_key):
        cnf.require(row, equations[row])
    support = [bit.bit_length() for bit in _bits(usable)]
    cnf.clauses.append(support)
    cnf.cap(support, bound)
    return cnf.nvars, cnf.clauses, {"selector": selector}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positive = {lit for lit in model_lits if lit > 0}
    return {
        "type": "Z" if meta["selector"] and meta["selector"] not in positive else "X",
        "support": [q for q in range(instance["n"]) if q + 1 in positive],
    }
