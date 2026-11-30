from itertools import combinations, product


def _bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def _row_key(row):
    return row.bit_count(), row


def _insert(basis, row):
    while row:
        pivot = row.bit_length() - 1
        previous = basis.get(pivot)
        if previous is None:
            basis[pivot] = row
            return True
        row ^= previous
    return False


def _prepare(supports):
    rows = {sum(1 << q for q in support) for support in supports}
    rows.discard(0)
    rows = sorted(rows, key=_row_key)
    echelon = {}
    checks = {row for row in rows if _insert(echelon, row)}
    short = {row for row in rows if row.bit_count() <= 6}

    basis = {}
    pivots = 0
    for pivot, row in sorted(echelon.items()):
        for q in _bits(row & pivots):
            row ^= basis[q]
        basis[pivot] = row
        pivots |= 1 << pivot
        if row.bit_count() <= 6:
            short.add(row)

    seeds = rows[:96]
    derived = {
        left ^ right
        for left, right in combinations(seeds, 2)
        if left & right and (left ^ right).bit_count() <= 4
    }
    short.update(sorted(derived - short, key=_row_key)[:2 * len(seeds)])
    checks.update(row for row in short if row.bit_count() <= 4)
    return basis, pivots, checks, sorted(short, key=_row_key)


class _CNF:
    def __init__(self):
        self.nvars = 0
        self.clauses = []
        self.pairs = {}

    def var(self):
        self.nvars += 1
        return self.nvars

    def _xor_relation(self, a, b, c):
        self.clauses.extend((
            [a, b, -c], [-a, -b, -c], [a, -b, c], [-a, b, c],
        ))

    def _xor_pair(self, a, b):
        key = (min(a, b), max(a, b))
        result = self.pairs.get(key)
        if result is None:
            result = -self.var()
            self.pairs[key] = result
            self._xor_relation(a, b, result)
        return result

    def parity(self, lits, output=False):
        limit = 1 if output else 4
        while len(lits) > limit:
            end = 2 * min(len(lits) // 2, len(lits) - limit)
            lits = [
                self._xor_pair(lits[i], lits[i + 1])
                for i in range(0, end, 2)
            ] + lits[end:]
        if output:
            return lits[0]
        if len(lits) == 4:
            self.clauses.extend(
                [lit if not bit else -lit for lit, bit in zip(lits, values)]
                for values in product((0, 1), repeat=4)
                if sum(values) & 1
            )
        elif len(lits) == 3:
            self._xor_relation(*lits)
        elif len(lits) == 2:
            a, b = lits
            self.clauses.extend(([a, -b], [-a, b]))
        elif lits:
            self.clauses.append([-lits[0]])
        return None


def _at_most(cnf, lits, budget):
    n = len(lits)
    if budget >= n:
        return
    if budget == n - 1:
        cnf.clauses.append([-lit for lit in lits])
        return
    if budget == 1 and n <= 5:
        cnf.clauses.extend([-a, -b] for a, b in combinations(lits, 2))
        return

    slack = n - budget - 1

    def merge(start, end):
        size = end - start
        if size == 1:
            return 1, [lits[start]]

        middle = (start + end) // 2
        left_low, left = merge(start, middle)
        right_low, right = merge(middle, end)
        left_high = min(budget, middle - start)
        right_high = min(budget, end - middle)

        # Counts below low cannot reach overflow even with every outside bit set.
        low = max(1, size - slack)
        high = min(budget, size)
        root = size == n
        outputs = [] if root else [-cnf.var() for _ in range(low, high + 1)]
        first = budget + 1 if root else low
        for total in range(first, min(size, budget + 1) + 1):
            out = outputs[total - low] if total <= budget else 0
            for i in range(max(0, total - right_high), min(total, left_high) + 1):
                j = total - i
                clause = []
                if i:
                    clause.append(-left[i - left_low])
                if j:
                    clause.append(-right[j - right_low])
                if out:
                    clause.append(out)
                cnf.clauses.append(clause)
        return low, outputs

    merge(0, n)


def _logical_probes(own_basis, own_pivots, opposite_basis, universe):
    free = universe ^ own_pivots
    projected = {}
    for row in opposite_basis.values():
        _insert(projected, row & free)

    # Projection onto the free columns identifies the kernel of the own checks.
    # Free unit vectors outside the projected pivots complement the opposite space.
    quotient = free
    for pivot in projected:
        quotient ^= 1 << pivot
    probes = {q: 1 << q for q in _bits(quotient)}
    for pivot, row in own_basis.items():
        for q in _bits(row & quotient):
            probes[q] |= 1 << pivot
    return probes.values()


def _stabilizer_clauses(cnf, rows, live, qubits, budget):
    # A minimum-weight coset representative with minimum integer mask
    # cannot improve its weight or its tie-break by adding any stabilizer.
    for row in rows:
        size = row.bit_count()
        if size <= 2:
            continue
        half = size // 2
        pivot = 0
        if size % 2 == 0:
            q = row.bit_length() - 1
            pivot = qubits[q]
            row ^= 1 << q
        rest = [qubits[q] for q in _bits(row & live)]
        if pivot and half <= budget:
            cnf.clauses.extend(
                [-pivot] + [-lit for lit in group]
                for group in combinations(rest, half - 1)
            )
        if half + 1 <= budget:
            cnf.clauses.extend(
                [-lit for lit in group]
                for group in combinations(rest, half + 1)
            )


def _encode_side(cnf, n, budget, gate, own, opposite):
    own_basis, own_pivots, _, own_short = own
    opposite_basis, _, opposite_checks, _ = opposite
    universe = (1 << n) - 1

    fixed = 0
    for row in own_short:
        if row.bit_count() <= 2:
            fixed |= 1 << (row.bit_length() - 1)
    for row in opposite_checks:
        if row.bit_count() == 1:
            fixed |= row
    live = universe ^ fixed

    qubits = [0] * n
    support_lits = []
    for q in _bits(live):
        lit = -cnf.var()
        qubits[q] = lit
        support_lits.append(lit)
        cnf.clauses.append([-lit, gate])

    checks = {row & live for row in opposite_checks}
    checks.discard(0)
    checks = sorted(checks, key=_row_key)
    weighted_checks = [(row, row.bit_count()) for row in checks]
    for row in checks:
        cnf.parity([qubits[q] for q in _bits(row)])

    distinct = set()
    nontrivial = [-gate]
    for probe in _logical_probes(own_basis, own_pivots, opposite_basis, universe):
        probe &= live
        size = probe.bit_count()
        for row, weight in weighted_checks:
            if weight >= 2 * size:
                break
            reduced = probe ^ row
            new_size = reduced.bit_count()
            if new_size < size:
                probe, size = reduced, new_size
        if probe and probe not in distinct:
            distinct.add(probe)
            nontrivial.append(cnf.parity([qubits[q] for q in _bits(probe)], output=True))
    cnf.clauses.append(nontrivial)

    _stabilizer_clauses(cnf, own_short, live, qubits, budget)
    _at_most(cnf, support_lits, budget)
    return qubits


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = instance["n"]
    budget = instance["max_weight"]
    if n <= 0 or instance["k"] <= 0 or budget < 1:
        return 1, [[1], [-1]], {"sides": []}

    x = _prepare(instance["HX"])
    z = _prepare(instance["HZ"])
    cnf = _CNF()
    gate = cnf.var()
    sides = [["X", gate, _encode_side(cnf, n, budget, gate, x, z)]]
    if x[0] == z[0]:
        cnf.clauses.append([gate])
    else:
        sides.append(["Z", -gate, _encode_side(cnf, n, budget, -gate, z, x)])
    return cnf.nvars, cnf.clauses, {"sides": sides}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    model = set(model_lits)
    for kind, gate, qubits in meta["sides"]:
        if gate in model:
            return {
                "type": kind,
                "support": [q for q, lit in enumerate(qubits) if lit and lit in model],
            }
    raise ValueError("The assignment does not select a logical operator type.")
