"""SAT encoding for the minimum-distance decision problem for CSS codes."""

from itertools import combinations


def _bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def _literals(mask):
    return tuple(bit.bit_length() for bit in _bits(mask))


def _row_key(row):
    return row.bit_count(), row


def _insert(basis, row):
    while row:
        pivot = row & -row
        if pivot not in basis:
            basis[pivot] = row
            return True
        row ^= basis[pivot]
    return False


def _row_data(supports):
    original = {sum(1 << qubit for qubit in row) for row in supports} - {0}
    echelon = {}
    for row in sorted(original, key=_row_key):
        _insert(echelon, row)

    reduced = dict(echelon)
    remaining = sum(reduced)
    for pivot in sorted(reduced, reverse=True):
        remaining ^= pivot
        row = reduced[pivot]
        while overlap := row & remaining:
            row ^= reduced[overlap & -overlap]
        reduced[pivot] = row

    pool = original | set(echelon.values()) | set(reduced.values())
    # Short row sums can strengthen propagation without changing the kernel.
    candidates = sorted(pool, key=_row_key)[:96]
    for i, left in enumerate(candidates):
        threshold = max(5, left.bit_count())
        for right in candidates[i + 1:]:
            row = left ^ right
            if row.bit_count() < threshold:
                pool.add(row)

    basis = {}
    checks = set()
    redundant = set()
    for row in sorted(pool, key=_row_key):
        if _insert(basis, row):
            checks.add(row)
        elif row.bit_count() <= 5 and len(redundant) < len(echelon):
            redundant.add(row)

    checks |= redundant
    symmetry = {row for row in original | checks if row.bit_count() <= 8}
    return reduced, basis, checks, symmetry


def _logical_tests(n, stabilizers, check_basis, checks):
    # The free coordinates of the reduced stabilizer matrix give a basis
    # of its orthogonal complement. Retain a basis modulo the check space.
    tails = {}
    for pivot, row in stabilizers.items():
        for bit in _bits(row ^ pivot):
            tails[bit] = tails.get(bit, 0) | pivot

    free = ((1 << n) - 1) ^ sum(stabilizers)
    short_checks = sorted(checks, key=_row_key)[:64]
    candidates = set()
    for bit in _bits(free):
        row = bit | tails.get(bit, 0)
        weight = row.bit_count()
        for check in short_checks:
            if weight <= 1:
                break
            shorter = row ^ check
            if shorter.bit_count() < weight:
                row = shorter
                weight = row.bit_count()
        candidates.add(row)

    span = dict(check_basis)
    return [row for row in sorted(candidates, key=_row_key) if _insert(span, row)]


class _CNF:
    def __init__(self, nvars):
        self.nvars = nvars
        self.clauses = []
        self.xors = {}

    def fresh(self):
        self.nvars += 1
        return self.nvars

    def xor(self, literals):
        if len(literals) == 1:
            return literals[0]
        if literals not in self.xors:
            mid = len(literals) // 2
            a = self.xor(literals[:mid])
            b = self.xor(literals[mid:])
            out = self.fresh()
            self.clauses.extend((
                [a, b, -out], [-a, -b, -out], [a, -b, out], [-a, b, out],
            ))
            self.xors[literals] = out
        return self.xors[literals]

    def parity(self, row, value, guard):
        literals = _literals(row)
        if len(literals) > 4:
            first = len(literals) // 3
            second = 2 * len(literals) // 3
            literals = (
                self.xor(literals[:first]),
                self.xor(literals[first:second]),
                self.xor(literals[second:]),
            )
        for assignment in range(1 << len(literals)):
            if (assignment.bit_count() & 1) != value:
                self.clauses.append(guard + [
                    -lit if assignment & (1 << i) else lit
                    for i, lit in enumerate(literals)
                ])

    def totalize(self, literals, bound, root=False):
        size = len(literals)
        if size == 1:
            return literals
        outputs = [] if root else [self.fresh() for _ in range(min(size, bound))]
        if size <= 3:
            for count, out in enumerate(outputs, 1):
                for group in combinations(literals, count):
                    self.clauses.append([-lit for lit in group] + [out])
            for group in combinations(literals, bound + 1):
                self.clauses.append([-lit for lit in group])
            return outputs

        mid = size // 2
        left = self.totalize(literals[:mid], bound)
        right = self.totalize(literals[mid:], bound)
        for i, a in enumerate(left, 1):
            if not root:
                self.clauses.append([-a, outputs[i - 1]])
                for j, b in enumerate(right[:bound - i], 1):
                    self.clauses.append([-a, -b, outputs[i + j - 1]])
            j = bound + 1 - i
            if j <= len(right):
                self.clauses.append([-a, -right[j - 1]])
        if not root:
            for j, b in enumerate(right):
                self.clauses.append([-b, outputs[j]])
        return outputs

    def sorted_prefix(self, literals, limit, reverse):
        # Emit the implication direction needed by the final threshold unit.
        def compare(a, b, keep_low):
            high = self.fresh()
            if reverse:
                self.clauses.append([a, b, -high])
            else:
                self.clauses.extend(([-a, high], [-b, high]))
            if not keep_low:
                return [high]
            low = self.fresh()
            if reverse:
                self.clauses.extend(([a, -low], [b, -low]))
            else:
                self.clauses.append([-a, -b, low])
            return [high, low]

        def merge(left, right, count):
            if not left or not right:
                return (left or right)[:count]
            if len(left) == len(right) == 1:
                return compare(left[0], right[0], count > 1)

            child_count = count // 2 + 1
            even = merge(left[::2], right[::2], child_count)
            odd = merge(left[1::2], right[1::2], child_count)
            outputs = []
            for i, lit in enumerate(even):
                outputs.append(lit)
                if i < len(odd):
                    outputs.append(odd[i])
            for i in range(1, min(count, len(outputs) - 1), 2):
                outputs[i:i + 2] = compare(outputs[i], outputs[i + 1], i + 1 < count)
            return outputs[:count]

        def sort(items):
            if len(items) == 1:
                return items
            mid = len(items) // 2
            return merge(sort(items[:mid]), sort(items[mid:]), limit)

        return sort(literals)

    def weight_bound(self, literals, bound):
        size = len(literals)
        if bound >= size:
            return
        if bound == 0:
            self.clauses.extend([-lit] for lit in literals)
        elif bound == size - 1:
            self.clauses.append([-lit for lit in literals])
        elif bound <= 16:
            self.totalize(literals, bound, root=True)
        elif size - bound < bound + 1:
            outputs = self.sorted_prefix([-lit for lit in literals], size - bound, True)
            self.clauses.append([outputs[-1]])
        else:
            outputs = self.sorted_prefix(literals, bound + 1, False)
            self.clauses.append([-outputs[-1]])

    def coset_minimum(self, row, bound, guard):
        # A minimum-weight, lexicographically first bit vector in its coset
        # cannot improve by flipping this stabilizer.
        first, *rest = _literals(row)
        size = len(rest) + 1
        half = size // 2
        if size & 1:
            if bound > half:
                for group in combinations([first] + rest, half + 1):
                    self.clauses.append(guard + [-lit for lit in group])
        else:
            if bound >= half:
                for group in combinations(rest, half - 1):
                    self.clauses.append(guard + [-first] + [-lit for lit in group])
            if bound > half:
                for group in combinations(rest, half + 1):
                    self.clauses.append(guard + [-lit for lit in group])


def _guard(row, when_x, when_z, selector):
    if row not in when_x:
        return [selector]
    return [] if row in when_z else [-selector]


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = instance["n"]
    bound = min(n, instance["max_weight"])
    if n <= 0 or instance["k"] <= 0 or bound < 0:
        return 1, [[1], [-1]], {"selector": 1}

    selector = n + 1
    cnf = _CNF(selector)
    physical = list(range(1, n + 1))
    cnf.clauses.append(physical)
    cnf.weight_bound(physical, bound)

    sx, bx, cx, mx = _row_data(instance["HX"])
    sz, bz, cz, mz = _row_data(instance["HZ"])
    for row in sorted(cx | cz, key=_row_key):
        guard = _guard(row, cz, cx, selector)
        if bound == 1:
            cnf.clauses.extend(guard + [-lit] for lit in _literals(row))
        else:
            cnf.parity(row, 0, guard)

    for row in sorted(mx | mz, key=_row_key):
        cnf.coset_minimum(row, bound, _guard(row, mx, mz, selector))

    branches = [([-selector], sx, bz, cz), ([selector], sz, bx, cx)]
    if sx == sz:
        cnf.clauses.append([selector])
        branches.pop()
    for guard, stabilizers, check_basis, checks in branches:
        tests = _logical_tests(n, stabilizers, check_basis, checks)
        if bound == 1:
            union = 0
            for row in tests:
                union |= row
            cnf.clauses.append(guard + list(_literals(union)))
        elif len(tests) == 1:
            cnf.parity(tests[0], 1, guard)
        else:
            cnf.clauses.append(guard + [cnf.xor(_literals(row)) for row in tests])

    return cnf.nvars, cnf.clauses, {"selector": selector}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positive = {lit for lit in model_lits if lit > 0}
    return {
        "type": "X" if meta["selector"] in positive else "Z",
        "support": [i for i in range(instance["n"]) if i + 1 in positive],
    }
