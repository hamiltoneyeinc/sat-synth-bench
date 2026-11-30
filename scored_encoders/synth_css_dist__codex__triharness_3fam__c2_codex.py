"""SAT encoding of bounded-weight nontrivial logical operators for CSS codes."""

from itertools import combinations, product
from math import comb


_weight = getattr(int, "bit_count", lambda row: bin(row).count("1"))


def _bits(row):
    while row:
        bit = row & -row
        yield bit
        row ^= bit


def _order(row):
    return _weight(row), row


def _insert(basis, row):
    while row:
        pivot = row & -row
        if pivot not in basis:
            basis[pivot] = row
            return True
        row ^= basis[pivot]
    return False


def _rref(rows):
    echelon = {}
    for row in sorted(rows, key=_order):
        _insert(echelon, row)
    reduced = {}
    for pivot in sorted(echelon, reverse=True):
        row = echelon[pivot]
        for other, check in reduced.items():
            if row & other:
                row ^= check
        reduced[pivot] = row
    return reduced


def _pool(rows, basis, width):
    seeds = sorted(rows | set(basis.values()), key=_order)
    extra = set()
    for a, b in combinations(seeds[:96], 2):
        row = a ^ b
        size = _weight(row)
        if 0 < size <= width and size <= _weight(b) - (_weight(b) > 6):
            extra.add(row)
    extra.difference_update(seeds)
    return sorted(set(seeds) | set(sorted(extra, key=_order)[:len(seeds)]), key=_order)


class _CNF:
    def __init__(self, nvars):
        self.nvars = nvars
        self.clauses = []
        self.xors = {}

    def var(self):
        self.nvars += 1
        return self.nvars

    def add(self, clause):
        if clause:
            self.clauses.append(clause)
        else:
            self.clauses.extend(([1], [-1]))

    def xor(self, a, b):
        key = (min(a, b), max(a, b))
        out = self.xors.get(key)
        if out is None:
            out = self.var()
            self.xors[key] = out
            self.clauses.extend((
                [-a, -b, -out], [a, b, -out],
                [a, -b, out], [-a, b, out],
            ))
        return out

    def fold(self, row, limit):
        terms = [bit.bit_length() for bit in _bits(row)]
        while len(terms) > limit:
            pairs = min(len(terms) // 2, len(terms) - limit)
            terms = [
                self.xor(terms[i], terms[i + 1]) for i in range(0, 2 * pairs, 2)
            ] + terms[2 * pairs:]
        return terms

    def parity(self, row, target, guard):
        terms = self.fold(row, 3)
        for values in product((0, 1), repeat=len(terms)):
            if sum(values) % 2 != target:
                self.add(guard + [-x if value else x for x, value in zip(terms, values)])

    def thresholds(self, lits, cap, lower):
        if len(lits) <= 1:
            return lits
        mid = len(lits) // 2
        left = self.thresholds(lits[:mid], cap, lower)
        right = self.thresholds(lits[mid:], cap, lower)
        cap = min(cap, len(lits))
        out = [self.var() for _ in range(cap)]
        if lower:
            # An output threshold requires enough true inputs in its two children.
            for i in range(min(len(left), cap - 1) + 1):
                for j in range(min(len(right), cap - 1 - i) + 1):
                    self.add([-out[i + j]] + left[i:i + 1] + right[j:j + 1])
        else:
            # True inputs force every threshold they reach.
            for i in range(len(left) + 1):
                for j in range(max(0, 1 - i), min(len(right), cap - i) + 1):
                    clause = [-left[i - 1]] if i else []
                    if j:
                        clause.append(-right[j - 1])
                    self.add(clause + [out[i + j - 1]])
        self.clauses.extend([-b, a] for a, b in zip(out, out[1:]))
        return out

    def bound(self, lits, maximum, guard):
        size = len(lits)
        if maximum >= size:
            return
        if maximum < 0:
            self.add(guard)
            return
        if maximum == 0:
            self.clauses.extend(guard + [-x] for x in lits)
            return
        if maximum == size - 1:
            self.add(guard + [-x for x in lits])
            return
        if size <= 10 and comb(size, maximum + 1) <= 24:
            for group in combinations(lits, maximum + 1):
                self.add(guard + [-x for x in group])
            return

        lower = size - maximum < maximum + 1
        target = size - maximum if lower else maximum + 1
        if lower:
            lits = [-x for x in lits]
        mid = size // 2
        left = self.thresholds(lits[:mid], target, lower)
        right = self.thresholds(lits[mid:], target, lower)

        # Encode only the required threshold at the root of the totalizer.
        split = target - 1 if lower else target
        for i in range(max(0, split - len(right)), min(len(left), split) + 1):
            j = split - i
            if lower:
                self.add(guard + left[i:i + 1] + right[j:j + 1])
            else:
                a = [-left[i - 1]] if i else []
                b = [-right[j - 1]] if j else []
                self.add(guard + a + b)


def _prepare(own, other, stabilizers, occupied):
    fixed = 0
    seen = {0}
    # Equal remainders identify weight-two stabilizers. Keep the last qubit
    # in each class, as required by the lexicographically smallest minimum.
    for pivot, row in stabilizers.items():
        remainder = row ^ pivot
        if remainder in seen or remainder & (remainder - 1) == 0:
            fixed |= pivot
        seen.add(remainder)

    checks = {row & ~fixed for row in other} - {0}
    reduced = _rref(checks)
    forced = sum(pivot for pivot, row in reduced.items() if pivot == row)
    fixed |= forced
    checks = {row & ~forced for row in checks} - {0}
    reduced = {pivot: row for pivot, row in reduced.items() if pivot != row}

    span = {}
    parity_rows = []
    for row in _pool(checks, reduced, 8):
        if _insert(span, row) or _weight(row) <= 4:
            parity_rows.append(row)

    # These forms span the orthogonal complement of the stabilizers after
    # restriction to the active coordinates. Select a basis modulo the checks.
    forms = {bit: bit & ~fixed for bit in occupied if bit not in stabilizers}
    for pivot, row in stabilizers.items():
        if not pivot & fixed:
            for bit in _bits(row ^ pivot):
                forms[bit] |= pivot

    candidates = set()
    for form in set(forms.values()) - {0}:
        canonical = form
        for pivot, row in reduced.items():
            if canonical & pivot:
                canonical ^= row
        if not canonical:
            continue
        form = min(form, canonical, key=_order)
        size = _weight(form)
        for check in parity_rows[:48]:
            shorter = form ^ check
            new_size = _weight(shorter)
            if new_size < size:
                form, size = shorter, new_size
        candidates.add(form)

    detectors = [row for row in sorted(candidates, key=_order) if _insert(span, row)]
    return fixed, parity_rows, detectors


def _leaders(cnf, rows, stabilizers, fixed, budget, guard):
    width = min(14, 2 * budget)
    for row in _pool(rows, stabilizers, width):
        size = _weight(row)
        if size > width:
            break
        active = [bit.bit_length() for bit in _bits(row & ~fixed)]
        half = size // 2
        # Adding this stabilizer preserves the logical class. A minimum
        # witness cannot improve in weight or, at equal weight, in lex order.
        if budget > half:
            cnf.bound(active, half, guard)
        first = row & -row
        if size % 2 == 0 and not first & fixed:
            cnf.bound(active[1:], half - 2, guard + [-active[0]])


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = instance["n"]
    budget = min(n, instance["max_weight"])
    if n <= 0 or instance["k"] <= 0 or budget < 0:
        return 1, [[1], [-1]], {"selector": 0}

    hx = {sum(1 << i for i in support) for support in instance["HX"]} - {0}
    hz = {sum(1 << i for i in support) for support in instance["HZ"]} - {0}
    bx, bz = _rref(hx), _rref(hz)
    selector = n + 1 if bx != bz else 0
    cnf = _CNF(selector or n)

    used = 0
    for row in hx | hz:
        used |= row
    occupied = list(_bits(used))
    used_ids = {bit.bit_length() for bit in occupied}
    isolated = [v for v in range(1, n + 1) if v not in used_ids]

    sides = [(hx, hz, bx)]
    if selector:
        sides.append((hz, hx, bz))
    plans = [_prepare(own, other, basis, occupied) for own, other, basis in sides]
    common_fixed, common_checks = plans[0][0], set(plans[0][1])
    for fixed, checks, _ in plans[1:]:
        common_fixed &= fixed
        common_checks.intersection_update(checks)

    excluded = {bit.bit_length() for bit in _bits(common_fixed)}
    cnf.clauses.extend([-v] for v in sorted(excluded))
    cnf.bound([v for v in range(1, n + 1) if v not in excluded], budget, [])
    for row in sorted(common_checks, key=_order):
        cnf.parity(row, 0, [])

    for side, ((own, _, basis), (fixed, checks, detectors)) in enumerate(zip(sides, plans)):
        guard = ([selector] if side else [-selector]) if selector else []
        for bit in _bits(fixed & ~common_fixed):
            cnf.add(guard + [-bit.bit_length()])
        for row in checks:
            if row not in common_checks:
                cnf.parity(row, 0, guard)
        if len(detectors) == 1 and not isolated:
            cnf.parity(detectors[0], 1, guard)
        else:
            logical = [cnf.fold(row, 1)[0] for row in detectors]
            cnf.add(guard + isolated + logical)
        _leaders(cnf, own, basis, fixed, budget, guard)

    return cnf.nvars, cnf.clauses, {"selector": selector}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positive = {lit for lit in model_lits if lit > 0}
    selector = meta["selector"]
    return {
        "type": "Z" if selector and selector not in positive else "X",
        "support": [i for i in range(instance["n"]) if i + 1 in positive],
    }
