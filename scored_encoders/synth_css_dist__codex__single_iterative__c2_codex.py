"""CNF encoding for bounded minimum distance of a CSS code."""

from itertools import combinations


def _bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def _lits(mask, offset):
    return [offset + bit.bit_length() for bit in _bits(mask)]


def _key(row):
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
    original = {sum(1 << q for q in support) for support in supports} - {0}
    reduced = {}
    for row in sorted(original, key=_key):
        _insert(reduced, row)
    pool = original | set(reduced.values())
    pivots = 0
    for pivot in sorted(reduced, reverse=True):
        row = reduced[pivot]
        while overlap := row & pivots:
            row ^= reduced[overlap & -overlap]
        reduced[pivot] = row
        pivots |= pivot
    pool.update(reduced.values())
    for a, b in combinations(sorted(pool, key=_key)[:96], 2):
        if a & b and (a ^ b).bit_count() < max(7, b.bit_count()):
            pool.add(a ^ b)
    return reduced, pool


def _fixed_zero(full, stabilizers, checks, bound):
    # Equal residues give a two-qubit stabilizer. The first bit must be zero
    # in a lexicographically first minimum, with zero ordered before one.
    last = {0: 0}
    dead = 0
    for bit in _bits(full):
        residue = bit ^ stabilizers.get(bit, 0)
        dead |= last.get(residue, 0)
        last[residue] = bit
    dead |= last[0]
    if bound <= 1:
        for row in checks.values():
            dead |= row
        return dead

    groups = {}
    for bit in _bits(full):
        residue = bit ^ checks.get(bit, 0)
        groups[residue] = groups.get(residue, 0) | bit
    for residue, group in groups.items():
        if not residue or group & dead or group.bit_count() > bound:
            dead |= group
    return dead


def _logical_tests(full, live, stabilizers, basis, checks):
    # Project a basis of the stabilizer nullspace onto the live coordinates.
    tails = {}
    for pivot, row in stabilizers.items():
        if pivot & live:
            for bit in _bits(row ^ pivot):
                tails[bit] = tails.get(bit, 0) | pivot
    short = sorted(checks, key=_key)[:64]
    candidates = set()
    for bit in _bits(full ^ sum(stabilizers)):
        row = (bit & live) | tails.get(bit, 0)
        weight = row.bit_count()
        for check in short:
            if weight <= 1:
                break
            shorter = row ^ check
            if shorter.bit_count() < weight:
                row, weight = shorter, shorter.bit_count()
        if row:
            candidates.add(row)
    span = dict(basis)
    return [row for row in sorted(candidates, key=_key) if _insert(span, row)]


def _components(live, checks):
    blocks = []
    for row in checks:
        separate = []
        for block in blocks:
            if row & block:
                row |= block
            else:
                separate.append(block)
        blocks = separate + [row]
    return blocks + list(_bits(live ^ sum(blocks)))


class _CNF:
    def __init__(self, nvars):
        self.nvars = nvars
        self.clauses = []
        self.xors = {}

    def fresh(self):
        self.nvars += 1
        return self.nvars

    def xor(self, lits):
        if len(lits) == 1:
            return lits[0]
        key = tuple(lits)
        if key not in self.xors:
            mid = len(lits) // 2
            a, b = self.xor(lits[:mid]), self.xor(lits[mid:])
            out = self.fresh()
            self.clauses.extend(([a, b, -out], [-a, -b, -out],
                                 [a, -b, out], [-a, b, out]))
            self.xors[key] = out
        return self.xors[key]

    def parity(self, lits, value, guard=0):
        if len(lits) > 4:
            a, b = len(lits) // 3, 2 * len(lits) // 3
            lits = [self.xor(lits[:a]), self.xor(lits[a:b]), self.xor(lits[b:])]
        prefix = [guard] if guard else []
        for assignment in range(1 << len(lits)):
            if assignment.bit_count() % 2 != value:
                self.clauses.append(prefix + [
                    -lit if assignment & (1 << i) else lit
                    for i, lit in enumerate(lits)
                ])

    def upper(self, lits, bound, root=True):
        size = len(lits)
        if size == 1:
            return lits
        out = [] if root else [self.fresh() for _ in range(min(size, bound))]
        if size <= 4:
            for count, signal in enumerate(out, 1):
                for group in combinations(lits, count):
                    self.clauses.append([-lit for lit in group] + [signal])
            self.clauses.extend([-lit for lit in group]
                                for group in combinations(lits, bound + 1))
            return out
        mid = size // 2
        left = self.upper(lits[:mid], bound, False)
        right = self.upper(lits[mid:], bound, False)
        if out:
            for child in (left, right):
                self.clauses.extend([-lit, out[i]] for i, lit in enumerate(child))
        for i, a in enumerate(left, 1):
            if out:
                for j, b in enumerate(right[:bound - i], 1):
                    self.clauses.append([-a, -b, out[i + j - 1]])
            if bound - i < len(right):
                self.clauses.append([-a, -right[bound - i]])
        return out

    def lower(self, lits, need, root=True):
        if len(lits) == 1:
            return lits
        mid = len(lits) // 2
        left = self.lower(lits[:mid], need, False)
        right = self.lower(lits[mid:], need, False)
        size = min(need, len(lits))
        out = [] if root else [self.fresh() for _ in range(size)]
        for i in range(len(left) + 1):
            start = max(0, size - 1 - i) if root else 0
            for j in range(start, min(len(right) + 1, size - i)):
                clause = left[i:i + 1] + right[j:j + 1]
                self.clauses.append(clause if root else clause + [-out[i + j]])
        return out

    def weight_bound(self, lits, bound):
        size = len(lits)
        if bound >= size:
            return
        if bound == 0:
            self.clauses.extend([-lit] for lit in lits)
        elif bound == size - 1:
            self.clauses.append([-lit for lit in lits])
        elif size - bound < bound:
            self.lower([-lit for lit in lits], size - bound)
        else:
            self.upper(lits, bound)

    def coset_cut(self, row, live, offset, bound):
        size = row.bit_count()
        half = size // 2
        lits = _lits(row & live, offset)
        if size % 2 == 0 and (row & -row) & live:
            if bound >= half:
                for group in combinations(lits[1:], half - 1):
                    self.clauses.append([-lits[0]] + [-lit for lit in group])
            lits = lits[1:]
        if bound > half:
            self.clauses.extend([-lit for lit in group]
                                for group in combinations(lits, half + 1))


def _branch(cnf, full, bound, own, opposite, offset, active):
    stabilizers, stabilizer_pool = own
    checking, check_pool = opposite
    live = full ^ _fixed_zero(full, stabilizers, checking, bound)
    basis, checks, extra = {}, [], []
    for row in sorted({row & live for row in check_pool} - {0}, key=_key):
        if _insert(basis, row):
            checks.append(row)
        elif row.bit_count() <= 6 and len(extra) < len(checking):
            extra.append(row)
    checks += extra
    tests = _logical_tests(full, live, stabilizers, basis, checks)
    cover = 0
    for row in tests:
        cover |= row

    # Each component of a commuting support commutes on its own. At least
    # one component of a logical support is logical, so a minimum uses one.
    blocks = [block for block in _components(live, checks) if block & cover]
    live = sum(blocks)
    cnf.clauses.extend([-lit] for lit in _lits(full ^ live, offset))
    cnf.clauses.extend([-lit, active] for lit in _lits(live, offset))
    leaders = []
    for block in blocks:
        lits = _lits(block, offset)
        cnf.weight_bound(lits, bound)
        if len(blocks) > 1:
            leader = lits[0] if len(lits) == 1 else cnf.fresh()
            if len(lits) > 1:
                cnf.clauses.extend([-lit, leader] for lit in lits)
            leaders.append(leader)
    cnf.weight_bound(leaders, 1)

    for row in checks:
        if row & live:
            cnf.parity(_lits(row, offset), 0)
    cuts = [row for row in sorted(stabilizer_pool, key=_key)
            if 3 <= row.bit_count() <= min(8, 2 * bound)
            and (row & live).bit_count() >= row.bit_count() // 2]
    for row in cuts[:3 * len(stabilizers)]:
        cnf.coset_cut(row, live, offset, bound)

    if bound <= 1 or not tests:
        cnf.clauses.append([-active] + _lits(cover, offset))
    elif len(tests) == 1:
        cnf.parity(_lits(tests[0], offset), 1, -active)
    else:
        signals = [cnf.xor(_lits(row, offset)) for row in tests]
        cnf.clauses.append([-active] + signals)
        if any(row.bit_count() > 1 for row in tests):
            cnf.clauses.append([-active] + _lits(cover, offset))


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = instance["n"]
    bound = min(n, instance["max_weight"])
    meta = {"selector": 1}
    if n <= 0 or instance["k"] <= 0 or bound < 0:
        return 1, [[1], [-1]], meta

    x = _row_data(instance["HX"])
    z = _row_data(instance["HZ"])
    same = x[0] == z[0]
    full = (1 << n) - 1
    cnf = _CNF(1 + (n if same else 2 * n))
    _branch(cnf, full, bound, x, z, 1, 1)
    if same:
        cnf.clauses.append([1])
    else:
        _branch(cnf, full, bound, z, x, n + 1, -1)
    return cnf.nvars, cnf.clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positive = {lit for lit in model_lits if lit > 0}
    n = instance["n"]
    is_x = meta["selector"] in positive
    offset = 1 if is_x else n + 1
    return {
        "type": "X" if is_x else "Z",
        "support": [q for q in range(n) if offset + q + 1 in positive],
    }
