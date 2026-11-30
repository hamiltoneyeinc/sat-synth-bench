from itertools import combinations
from math import comb


def _bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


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


def _rref(rows):
    basis = {}
    for row in rows:
        _insert(basis, row)
    pivots = sum(basis)
    for pivot in sorted(basis, reverse=True):
        row = basis[pivot]
        for other in _bits(row & (pivots ^ pivot)):
            row ^= basis[other]
        basis[pivot] = row
    return basis


def _branch(stabilizers, opposite_basis, opposite_rows, universe):
    # These masks are the images of the coordinate vectors in the quotient
    # by the stabilizers. Keep the last coordinate for each nonzero image.
    seen = {0}
    active = 0
    for bit in reversed(list(_bits(universe))):
        image = stabilizers.get(bit, 0) ^ bit
        if image not in seen:
            seen.add(image)
            active |= bit

    # Clear stabilizer pivots symbolically. On the resulting free coordinates,
    # independent columns of the commutation matrix determine the pivot
    # values. A commuting vector is nontrivial iff a remaining value is odd.
    forms = dict.fromkeys(_bits(universe ^ sum(stabilizers)))
    columns = dict.fromkeys(forms, 0)
    for bit in forms:
        forms[bit] = bit
    for pivot, row in stabilizers.items():
        for bit in _bits(row ^ pivot):
            forms[bit] |= pivot
    free = sum(forms)
    for index, row in enumerate(opposite_basis.values()):
        for bit in _bits(row & free):
            columns[bit] |= 1 << index
    for bit in forms:
        forms[bit] &= active

    # Prefer to discard expensive parity forms when selecting pivot columns.
    pivots = {}
    logical = []
    for bit in sorted(forms, key=lambda bit: (-forms[bit].bit_count(), bit)):
        if not _insert(pivots, columns[bit]):
            logical.append(forms[bit])

    candidates = sorted({row & active for row in opposite_rows} - {0},
                        key=_row_key)
    echelon = {}
    checks = set()
    for row in candidates:
        if _insert(echelon, row):
            checks.add(row)
    checks.update(candidates[:2 * len(checks) + 8])
    checks.update(row for row in echelon.values() if row.bit_count() <= 3)

    # Adding a commutation check leaves a logical form unchanged on the kernel.
    short_checks = sorted(checks, key=_row_key)
    for index, form in enumerate(logical):
        weight = form.bit_count()
        for check in short_checks:
            if check.bit_count() >= 2 * weight:
                break
            reduced = form ^ check
            if reduced.bit_count() < weight:
                form = reduced
                weight = form.bit_count()
        logical[index] = form
    return active, checks, sorted(set(logical) - {0}, key=_row_key)


class _CNF:
    def __init__(self, nvars):
        self.nvars = nvars
        self.clauses = []
        self.xors = {}

    def fresh(self):
        self.nvars += 1
        return self.nvars

    def add(self, clause):
        if clause:
            self.clauses.append(clause)
        else:
            var = self.fresh()
            self.clauses.extend(([var], [-var]))

    def xor(self, terms):
        if len(terms) == 1:
            return terms[0]
        middle = len(terms) // 2
        a = self.xor(terms[:middle])
        b = self.xor(terms[middle:])
        key = (min(a, b), max(a, b))
        out = self.xors.get(key)
        if out is None:
            out = self.fresh()
            self.xors[key] = out
            self.clauses.extend((
                [a, b, -out], [-a, -b, -out],
                [a, -b, out], [-a, b, out],
            ))
        return out

    def parity(self, terms, odd, guard):
        length = len(terms)
        if length > 3:
            a, b = length // 3, 2 * length // 3
            terms = [self.xor(terms[:a]), self.xor(terms[a:b]),
                     self.xor(terms[b:])]
        for assignment in range(1 << len(terms)):
            if (assignment.bit_count() & 1) != odd:
                self.add(guard + [
                    -var if assignment & (1 << i) else var
                    for i, var in enumerate(terms)
                ])

    def at_most(self, terms, bound, guard):
        size = len(terms)
        if bound >= size:
            return
        if bound < 0:
            self.add(guard)
            return
        if (bound == 0 or bound == size - 1
                or (size <= 12 and comb(size, bound + 1) <= 20)):
            self.clauses.extend(
                guard + [-var for var in subset]
                for subset in combinations(terms, bound + 1)
            )
            return

        # Unary thresholds. Use forward implications for an upper bound, or
        # backward implications on zero counts when that needs fewer levels.
        lower = size - bound < bound + 1
        target = size - bound if lower else bound + 1
        cap = target if lower else bound
        offset = int(lower)
        if lower:
            terms = [-var for var in terms]

        def merge(start, end, root=False):
            width = end - start
            if width == 1:
                return [terms[start]]
            middle = (start + end) // 2
            left = merge(start, middle)
            right = merge(middle, end)
            if lower:
                left.append(0)
                right.append(0)
            else:
                left = [0] + [-var for var in left]
                right = [0] + [-var for var in right]
            out = []
            if not root:
                count = min(width, cap)
                out = list(range(self.nvars + 1, self.nvars + count + 1))
                self.nvars += count
            top = min(width, target)
            bottom = target if root else 1
            for i, a in enumerate(left):
                first = max(0, bottom - i - offset)
                last = min(len(right) - 1, top - i - offset)
                for j in range(first, last + 1):
                    b = right[j]
                    level = i + j + offset
                    clause = [a] if a else []
                    if b:
                        clause.append(b)
                    if root or level > cap:
                        self.clauses.append(guard + clause)
                    else:
                        clause.append(-out[level - 1] if lower else out[level - 1])
                        self.clauses.append(clause)
            return out

        merge(0, size, root=True)


def _symmetry(cnf, rows, active, variables, bound, guard):
    # In each coset take a minimum-weight vector, then the lexicographically
    # least such vector in qubit order with 0 < 1. No stabilizer flip can
    # lower its weight or improve its lexicographic order at equal weight.
    for row in sorted(rows, key=_row_key):
        width = row.bit_count()
        if not 3 <= width <= 12:
            continue
        half = width // 2
        first = (row & -row) & active if width % 2 == 0 else 0
        terms = [variables[bit] for bit in _bits((row & active) ^ first)]
        if bound > half:
            cnf.at_most(terms, half, guard)
        if first and bound >= half:
            cnf.at_most(terms, half - 2, guard + [-variables[first]])


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = instance["n"]
    bound = instance["max_weight"]
    if n <= 0 or instance["k"] <= 0 or bound < 1:
        return 1, [[1], [-1]], {"qubits": [], "selector": 0}

    hx, hz = (
        sorted({sum(1 << qubit for qubit in support) for support in matrix},
               key=_row_key)
        for matrix in (instance["HX"], instance["HZ"])
    )
    sx, sz = _rref(hx), _rref(hz)
    universe = (1 << n) - 1
    branches = [_branch(sx, sz, hz, universe)]
    symmetry_rows = [set(hx).union(sx.values())]
    if sx != sz:
        branches.append(_branch(sz, sx, hx, universe))
        symmetry_rows.append(set(hz).union(sz.values()))

    active = branches[0][0] | branches[-1][0]
    variables = {bit: i for i, bit in enumerate(_bits(active), 1)}
    cnf = _CNF(len(variables))
    selector = cnf.fresh() if len(branches) == 2 else 0

    # Share the support and its cardinality bound across the two CSS types.
    cnf.at_most(list(variables.values()), bound, [])
    common = branches[0][1] & branches[-1][1]
    frequency = dict.fromkeys(variables.values(), 0)
    for _, checks, logical in branches:
        for row in checks.union(logical):
            for bit in _bits(row):
                frequency[variables[bit]] += 1

    def terms(row):
        return sorted((variables[bit] for bit in _bits(row)),
                      key=lambda var: (-frequency[var], var))

    for row in sorted(common, key=_row_key):
        cnf.parity(terms(row), 0, [])
    for index, (allowed, checks, logical) in enumerate(branches):
        guard = [selector if index else -selector] if selector else []
        for bit in _bits(active ^ allowed):
            cnf.clauses.append(guard + [-variables[bit]])
        for row in sorted(checks - common, key=_row_key):
            cnf.parity(terms(row), 0, guard)
        if len(logical) == 1:
            cnf.parity(terms(logical[0]), 1, guard)
        else:
            cnf.add(guard + [cnf.xor(terms(row)) for row in logical])
        _symmetry(cnf, symmetry_rows[index], allowed, variables, bound, guard)

    meta = {"qubits": [bit.bit_length() - 1 for bit in variables],
            "selector": selector}
    return cnf.nvars, cnf.clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positive = {lit for lit in model_lits if lit > 0}
    selector = meta["selector"]
    return {
        "type": "X" if not selector or selector in positive else "Z",
        "support": [qubit for var, qubit in enumerate(meta["qubits"], 1)
                    if var in positive],
    }
