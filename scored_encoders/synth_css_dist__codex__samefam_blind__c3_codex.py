from itertools import combinations


def _literals(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()
        mask ^= bit


def _ordered(rows):
    return sorted(rows, key=lambda row: (row.bit_count(), row))


def _echelon(rows, blocked=0, high=False):
    pivots = {}
    basis = []
    for original in rows:
        row = original
        while available := row & ~blocked:
            bit = (1 << (available.bit_length() - 1)) if high else available & -available
            if bit not in pivots:
                pivots[bit] = row
                basis.append(original)
                break
            row ^= pivots[bit]
    return pivots, basis


def _reduced(pivots, high=False):
    reduced = {}
    done = 0
    for bit in sorted(pivots, reverse=not high):
        row = pivots[bit]
        remaining = row & done
        while remaining:
            other = remaining & -remaining
            row ^= reduced[other]
            remaining ^= other
        reduced[bit] = row
        done |= bit
    return reduced


def _shorten(row, rows, skip=-1):
    weight = row.bit_count()
    for index, other in enumerate(rows):
        if index != skip:
            candidate = row ^ other
            size = candidate.bit_count()
            if size < weight:
                row, weight = candidate, size
    return row


def _checks(supports):
    rows = {sum(1 << q for q in support) for support in supports if support}
    initial = _ordered(rows)
    for high in (False, True):
        pivots, _ = _echelon(initial, high=high)
        rows.update(pivots.values())
        rows.update(_reduced(pivots, high).values())
    candidates = _ordered(rows)
    _, basis = _echelon(candidates)

    # Replacing a basis row by its XOR with other rows preserves its span.
    for _ in range(2):
        changed = False
        for index, row in enumerate(basis):
            shorter = _shorten(row, basis, index)
            if shorter != row:
                basis[index] = shorter
                changed = True
        if not changed:
            break
    selected = set(basis)
    extras = [row for row in candidates if row.bit_count() <= 6 and row not in selected]
    return _ordered(selected.union(extras[:len(basis)]))


def _logical_tests(own, opposite, universe):
    layouts = []
    for high in (False, True):
        pivots, _ = _echelon(own, high=high)
        own_columns = sum(pivots)
        other_pivots, _ = _echelon(opposite, own_columns, high)
        free = universe & ~(own_columns | sum(other_pivots))
        reduced = _reduced(pivots, high)

        # These coordinates remain after clearing the own stabilizer pivots.
        # For a commuting vector, they determine the entire reduced vector.
        tests = []
        while free:
            bit = free & -free
            test = bit | sum(pivot for pivot, row in reduced.items() if row & bit)
            # Opposite checks evaluate to zero on commuting vectors.
            test = _shorten(test, opposite)
            tests.append(_shorten(test, opposite))
            free ^= bit
        layouts.append(tests)
    return min(layouts, key=lambda tests: sum(row.bit_count() for row in tests))


def _commutation_masks(rows, n, bound):
    if bound == 1:
        touched = 0
        for row in rows:
            touched |= row
        return [1 << (var - 1) for var in _literals(touched)]
    if bound != 2:
        return rows

    # With at most two selections, each nonzero syndrome class must occur
    # an even number of times.
    syndromes = [0] * n
    for index, row in enumerate(rows):
        for var in _literals(row):
            syndromes[var - 1] |= 1 << index
    groups = {}
    for q, syndrome in enumerate(syndromes):
        if syndrome:
            groups[syndrome] = groups.get(syndrome, 0) | (1 << q)
    return groups.values()


def _guarded(x_rows, z_rows, selector):
    x_rows, z_rows = set(x_rows), set(z_rows)
    for row in _ordered(x_rows | z_rows):
        if row in x_rows and row in z_rows:
            yield row, []
        else:
            yield row, [selector if row in x_rows else -selector]


def _split(mask):
    low = (mask & -mask).bit_length() - 1
    high = mask.bit_length() - 1
    shift = (low ^ high).bit_length() - 1
    boundary = (high >> shift) << shift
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
        if mask not in self.parities:
            left, right = _split(mask)
            a, b = self.parity(left), self.parity(right)
            out = self.new()
            self.clauses.extend([
                [a, b, -out], [-a, -b, -out],
                [a, -b, out], [-a, b, out],
            ])
            self.parities[mask] = out
        return self.parities[mask]

    def even(self, mask, guard):
        parts = [mask]
        while len(parts) < 4:
            index = max(range(len(parts)), key=lambda i: parts[i].bit_count())
            if parts[index].bit_count() == 1:
                break
            parts[index:index + 1] = _split(parts[index])
        terms = [self.parity(part) for part in parts]
        for assignment in range(1 << len(terms)):
            if assignment.bit_count() % 2:
                self.clauses.append(guard + [
                    -var if assignment & (1 << i) else var
                    for i, var in enumerate(terms)
                ])


def _weight_bound(cnf, n, bound):
    if bound >= n:
        return
    if bound == 0:
        cnf.clauses.extend([-var] for var in range(1, n + 1))
        return
    if bound == n - 1:
        cnf.clauses.append(list(range(-1, -n - 1, -1)))
        return

    # Use the smaller threshold and emit only the implication direction
    # needed to force the root bound.
    lower = n - bound < bound + 1
    cap = n - bound if lower else bound + 1
    offset = int(lower)

    def merge(start, stop):
        size = stop - start
        if size == 1:
            var = start + 1
            return [-var if lower else var]

        middle = (start + stop) // 2
        left, right = merge(start, middle), merge(middle, stop)
        root = size == n
        limit = 0 if root else min(size, cap if lower else cap - 1)
        outputs = [cnf.new() for _ in range(limit)]
        cnf.clauses.extend([-hi, lo] for lo, hi in zip(outputs, outputs[1:]))
        thresholds = (cap,) if root else range(1, min(size, cap) + 1)

        for threshold in thresholds:
            head = []
            if threshold <= limit:
                var = outputs[threshold - 1]
                head = [-var if lower else var]
            total = threshold - offset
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
                cnf.clauses.append(clause)
        return outputs

    merge(0, n)


def _coset_constraints(cnf, mask, guard, bound):
    # A minimum-weight representative can break ties by preferring zero
    # at the first position where two supports differ.
    size = mask.bit_count()
    half = size // 2
    if size > 8 or size > 2 * bound:
        return
    literals = list(_literals(mask))
    if size % 2 == 0:
        first, *literals = literals
        for chosen in combinations(literals, half - 1):
            cnf.clauses.append(guard + [-first] + [-var for var in chosen])
    if half + 1 <= bound:
        for chosen in combinations(literals, half + 1):
            cnf.clauses.append(guard + [-var for var in chosen])


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = instance["n"]
    bound = instance["max_weight"]
    meta = {"selector": 0}
    if n <= 0 or instance["k"] <= 0 or bound < 0:
        return 1, [[1], [-1]], meta

    x_checks = _checks(instance["HX"])
    z_checks = _checks(instance["HZ"])
    selector = n + 1 if x_checks != z_checks else 0
    meta["selector"] = selector
    cnf = _CNF(selector or n)
    cnf.clauses.append(list(range(1, n + 1)))

    x_commutes = _commutation_masks(z_checks, n, bound)
    z_commutes = _commutation_masks(x_checks, n, bound)
    for row, guard in _guarded(x_commutes, z_commutes, selector):
        cnf.even(row, guard)

    universe = (1 << n) - 1
    branches = [(x_checks, z_checks, [selector] if selector else [])]
    if selector:
        branches.append((z_checks, x_checks, [-selector]))
    for own, opposite, guard in branches:
        tests = _logical_tests(own, opposite, universe)
        clause = guard + [cnf.parity(test) for test in tests]
        if not clause:
            return 1, [[1], [-1]], meta
        cnf.clauses.append(clause)

    for row, guard in _guarded(x_checks, z_checks, selector):
        _coset_constraints(cnf, row, guard, bound)
    _weight_bound(cnf, n, bound)
    return cnf.nvars, cnf.clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positive = {var for var in model_lits if var > 0}
    return {
        "type": "Z" if meta["selector"] in positive else "X",
        "support": [q for q in range(instance["n"]) if q + 1 in positive],
    }
