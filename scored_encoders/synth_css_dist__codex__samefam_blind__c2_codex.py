from __future__ import annotations

from itertools import combinations


_weight = getattr(int, "bit_count", lambda value: bin(value).count("1"))


def _indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def _row_masks(rows):
    return sorted({sum(1 << q for q in row) for row in rows} - {0})


def _rref(rows, columns):
    """Reduce a rowspace using pivots in an injective column restriction."""
    basis = {}
    for row in rows:
        while row & columns:
            available = row & columns
            pivot = available & -available
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]

    pivot_mask = sum(basis)
    for pivot in sorted(basis, reverse=True):
        row = basis[pivot]
        other = (row & pivot_mask) ^ pivot
        while other:
            bit = other & -other
            row ^= basis[bit]
            other ^= bit
        basis[pivot] = row

    return {bit.bit_length() - 1: row for bit, row in basis.items()}, pivot_mask


class _CNF:
    def __init__(self):
        self.nvars = 0
        self.clauses = []
        self.xor_pairs = {}

    def new(self):
        self.nvars += 1
        return self.nvars

    def fold_xor(self, lits, width):
        while len(lits) > width:
            pairs = min(len(lits) // 2, len(lits) - width)
            folded = []
            for i in range(0, 2 * pairs, 2):
                a, b = lits[i], lits[i + 1]
                key = (min(a, b), max(a, b))
                out = self.xor_pairs.get(key)
                if out is None:
                    out = self.new()
                    self.xor_pairs[key] = out
                    self.clauses.extend((
                        [-a, -b, -out], [a, b, -out],
                        [-a, b, out], [a, -b, out],
                    ))
                folded.append(out)
            lits = folded + lits[2 * pairs:]
        return lits

    def even(self, lits):
        lits = self.fold_xor(lits, 4)
        for pattern in range(1, 1 << len(lits)):
            if _weight(pattern) & 1:
                self.clauses.append([
                    -lit if pattern & (1 << i) else lit
                    for i, lit in enumerate(lits)
                ])

    def at_most(self, lits, limit, guard):
        size = len(lits)
        if limit >= size:
            return
        overflow = limit + 1
        if overflow == size:
            self.clauses.append([-lit for lit in lits])
            return
        if size <= 5 or (limit == 1 and size <= 8):
            self.clauses.extend(
                [-lit for lit in group] for group in combinations(lits, overflow)
            )
            return

        def build(start, stop):
            length = stop - start
            if length == 1:
                return 1, [lits[start]]

            mid = (start + stop) // 2
            left_size, right_size = mid - start, stop - mid
            left_low, left = build(start, mid)
            right_low, right = build(mid, stop)

            # A threshold must be able to reach overflow with the outside leaves.
            low = max(1, overflow - (size - length))
            high = min(length, overflow)
            if length == size:
                counts = [0]
            else:
                counts = [self.new() for _ in range(low, high + 1)]
                self.clauses.append([-counts[0], guard])
                self.clauses.extend(
                    [-higher, lower] for lower, higher in zip(counts, counts[1:])
                )

            for total, out in enumerate(counts, low):
                first = max(0, total - right_size)
                last = min(total, left_size)
                for i in range(first, last + 1):
                    j = total - i
                    clause = [out] if out else []
                    if i:
                        clause.append(-left[i - left_low])
                    if j:
                        clause.append(-right[j - right_low])
                    self.clauses.append(clause)
            return low, counts

        build(0, size)


def _commutation(cnf, rows, variables):
    active = sum(1 << q for q in variables)
    candidates = {row & active for row in rows} - {0}
    seeds = sorted(candidates, key=lambda row: (_weight(row), row))[:48]
    for a, b in combinations(seeds, 2):
        row = a ^ b
        size = _weight(row)
        if size <= 4 or (size <= 8 and size < min(_weight(a), _weight(b))):
            candidates.add(row)

    # Keep a sparse spanning set and a bounded number of short redundant checks.
    pivots = {}
    extras = len(variables)
    for row in sorted(candidates, key=lambda row: (_weight(row), row)):
        reduced = row
        while reduced:
            pivot = reduced.bit_length()
            previous = pivots.get(pivot)
            if previous is None:
                pivots[pivot] = reduced
                break
            reduced ^= previous
        if not reduced:
            if extras == 0 or _weight(row) > 6:
                continue
            extras -= 1
        cnf.even([variables[q] for q in _indices(row)])


def _stabilizer_symmetry(cnf, rows, signatures, representatives, variables, limit):
    cutoff = min(6, 2 * limit)
    if cutoff < 3:
        return

    short = set()
    for row in rows:
        reduced = 0
        for q in _indices(row):
            representative = representatives.get(signatures[q])
            if representative is not None:
                reduced ^= 1 << representative
        if 3 <= _weight(reduced) <= cutoff:
            short.add(reduced)

    seeds = [
        (q, sum(1 << i for i in signatures[q]))
        for q in list(variables)[:96]
    ]
    for (a, left), (b, right) in combinations(seeds, 2):
        c = representatives.get(tuple(_indices(left ^ right)), -1)
        if c > b:
            short.add((1 << a) | (1 << b) | (1 << c))

    # Choose the lexicographically smallest vector among minimum-weight witnesses.
    # Flipping a stabilizer cannot improve its weight or improve a weight tie.
    for row in sorted(short):
        lits = [variables[q] for q in _indices(row)]
        half = len(lits) // 2
        if len(lits) % 2 == 0:
            head, *lits = lits
            cnf.clauses.extend(
                [-head] + [-lit for lit in group]
                for group in combinations(lits, half - 1)
            )
        if limit > half:
            cnf.clauses.extend(
                [-lit for lit in group] for group in combinations(lits, half + 1)
            )


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = instance["n"]
    limit = instance["max_weight"]
    if n <= 0 or instance["k"] <= 0 or limit < 1:
        return 1, [[1], [-1]], {}

    hx = _row_masks(instance["HX"])
    hz = _row_masks(instance["HZ"])
    columns = (1 << n) - 1
    x_basis, x_pivots = _rref(hx, columns)
    # Orthogonality makes projection of HZ off the HX pivots injective.
    z_basis, _ = _rref(hz, columns ^ x_pivots)
    free = [q for q in range(n) if q not in x_basis and q not in z_basis]
    x_rows = hx + list(x_basis.values())
    z_rows = hz + list(z_basis.values())

    cnf = _CNF()
    selector = cnf.new()

    def branch(stabilizers, basis, checks, guard):
        # Signatures are the images of unit vectors after clearing stabilizer pivots.
        signatures = [(q,) for q in range(n)]
        for q, row in basis.items():
            signatures[q] = tuple(_indices(row ^ (1 << q)))

        # Zero signatures permit a single-qubit flip. Equal signatures permit
        # a two-qubit flip, so only the last qubit can occur in the chosen witness.
        representatives = {sig: q for q, sig in enumerate(signatures) if sig}
        variables = {q: cnf.new() for q in sorted(representatives.values())}
        cnf.clauses.extend([-lit, guard] for lit in variables.values())
        cnf.at_most(list(variables.values()), limit, guard)
        _commutation(cnf, checks, variables)

        # After clearing stabilizer pivots, check equations determine the other
        # pivots from the free coordinates. A zero free part is therefore trivial.
        logical = {q: [] for q in free}
        for q, lit in variables.items():
            for coordinate in signatures[q]:
                if coordinate in logical:
                    logical[coordinate].append(lit)
        detectors = [lits for lits in logical.values() if lits]
        if len(detectors) == 1:
            cnf.even(detectors[0] + [guard])
        else:
            outputs = []
            for lits in detectors:
                out = cnf.fold_xor(lits, 1)[0]
                outputs.append(out)
                if len(lits) > 1:
                    cnf.clauses.append([-out, guard])
            cnf.clauses.append([-guard] + outputs)

        _stabilizer_symmetry(cnf, stabilizers, signatures, representatives, variables, limit)
        return list(variables.items())

    meta = {
        "selector": selector,
        "X": branch(x_rows, x_basis, z_rows, selector),
        "Z": branch(z_rows, z_basis, x_rows, -selector),
    }
    return cnf.nvars, cnf.clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positive = {lit for lit in model_lits if lit > 0}
    kind = "X" if meta["selector"] in positive else "Z"
    return {"type": kind, "support": [q for q, lit in meta[kind] if lit in positive]}
