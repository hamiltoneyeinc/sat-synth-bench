from itertools import combinations
from math import comb


def _bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def _image(row, columns):
    result = 0
    for i in _bits(row):
        result ^= columns[i]
    return result


def _ordered(rows):
    return sorted(set(rows) - {0}, key=lambda row: (row.bit_count(), row))


def _insert(row, pivots):
    while row:
        i = row.bit_length() - 1
        if i not in pivots:
            pivots[i] = row
            return True
        row ^= pivots[i]
    return False


def _basis(rows):
    pivots = {}
    for row in rows:
        _insert(row, pivots)
    return pivots


def _columns(pivots, n):
    columns = []
    for i in range(n):
        bit = 1 << i
        columns.append(_image(pivots[i] ^ bit, columns) if i in pivots else bit)
    return columns


def _transpose(rows, n):
    columns = [0] * n
    for i, row in enumerate(rows):
        for j in _bits(row):
            columns[j] |= 1 << i
    return columns


class _CNF:
    def __init__(self):
        self.nvars = 0
        self.clauses = []
        self.xors = {}

    def new(self):
        self.nvars += 1
        return self.nvars

    def xor(self, a, b):
        key = (min(a, b), max(a, b))
        out = self.xors.get(key)
        if out is None:
            out = self.new()
            self.xors[key] = out
            self.clauses.extend(([a, b, -out], [-a, -b, -out],
                                 [-a, b, out], [a, -b, out]))
        return out

    def fold(self, lits, limit):
        while len(lits) > limit:
            pairs = min(len(lits) // 2, len(lits) - limit)
            lits = [self.xor(lits[i], lits[i + 1])
                    for i in range(0, 2 * pairs, 2)] + lits[2 * pairs:]
        return lits

    def even(self, lits):
        lits = self.fold(lits, 3)
        for mask in range(1, 1 << len(lits)):
            if mask.bit_count() & 1:
                self.clauses.append([-x if mask >> i & 1 else x
                                     for i, x in enumerate(lits)])

    def cap(self, lits, bound):
        if bound >= len(lits):
            return
        if bound == 0:
            self.clauses.extend([-x] for x in lits)
        elif comb(len(lits), bound + 1) <= 24:
            self.clauses.extend([-x for x in group]
                                for group in combinations(lits, bound + 1))
        else:
            self.totalize(lits, bound, root=True)

    def totalize(self, lits, bound, root=False):
        # Output i represents at least i+1 selected leaves.
        if len(lits) == 1:
            return lits
        mid = len(lits) // 2
        left = self.totalize(lits[:mid], bound)
        right = self.totalize(lits[mid:], bound)
        out = [] if root else [self.new() for _ in range(min(bound, len(lits)))]
        if not root:
            for side in (left, right):
                self.clauses.extend([-x, out[i]] for i, x in enumerate(side))
        for i, a in enumerate(left, 1):
            remaining = bound - i
            if not root:
                for j, b in enumerate(right[:remaining]):
                    self.clauses.append([-a, -b, out[i + j]])
            if remaining < len(right):
                self.clauses.append([-a, -right[remaining]])
        return out


def _commuting(cnf, rows, xs, bound):
    pivots = _basis(rows)
    if bound <= 2:
        groups = {}
        for x, syndrome in zip(xs, _transpose(pivots.values(), len(xs))):
            if syndrome:
                groups.setdefault(syndrome, []).append(x)
        if bound == 1:
            cnf.clauses.extend([-x] for group in groups.values() for x in group)
            return []
        for group in groups.values():
            if len(group) <= 8:
                for i, x in enumerate(group):
                    cnf.clauses.append([-x] + group[:i] + group[i + 1:])
        if all(len(group) <= 8 for group in groups.values()):
            return []

    normal = _columns(pivots, len(xs))
    representatives = {}
    substitute = []
    for i, label in enumerate(normal):
        if not label:
            cnf.clauses.append([-xs[i]])
            substitute.append(0)
        else:
            j = representatives.setdefault(label, i)
            substitute.append(1 << j)
            if i != j:
                cnf.clauses.extend(([-xs[i], xs[j]], [xs[i], -xs[j]]))
    sparse = [row for row in pivots.values() if row.bit_count() <= 4]
    for row in _ordered(_image(row, substitute) for row in rows + sparse):
        cnf.even([xs[i] for i in _bits(row)])
    return normal


def _pair_symmetry(cnf, keys, xs, bound):
    # Equal quotient labels permit substitution within the same coset.
    singles = set(keys)
    best = {}
    banned = {}
    for i in range(len(keys) - 1, -1, -1):
        for j in range(i + 1, len(keys)):
            label = keys[i] ^ keys[j]
            if label in singles:
                banned[i, j] = None
            elif label in best:
                banned[i, j] = best[label]
            else:
                best[label] = (i, j)
    for (i, j), twin in banned.items():
        cnf.clauses.append([-xs[i], -xs[j]])
        if bound >= 3 and twin is not None:
            a, b = twin
            for q in (i, j):
                if ((min(q, a), max(q, a)) not in banned
                        and (min(q, b), max(q, b)) not in banned):
                    cnf.clauses.append([-xs[a], -xs[b], -xs[q]])


def _local_symmetry(cnf, rows, xs, bound, paired):
    # A minimum-weight representative, lexicographically least among ties,
    # survives each constraint. Compare its support with its translate.
    rows = _ordered(rows)
    rows = _ordered(rows + list(_basis(rows).values()))
    low = 5 if paired else 3
    high = 2 * bound
    extra = set()
    for a, b in combinations(rows[:48], 2):
        row = a ^ b
        size = row.bit_count()
        if low <= size <= min(high, 8) and size < max(a.bit_count(), b.bit_count()):
            extra.add(row)
    for row in _ordered(rows + _ordered(extra)[:2 * len(xs)]):
        size = row.bit_count()
        if not low <= size <= high:
            continue
        lits = [xs[i] for i in _bits(row)]
        half = size // 2
        if size & 1:
            cnf.cap(lits, half)
        elif size <= 8:
            if half < bound:
                cnf.cap(lits[1:], half)
            for group in combinations(lits[1:], half - 1):
                cnf.clauses.append([-lits[0]] + [-x for x in group])
        else:
            cnf.cap([lits[0]] + lits, half)


def _logical_bits(cnf, keys, normal, xs, n):
    # Transposing the quotient map spans the stabilizer annihilator.
    # Select independent functionals modulo the commuting checks.
    candidates = []
    for row in _transpose(keys, n):
        reduced = _image(row, normal)
        if reduced:
            shortest = min((row, reduced), key=lambda r: (r.bit_count(), r))
            candidates.append((shortest, reduced))
    pivots = {}
    outputs = []
    for row, reduced in sorted(candidates, key=lambda p: (p[0].bit_count(), p)):
        if _insert(reduced, pivots):
            outputs.append(cnf.fold([xs[i] for i in _bits(row)], 1)[0])
    return outputs


def _branch(cnf, stabilizers, checks, columns, bound, gate):
    # Delete zero quotient columns and keep one qubit per distinct nonzero
    # column. Projecting onto these qubits preserves the coset and lowers weight.
    representatives = {}
    physical, keys, project = [], [], []
    restrict = [0] * len(columns)
    for i, label in enumerate(columns):
        if label and label not in representatives:
            bit = 1 << len(keys)
            representatives[label] = bit
            restrict[i] = bit
            keys.append(label)
            physical.append(i)
        project.append(representatives.get(label, 0))

    xs = [cnf.new() for _ in keys]
    bound = min(bound, len(xs))
    if gate:
        cnf.clauses.extend([gate, -x] for x in xs)
    cnf.cap(xs, bound)
    rows = _ordered(_image(row, restrict) for row in checks)
    normal = _commuting(cnf, rows, xs, bound)
    paired = 2 <= bound and len(xs) <= 512
    if paired:
        _pair_symmetry(cnf, keys, xs, bound)
    if bound >= 2:
        _local_symmetry(cnf, [_image(row, project) for row in stabilizers],
                        xs, bound, paired)

    # Any zero-label support of size 3 or 4 contains a banned pair.
    if bound <= 2 or (paired and bound <= 4):
        witness = xs
    else:
        witness = _logical_bits(cnf, keys, normal, xs, len(columns))
    cnf.clauses.append(([-gate] if gate else []) + witness)
    return physical, xs


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = instance["n"]
    bound = instance["max_weight"]
    if n == 0 or instance["k"] <= 0 or bound <= 0:
        return 1, [[1], [-1]], {"branches": {}}

    hx, hz = (_ordered(sum(1 << i for i in row) for row in instance[name])
              for name in ("HX", "HZ"))
    xcols = _columns(_basis(hx), n)
    zcols = _columns(_basis(hz), n)
    cnf = _CNF()
    gate = 0 if xcols == zcols else cnf.new()
    branches = {"X": _branch(cnf, hx, hz, xcols, bound, gate)}
    if gate:
        branches["Z"] = _branch(cnf, hz, hx, zcols, bound, -gate)
    return cnf.nvars, cnf.clauses, {"branches": branches}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positive = {lit for lit in model_lits if lit > 0}
    for kind, (physical, variables) in meta["branches"].items():
        support = [i for i, lit in zip(physical, variables) if lit in positive]
        if support:
            return {"type": kind, "support": support}
    raise ValueError("Model contains no logical operator")
