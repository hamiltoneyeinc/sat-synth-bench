"""CNF encoding for bounded minimum distance of a CSS code."""

from bisect import bisect_right
from itertools import combinations

def _bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit

def _key(row):
    return row.bit_count(), row

def _project(row, images):
    result = 0
    for bit in _bits(row):
        result ^= images.get(bit, 0)
    return result

def _insert(basis, row):
    while row:
        pivot = row & -row
        if pivot not in basis:
            basis[pivot] = row
            return True
        row ^= basis[pivot]
    return False

def _basis(rows):
    basis = {}
    for row in sorted(set(rows), key=_key):
        _insert(basis, row)
    pivots = 0
    for pivot in sorted(basis, reverse=True):
        row = basis[pivot]
        while row & pivots:
            overlap = row & pivots
            row ^= basis[overlap & -overlap]
        basis[pivot] = row
        pivots |= pivot
    return basis

def _pool(rows, limit=6):
    short = sorted(rows, key=_key)[:96]
    return rows | {
        a ^ b for a, b in combinations(short, 2)
        if a & b and (a ^ b).bit_count() <= max(limit, b.bit_count() - 1)
    }

def _groups(full, own, checking, bound, cuts):
    quotient = {bit: bit ^ own.get(bit, 0) for bit in _bits(full)}

    def preferred(groups):
        best = {}
        for group in groups:
            residue = _project(group, quotient)
            if residue:
                cost = group.bit_count(), -(group & -group)
                if residue not in best or cost < best[residue][0]:
                    best[residue] = cost, group
        return {group & -group: group for _, group in best.values()}

    # Choose a minimum-weight logical, then lexicographically minimize its bits.
    # Toggling equal-residue groups preserves its logical coset.
    live = sum(preferred(_bits(full)).values())
    while live:
        reduced = checking if live == full else _basis(row & live for row in checking.values())
        equal = {}
        for bit in _bits(live):
            residue = bit ^ reduced.get(bit, 0)
            if residue:
                equal[residue] = equal.get(residue, 0) | bit
        groups = preferred(
            group for group in equal.values() if group.bit_count() <= bound
            and (group.bit_count() == 1 or not any(
                (row & group).bit_count() + bool(tie & group) > cap for row, cap, tie in cuts
            ))
        )
        remaining = sum(groups.values())
        if remaining == live:
            return groups
        live = remaining
    return {}

def _functionals(full, own, owners):
    # Project a basis of the orthogonal complement of the stabilizers.
    tails = {}
    for pivot, row in own.items():
        rep = owners.get(pivot, 0)
        if rep:
            for bit in _bits(row ^ pivot):
                tails[bit] = tails.get(bit, 0) ^ rep
    return {owners.get(bit, 0) ^ tails.get(bit, 0) for bit in _bits(full ^ sum(own))} - {0}

def _components(live, rows):
    blocks = []
    for row in rows:
        joined = sum(block for block in blocks if row & block)
        blocks = [block for block in blocks if not row & block] + [row | joined]
    return sorted(blocks + list(_bits(live ^ sum(blocks))), key=_key)

def _local(rows, functionals, block):
    checks, extras, span = [], [], {}
    for row in sorted(_pool({row & block for row in rows} - {0}), key=_key):
        if _insert(span, row):
            checks.append(row)
        elif row.bit_count() <= 6:
            extras.append(row)
    checks = sorted(checks + extras[:len(checks)], key=_key)
    short = checks[:64]
    candidates = set()
    for row in {mask & block for mask in functionals} - {0}:
        for check in short:
            shorter = row ^ check
            if _key(shorter) < _key(row):
                row = shorter
        if row:
            candidates.add(row)
    tests = [row for row in sorted(_pool(candidates), key=_key) if _insert(span, row)]
    return checks, tests

class _CNF:
    def __init__(self):
        self.nvars = 1
        self.clauses = []
        self.xors = {}

    def fresh(self):
        self.nvars += 1
        return self.nvars

    def xor(self, lits):
        if len(lits) == 1:
            return lits[0]
        if lits not in self.xors:
            mid = len(lits) // 2
            a, b = self.xor(lits[:mid]), self.xor(lits[mid:])
            out = self.fresh()
            self.clauses.extend(([a, b, -out], [-a, -b, -out],
                                 [a, -b, out], [-a, b, out]))
            self.xors[lits] = out
        return self.xors[lits]

    def parity(self, lits, value, guard=0):
        if len(lits) > 4:
            a, b = len(lits) // 3, 2 * len(lits) // 3
            lits = (self.xor(lits[:a]), self.xor(lits[a:b]), self.xor(lits[b:]))
        prefix = [guard] if guard else []
        for assignment in range(1 << len(lits)):
            if assignment.bit_count() % 2 != value:
                self.clauses.append(prefix + [
                    -lit if assignment >> i & 1 else lit for i, lit in enumerate(lits)
                ])

    def covers(self, terms, bound):
        for size in range(1, len(terms) + 1):
            for group in combinations(terms, size):
                total = sum(weight for _, weight in group)
                if total - min(weight for _, weight in group) <= bound < total:
                    self.clauses.append([-lit for lit, _ in group])

    def totalizer(self, terms, bound, root=False):
        if len(terms) == 1:
            lit, weight = terms[0]
            return [(0, 0), (weight, lit)]
        mid = len(terms) // 2
        left = self.totalizer(terms[:mid], bound)
        right = self.totalizer(terms[mid:], bound)
        counts = [count for count, _ in right]
        outputs, last = {}, len(right)
        for a, x in left:
            stop = bisect_right(counts, bound - a)
            prefix = [-x] if x else []
            if stop < last:
                self.clauses.append(prefix + [-right[stop][1]])
                last = stop
            if root:
                continue
            for b, y in right[:stop]:
                total = a + b
                if total:
                    if total not in outputs:
                        outputs[total] = self.fresh()
                    self.clauses.append(prefix + ([-y] if y else []) + [outputs[total]])
        ordered = sorted(outputs.items())
        self.clauses.extend([-hi, lo] for (_, lo), (_, hi) in zip(ordered, ordered[1:]))
        return [(0, 0)] + ordered

    def at_most(self, terms, bound):
        remaining = sum(weight for _, weight in terms)
        if bound >= remaining:
            return
        if len(terms) <= 5:
            self.covers(terms, bound)
            return
        if remaining - bound <= min(weight for _, weight in terms):
            self.clauses.append([-lit for lit, _ in terms])
            return
        terms = sorted(terms, key=lambda term: (-term[1], term[0]))
        if 2 * bound <= remaining:
            self.totalizer(terms, bound, True)
            return
        states = {bound: 0}
        for lit, weight in terms:
            remaining -= weight
            following = {}
            for budget, signal in states.items():
                prefix = [-signal] if signal else []
                for cap, clause in ((budget, prefix), (budget - weight, prefix + [-lit])):
                    if cap >= remaining:
                        continue
                    if cap >= 0:
                        if cap not in following:
                            following[cap] = self.fresh()
                        clause = clause + [following[cap]]
                    self.clauses.append(clause)
            states = following

def _branch(cnf, full, bound, own, checking, own_rows, check_rows, active):
    # For an even stabilizer, equal overlap favors clearing its first bit.
    limit = min(8, 2 * bound)
    cuts = [(row, size // 2, (row & -row) if size % 2 == 0 else 0)
            for row in sorted(_pool(own_rows, limit), key=_key)
            if 3 <= (size := row.bit_count()) <= limit]
    groups = _groups(full, own, checking, bound, cuts)
    owners = {bit: rep for rep, group in groups.items() for bit in _bits(group)}
    rows = {_project(row, owners) for row in check_rows} - {0}
    basis = _basis(rows)
    rows.update(basis.values())
    functionals = _functionals(full, own, owners)
    blocks = []
    # Each kernel component commutes independently. A minimum logical
    # occupies one component, since some component must be nontrivial.
    for block in _components(sum(groups.values()), basis.values()):
        checks, tests = _local(rows, functionals, block)
        if tests:
            blocks.append((block, checks, tests))
    if not blocks:
        support = [cnf.fresh() for _ in _bits(full)]
        cnf.clauses.extend([-lit] for lit in support)
        cnf.clauses.append([-active] + support)
        return []

    mapping, physical, leaders = [], {}, []
    for block, checks, tests in blocks:
        variables = {bit: cnf.fresh() for bit in _bits(block)}
        terms = [(var, groups[bit].bit_count()) for bit, var in variables.items()]
        leader = active
        if len(blocks) > 1:
            leader = terms[0][0] if len(terms) == 1 else cnf.fresh()
            leaders.append(leader)
            cnf.clauses.append([-leader, active])
        for bit, var in variables.items():
            positions = list(_bits(groups[bit]))
            mapping.append((var, [q.bit_length() - 1 for q in positions]))
            physical.update((q, (var, leader)) for q in positions)
            if var != leader:
                cnf.clauses.append([-var, leader])
        if len(terms) == 1 and leader != active:
            continue
        cnf.at_most(terms, bound)
        for row in checks:
            cnf.parity(tuple(variables[bit] for bit in _bits(row)), 0)
        witnesses = [tuple(variables[bit] for bit in _bits(row)) for row in tests]
        if len(witnesses) == 1:
            cnf.parity(witnesses[0], 1, -leader)
        else:
            cnf.clauses.append([-leader] + [cnf.xor(lits) for lits in witnesses])
            if any(len(lits) > 1 for lits in witnesses):
                cnf.clauses.append([-leader] + sorted({v for lits in witnesses for v in lits}))
    if leaders:
        cnf.clauses.append([-active] + leaders)
        cnf.at_most([(lit, 1) for lit in leaders], 1)

    present, emitted = sum(physical), 0
    for row, cap, tie in cuts:
        weights = {}
        for bit in _bits(row & present):
            var, leader = physical[bit]
            local = weights.setdefault(leader, {})
            local[var] = local.get(var, 0) + 1 + (bit == tie)
        for local in weights.values():
            if sum(local.values()) > cap:
                cnf.covers(list(local.items()), cap)
                emitted += 1
        if emitted >= 3 * len(own):
            break
    return mapping

def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = instance["n"]
    bound = min(n, instance["max_weight"])
    meta = {"X": [], "Z": []}
    if n <= 0 or instance["k"] <= 0 or bound < 0:
        return 1, [[1], [-1]], meta
    x_rows, z_rows = ({sum(1 << q for q in row) for row in instance[key]} - {0}
                      for key in ("HX", "HZ"))
    x, z = _basis(x_rows), _basis(z_rows)
    x_rows.update(x.values())
    z_rows.update(z.values())
    full, cnf = (1 << n) - 1, _CNF()
    meta["X"] = _branch(cnf, full, bound, x, z, x_rows, z_rows, 1)
    if x == z:
        cnf.clauses.append([1])
    else:
        meta["Z"] = _branch(cnf, full, bound, z, x, z_rows, x_rows, -1)
    return cnf.nvars, cnf.clauses, meta

def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positive = {lit for lit in model_lits if lit > 0}
    kind = "X" if 1 in positive else "Z"
    support = sorted(q for var, group in meta[kind] if var in positive for q in group)
    return {"type": kind, "support": support}
