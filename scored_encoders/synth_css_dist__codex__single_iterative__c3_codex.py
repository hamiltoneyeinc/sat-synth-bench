"""SAT encoding for bounded minimum distance of a CSS code."""

from bisect import bisect_right
from collections import Counter
from itertools import combinations

def _bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit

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

def _pool(rows):
    short = sorted(rows, key=_key)[:96]
    return rows | {
        a ^ b for a, b in combinations(short, 2)
        if a & b and (a ^ b).bit_count() < max(7, b.bit_count())
    }

def _classes(full, own, checking, bound):
    # The lexicographically first minimum keeps only the last coordinate
    # in each nonzero singleton coset of the stabilizer space.
    last = {}
    for bit in _bits(full):
        last[bit ^ own.get(bit, 0)] = bit
    live = sum(bit for residue, bit in last.items() if residue)
    while live:
        reduced = checking
        if live != full:
            reduced = _basis(row & live for row in checking.values())
        groups = {}
        for bit in _bits(live):
            residue = bit ^ reduced.get(bit, 0)
            if residue:
                groups[residue] = groups.get(residue, 0) | bit
        # Equal check-space residues force equal coordinate values.
        kept = {g & -g: g for g in groups.values() if g.bit_count() <= bound}
        new_live = sum(kept.values())
        if new_live == live:
            return kept
        live = new_live
    return {}

def _project(row, owners):
    out = 0
    for bit in _bits(row):
        out ^= owners.get(bit, 0)
    return out

def _functionals(full, own, owners):
    # Project a basis of the stabilizer nullspace through the coordinate map.
    tails = {}
    for pivot, row in own.items():
        rep = owners.get(pivot, 0)
        if rep:
            for bit in _bits(row ^ pivot):
                tails[bit] = tails.get(bit, 0) ^ rep
    free = full ^ sum(own)
    return {owners.get(bit, 0) ^ tails.get(bit, 0) for bit in _bits(free)} - {0}

def _components(live, rows):
    blocks = []
    for row in rows:
        joined = [block for block in blocks if row & block]
        blocks = [block for block in blocks if not row & block]
        blocks.append(row | sum(joined))
    return sorted(blocks + list(_bits(live ^ sum(blocks))), key=_key)

def _local(rows, functionals, block):
    checks, extra, span = [], [], {}
    for row in sorted(_pool({row & block for row in rows} - {0}), key=_key):
        if _insert(span, row):
            checks.append(row)
        elif row.bit_count() <= 6:
            extra.append(row)
    checks = sorted(checks + extra[:len(checks)], key=_key)
    short = checks[:64]
    candidates = set()
    for row in {mask & block for mask in functionals} - {0}:
        for check in short:
            if row.bit_count() <= 1:
                break
            shorter = row ^ check
            if shorter.bit_count() < row.bit_count():
                row = shorter
        candidates.add(row)
    return checks, [row for row in sorted(candidates, key=_key) if _insert(span, row)]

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
                clause = [-lit if assignment >> i & 1 else lit
                          for i, lit in enumerate(lits)]
                self.clauses.append(prefix + clause)

    def small_upper(self, terms, bound):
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

    def weight_bound(self, terms, bound):
        remaining = sum(weight for _, weight in terms)
        if bound >= remaining:
            return
        if len(terms) <= 5:
            self.small_upper(terms, bound)
            return
        if remaining - bound <= min(weight for _, weight in terms):
            self.clauses.append([-lit for lit, _ in terms])
            return
        if bound and 2 * bound <= remaining:
            self.totalizer(terms, bound, True)
            return
        # Each state requires the remaining weighted sum to fit its budget.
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

def _branch(cnf, full, bound, own, checking, own_pool, check_pool, active):
    groups = _classes(full, own, checking, bound)
    owners = {bit: rep for rep, group in groups.items() for bit in _bits(group)}
    rows = {_project(row, owners) for row in check_pool} - {0}
    basis = _basis(rows)
    rows.update(basis.values())
    functionals = _functionals(full, own, owners)
    blocks = []
    # The reduced check basis splits by component, so each row can be
    # restricted to a component. A minimum logical uses one component.
    for block in _components(sum(groups), basis.values()):
        checks, tests = _local(rows, functionals, block)
        if tests:
            blocks.append((block, checks, tests))
    if not blocks:
        zeros = [cnf.fresh() for _ in _bits(full)]
        cnf.clauses.extend([-lit] for lit in zeros)
        cnf.clauses.append([-active] + zeros)
        return []

    variables, physical, mapping, leaders = {}, {}, [], []
    def lits(row):
        return [variables[bit] for bit in _bits(row)]

    for block, checks, tests in blocks:
        for bit in _bits(block):
            var, positions = cnf.fresh(), list(_bits(groups[bit]))
            variables[bit] = var
            physical.update((q, var) for q in positions)
            mapping.append((var, [q.bit_length() - 1 for q in positions]))
        terms = [(variables[bit], groups[bit].bit_count()) for bit in _bits(block)]
        leader = active
        if len(blocks) > 1:
            leader = terms[0][0] if len(terms) == 1 else cnf.fresh()
            leaders.append(leader)
            cnf.clauses.append([-leader, active])
            if len(terms) == 1:
                continue
        cnf.clauses.extend([-lit, leader] for lit, _ in terms)
        cnf.weight_bound(terms, bound)
        for row in checks:
            cnf.parity(lits(row), 0)
        if len(tests) == 1:
            cnf.parity(lits(tests[0]), 1, -leader)
        else:
            cnf.clauses.append([-leader] + [cnf.xor(lits(row)) for row in tests])
            if any(row.bit_count() > 1 for row in tests):
                cover = sorted({lit for row in tests for lit in lits(row)})
                cnf.clauses.append([-leader] + cover)
    if leaders:
        cnf.clauses.append([-active] + leaders)
        cnf.weight_bound([(lit, 1) for lit in leaders], 1)

    limit, present = min(8, 2 * bound), sum(physical)
    cuts = [row for row in sorted(_pool(own_pool), key=_key)
            if 3 <= row.bit_count() <= limit
            and (row & present).bit_count() >= row.bit_count() // 2]
    for row in cuts[:3 * len(own)]:
        counts = Counter(physical[q] for q in _bits(row) if q in physical)
        first, size = row & -row, row.bit_count()
        # On a weight tie, flipping the first set coordinate improves lex order.
        if size % 2 == 0 and first in physical:
            counts[physical[first]] += 1
        if sum(counts.values()) > size // 2:
            cnf.small_upper(list(counts.items()), size // 2)
    return mapping

def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = instance["n"]
    bound = min(n, instance["max_weight"])
    meta = {"X": [], "Z": []}
    if n <= 0 or instance["k"] <= 0 or bound < 0:
        return 1, [[1], [-1]], meta
    x_pool, z_pool = ({sum(1 << q for q in row) for row in instance[key]} - {0}
                      for key in ("HX", "HZ"))
    x, z = _basis(x_pool), _basis(z_pool)
    x_pool.update(x.values())
    z_pool.update(z.values())
    full, cnf = (1 << n) - 1, _CNF()
    meta["X"] = _branch(cnf, full, bound, x, z, x_pool, z_pool, 1)
    if x == z:
        cnf.clauses.append([1])
    else:
        meta["Z"] = _branch(cnf, full, bound, z, x, z_pool, x_pool, -1)
    return cnf.nvars, cnf.clauses, meta

def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positive = {lit for lit in model_lits if lit > 0}
    kind = "X" if 1 in positive else "Z"
    support = sorted(q for var, group in meta[kind] if var in positive for q in group)
    return {"type": kind, "support": support}
