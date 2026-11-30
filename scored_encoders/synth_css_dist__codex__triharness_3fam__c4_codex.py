"""SAT encoder for bounded CSS minimum distance.

On commuting vectors, the dual tests span all stabilizer-membership
tests modulo the commutation checks. The symmetry clauses preserve the
lexicographically least vector among minimum-weight logicals of each type.
"""

from collections import Counter
from itertools import combinations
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
    basis, reduced = {}, {}
    for row in sorted(rows, key=_order):
        _insert(basis, row)
    for pivot in sorted(basis, reverse=True):
        row = basis[pivot]
        for other, check in reduced.items():
            if row & other:
                row ^= check
        reduced[pivot] = row
    return reduced


def _classes(basis, qubits):
    groups = {}
    for bit in qubits:
        groups.setdefault(basis.get(bit, 0) ^ bit, []).append(bit)
    return groups


def _pool(rows, basis, width):
    seeds = sorted(rows | set(basis.values()), key=_order)
    extra = set()
    for a, b in combinations(seeds[:80], 2):
        row = a ^ b
        if _weight(row) <= min(width, _weight(b)):
            extra.add(row)
    extra.difference_update(seeds)
    return sorted(set(seeds) | set(sorted(extra, key=_order)[:len(seeds)]), key=_order)


def _shorten(row, checks):
    size = _weight(row)
    for check in checks:
        candidate = row ^ check
        weight = _weight(candidate)
        if weight < size:
            row, size = candidate, weight
    return row


def _prepare(qubits, opposite, stabilizers, budget):
    # Equal remainders give weight-two stabilizers. A zero gives a unit.
    groups = _classes(stabilizers, qubits)
    fixed = sum(groups.pop(0, ())) | sum(q for g in groups.values() for q in g[:-1])
    raw = {row & ~fixed for row in opposite} - {0}
    reduced = _rref(raw)
    groups = _classes(reduced, [q for q in qubits if not q & fixed])
    forced = sum(groups.pop(0, ()))
    fixed |= forced
    raw = {row & ~forced for row in raw} - {0}
    reduced = {p: row for p, row in reduced.items() if row != p}
    raw.update(a ^ b for group in groups.values() for a, b in zip(group, group[1:]))

    checks, span = [], {}
    for row in _pool(raw, reduced, 8):
        if _insert(span, row) or (_weight(row) <= 4 and len(checks) < 2 * len(reduced) + 16):
            checks.append(row)

    # Project the free-column basis of the stabilizer orthogonal complement.
    forms = {q: q & ~fixed for q in qubits if q not in stabilizers}
    for pivot, row in stabilizers.items():
        if not pivot & fixed:
            for bit in _bits(row ^ pivot):
                forms[bit] |= pivot
    candidates = set()
    for form in sorted(set(forms.values()) - {0}, key=_order):
        remainder = form
        for pivot, row in reduced.items():
            if remainder & pivot:
                remainder ^= row
        if remainder:
            candidates.add(_shorten(min(form, remainder, key=_order), checks[:64]))
    tests = [row for row in _pool(candidates, {}, 12) if _insert(span, row)]
    # Equal coordinate forms must all be selected together.
    fixed |= sum(q for group in groups.values() if len(group) > budget for q in group)
    return fixed, checks, tests


def _disjoint(row, checks, limit):
    reps = [row]
    while len(reps) < limit:
        pivots, free = {}, []
        for check in checks:
            while check & row:
                overlap = check & row
                pivot = overlap & -overlap
                if pivot not in pivots:
                    pivots[pivot] = check
                    break
                check ^= pivots[pivot]
            else:
                if check:
                    free.append(check)
        candidate = row
        for pivot in sorted(pivots):
            if candidate & pivot:
                candidate ^= pivots[pivot]
        if not candidate or candidate & row:
            break
        row = _shorten(candidate, free[:64])
        reps.append(row)
        checks = free
    return reps


class _CNF:
    def __init__(self, nvars):
        self.nvars = nvars
        self.clauses, self.pending = [], []

    def var(self):
        self.nvars += 1
        return self.nvars

    def parity(self, row, guard, output=0):
        terms = [bit.bit_length() for bit in _bits(row)]
        if output:
            terms.append(output)
        self.pending.append((terms, guard))

    def _even(self, terms, guard):
        for mask in range(1 << len(terms)):
            if _weight(mask) & 1:
                self.clauses.append(guard + [
                    -v if mask & (1 << i) else v for i, v in enumerate(terms)
                ])

    def finish_parities(self):
        for _ in range(48):
            counts = Counter(pair for terms, _ in self.pending if 3 <= len(terms) <= 16
                             for pair in combinations(sorted(terms), 2))
            if not counts:
                break
            a, b = min(counts, key=lambda pair: (-counts[pair], pair))
            if counts[a, b] < 2:
                break
            output = self.var()
            self._even([a, b, output], [])
            for terms, _ in self.pending:
                if len(terms) > 2 and a in terms and b in terms:
                    terms.remove(a)
                    terms.remove(b)
                    terms.append(output)
        for terms, guard in self.pending:
            while len(terms) > 4:
                take = 2 if len(terms) == 5 else 3
                output = self.var()
                self._even(terms[:take] + [output], [])
                terms = terms[take:] + [output]
            self._even(terms, guard)

    def bound(self, lits, maximum, guard):
        size = len(lits)
        if maximum >= size:
            return
        if maximum in (0, size - 1) or (size <= 12 and comb(size, maximum + 1) <= 24):
            self.clauses.extend(guard + [-v for v in group]
                                for group in combinations(lits, maximum + 1))
            return

        # Use the shorter of an upper bound on ones and a lower bound on zeros.
        lower = size - maximum < maximum + 1
        if lower:
            lits = [-v for v in lits]
        split = size - maximum - 1 if lower else maximum + 1
        cap = split + 1 if lower else split - 1

        def tree(lo, hi, root=False):
            if hi - lo == 1:
                return [lits[lo]]
            mid = (lo + hi) // 2
            left, right = tree(lo, mid), tree(mid, hi)
            out = [] if root else [self.var() for _ in range(min(cap, hi - lo))]
            if lower:
                top = split if root else len(out) - 1
                for i in range(min(len(left), top) + 1):
                    start = top - i if root else 0
                    for j in range(start, min(len(right), top - i) + 1):
                        head = guard if root else [-out[i + j]]
                        self.clauses.append(head + left[i:i + 1] + right[j:j + 1])
            else:
                for i in range(min(len(left), split) + 1):
                    start = split - i if root else max(0, 1 - i)
                    for j in range(start, min(len(right), split - i) + 1):
                        head = guard if i + j == split else [out[i + j - 1]]
                        a = [-left[i - 1]] if i else []
                        b = [-right[j - 1]] if j else []
                        self.clauses.append(head + a + b)
            self.clauses.extend([-b, a] for a, b in zip(out, out[1:]))
            return out

        tree(0, size, True)


def _leaders(cnf, rows, stabilizers, fixed, budget, guard):
    width = min(14, 2 * budget)
    for row in _pool(rows, stabilizers, width):
        size = _weight(row)
        if size > width:
            break
        if size <= 2:
            continue
        first = row & -row
        active = [q.bit_length() for q in _bits(row & ~fixed)]
        half = size // 2
        if size % 2 == 0 and not first & fixed:
            cnf.bound(active[1:], half - 2, guard + [-active[0]])
            active = active[1:]
        if budget > half:
            cnf.bound(active, half, guard)


def _logical(cnf, tests, checks, fixed, qubits, budget, guard):
    signals = []
    for i, row in enumerate(tests):
        signal = row.bit_length()
        if row & (row - 1):
            signal = cnf.var()
            cnf.parity(row, [], signal)
        signals.append(signal)
        if i >= 24:
            continue
        # An odd test must hit every disjoint representative of its class.
        reps = _disjoint(row, checks, min(budget + 1, 24))
        gate = guard + [-signal]
        slack = budget - len(reps)
        if slack < 0:
            cnf.clauses.append(gate)
            continue
        tight = 2 <= len(reps) and slack <= 1
        for rep in reps:
            hits = [q.bit_length() for q in _bits(rep & ~fixed)]
            if signal not in hits:
                cnf.clauses.append(gate + hits)
            if tight:
                cnf.bound(hits, slack + 1, gate)
        if tight:
            used = fixed | sum(reps)
            cnf.bound([q.bit_length() for q in qubits if not q & used], slack, gate)
    cnf.clauses.append(guard + signals)


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = instance["n"]
    budget = min(n, instance["max_weight"])
    if n <= 0 or instance["k"] <= 0 or budget < 0:
        return 1, [[1], [-1]], {"selector": 0}

    hx, hz = ({sum(1 << q for q in row) for row in instance[key]} - {0}
              for key in ("HX", "HZ"))
    bx, bz = _rref(hx), _rref(hz)
    if len(bx) + len(bz) >= n:
        return 1, [[1], [-1]], {"selector": 0}

    qubits = [1 << q for q in range(n)]
    selector = n + 1 if bx != bz else 0
    sides = [(hz, hx, bx), (hx, hz, bz)] if selector else [(hz, hx, bx)]
    plans = [_prepare(qubits, opposite, basis, budget) for opposite, _, basis in sides]
    common_fixed = plans[0][0] & plans[-1][0]
    common_checks = set(plans[0][1]).intersection(plans[-1][1])
    cnf = _CNF(selector or n)
    cnf.clauses.extend([-q.bit_length()] for q in _bits(common_fixed))
    cnf.bound([q.bit_length() for q in qubits if not q & common_fixed], budget, [])
    for row in sorted(common_checks, key=_order):
        cnf.parity(row, [])

    guards = ([-selector], [selector]) if selector else ([],)
    for (_, own, basis), (fixed, checks, tests), guard in zip(sides, plans, guards):
        cnf.clauses.extend(guard + [-q.bit_length()] for q in _bits(fixed & ~common_fixed))
        for row in checks:
            if row not in common_checks:
                cnf.parity(row, guard)
        _logical(cnf, tests, checks, fixed, qubits, budget, guard)
        _leaders(cnf, own, basis, fixed, budget, guard)
    cnf.finish_parities()
    return cnf.nvars, cnf.clauses, {"selector": selector}


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positive = {lit for lit in model_lits if lit > 0}
    selector = meta["selector"]
    return {
        "type": "Z" if selector and selector not in positive else "X",
        "support": [q for q in range(instance["n"]) if q + 1 in positive],
    }
