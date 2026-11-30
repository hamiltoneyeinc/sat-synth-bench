"""Exact CNOT synthesis by time-expanded GF(2) row operations."""

from functools import lru_cache
from itertools import combinations, product
from math import comb


@lru_cache(maxsize=3)
def _rewrites(width):
    # Tabulate universal shortlex identities on a fixed alphabet of at most four wires.
    gates = [(c, r) for r in range(width) for c in range(width) if c != r]
    identity = tuple(1 << r for r in range(width))
    commute = [[c != v and u != r for u, v in gates] for c, r in gates]
    seen, triples = set(), set()
    rules = {3: [], 4: []}

    def trace_normal(word):
        for i, p in enumerate(word):
            for q in reversed(word[:i]):
                if not commute[p][q]:
                    break
                if q >= p:
                    return False
        return True

    for length in range(1, 5):
        for word in product(range(len(gates)), repeat=length):
            rows = list(identity)
            for index in word:
                c, r = gates[index]
                rows[r] ^= rows[c]
            matrix = tuple(rows)
            dominated = matrix in seen
            seen.add(matrix)
            if length < 3 or not dominated or not trace_normal(word):
                continue
            if length == 3:
                triples.add(word)
                if word[0] == word[-1]:
                    continue
            elif word[:3] in triples or word[1:] in triples:
                continue
            pattern = tuple(gates[index] for index in word)
            if len({wire for gate in pattern for wire in gate}) == width:
                rules[length].append(pattern)
    return rules


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n, budget, target = instance["n_qubits"], instance["budget"], instance["target"]
    wires = range(n)
    identity = [[int(r == j) for j in wires] for r in wires]
    # Gauss-Jordan uses at most n(n-1) clearings and n-1 pivot additions.
    steps = min(budget, max(0, n * n - 1))
    if steps <= 0:
        if budget >= 0 and all(target[r][j] == identity[r][j] for r in wires for j in wires):
            return 0, [], {}
        return 1, [[1], [-1]], {}

    true, false = 1, -1
    nvars, clauses = 1, [[true]]

    def new():
        nonlocal nvars
        nvars += 1
        return nvars

    def emit(*lits):
        if true not in lits:
            clauses.append([lit for lit in lits if lit != false] or [false])

    def disjoin(lits):
        if len(lits) <= 1:
            return lits[0] if lits else false
        out = new()
        for lit in lits:
            emit(-lit, out)
        emit(-out, *lits)
        return out

    def at_most(lits, k):
        m = len(lits)
        if k >= m:
            return
        if k == 0 or comb(m, k + 1) <= min(40, m * k):
            for subset in combinations(lits, k + 1):
                emit(*(-lit for lit in subset))
            return
        # prev[j] records a lower bound of j+1 on the previous prefix.
        prev = [lits[0]]
        for i in range(1, m):
            lit = lits[i]
            if len(prev) == k:
                emit(-lit, -prev[-1])
            if i == m - 1:
                break
            curr = [new() for _ in range(min(i + 1, k))]
            emit(-lit, curr[0])
            for p, q in zip(prev, curr):
                emit(-p, q)
            for p, q in zip(prev, curr[1:]):
                emit(-lit, -p, q)
            prev = curr

    def choices(enabled):
        xs = [new() for _ in wires]
        suffix = [enabled] + [new() for _ in range(n - 2)] + [xs[-1], false]
        for i in range(n - 1):
            x, rest, out = xs[i], suffix[i + 1], suffix[i]
            emit(-x, -rest)
            emit(-x, out)
            emit(-rest, out)
            emit(-out, x, rest)
        return xs, suffix

    alphabet = [(c, r) for r in wires for c in wires if c != r]
    active = [new() for _ in range(steps)]
    controls, targets, control_ge, target_ge, gates = [], [], [], [], []
    for t, enabled in enumerate(active):
        c, cg = choices(enabled)
        r, rg = choices(enabled)
        controls.append(c)
        targets.append(r)
        control_ge.append(cg)
        target_ge.append(rg)
        for i in wires:
            emit(-c[i], -r[i])
        layer = {(i, j): new() for i, j in alphabet}
        for (i, j), gate in layer.items():
            emit(-gate, c[i])
            emit(-gate, r[j])
            emit(-c[i], -r[j], gate)
        gates.append(layer)
        if t:
            emit(-enabled, active[t - 1])
    meta = {"controls": controls, "targets": targets}

    first = [[true if r == j else gates[0][j, r] for j in wires] for r in wires]
    if steps == 1:
        for r in wires:
            for j in wires:
                emit(first[r][j] if target[r][j] else -first[r][j])
        return nvars, clauses, meta

    def rail(start, end, selectors, destinations, from_right):
        states = [[[true if bit else false for bit in row] for row in start]]
        alias = steps - 1 if from_right else 1
        for t in range(1, steps):
            if t == alias:
                states.append(
                    [[true if r == j else gates[-1][r, j] for j in wires] for r in wires]
                    if from_right else first
                )
            else:
                states.append([[new() for _ in wires] for _ in wires])
        states.append([[true if bit else false for bit in row] for row in end])

        for t, (before, after) in enumerate(zip(states, states[1:])):
            if t == (steps - 1 if from_right else 0):
                continue
            sel, dest, enabled = selectors[t], destinations[t], active[t]
            if t == 0 or t == steps - 1:
                fixed = start if t == 0 else end
                columns = list(zip(*fixed))
                source = [enabled if all(col) else disjoin(
                    [sel[i] for i in wires if col[i]]
                ) for col in columns]
            else:
                source = [new() for _ in wires]
                emit(-enabled, *source)
                for bit in source:
                    emit(enabled, -bit)
                sides = (before, after) if n <= 9 else (before if 2 * t < steps else after,)
                for side in sides:
                    for pick, row in zip(sel, side):
                        for value, bit in zip(row, source):
                            emit(-pick, -value, bit)
                            emit(-pick, value, -bit)
            for r, pick in enumerate(dest):
                for a, b, bit in zip(before[r], after[r], source):
                    emit(pick, -a, b)
                    emit(pick, a, -b)
                    emit(bit, -a, b)
                    emit(bit, a, -b)
                    emit(-pick, -bit, a, b)
                    emit(-pick, -bit, -a, -b)

        for state in states[1:-1]:
            for row in state:
                emit(*row)
            for col in zip(*state):
                emit(*col)
        return states

    matrix = rail(identity, target, controls, targets, False)
    transpose = list(zip(*target))
    # If M is the current matrix, the second rail is (target M^-1)^T.
    dual = n * n * steps <= 200_000
    inverse = rail(transpose, identity, targets, controls, True) if dual else None

    def prefixes(roles):
        covered = [[false] * n, roles[0]]
        for layer in roles[1:]:
            covered.append([disjoin(pair) for pair in zip(covered[-1], layer)])
        return covered

    def coverage(roles, endpoint):
        before = prefixes(roles)
        after = prefixes(roles[::-1])[::-1]
        changed = [any(a != b for a, b in zip(row, base))
                   for row, base in zip(endpoint, identity)]
        required = sum(changed)
        for enabled in active[:required]:
            emit(enabled)
        at_most(before[-1], steps)
        slack = steps - required
        if slack >= 0:
            at_most([lit for lit, needed in zip(before[-1], changed) if not needed], slack // 2)
        for i, needed in enumerate(changed):
            if needed:
                for earlier, later in zip(before, after):
                    emit(earlier[i], later[i])
            else:
                # A single update adds a nonzero row. For controls, use the dual rail.
                for t, layer in enumerate(roles):
                    emit(-layer[i], before[t][i], after[t + 1][i])
        for t in range(2, min(n, steps)):
            at_most(before[t], t)
            at_most(after[steps - t], t)
        return before, after

    pre_r, post_r = coverage(targets, target)
    pre_c, post_c = coverage(controls, transpose)

    def pin(state, endpoint, used, columns=False):
        for r, row in enumerate(state):
            for j, bit in enumerate(row):
                emit(used[j if columns else r], bit if endpoint[r][j] else -bit)

    for t in range(1, steps):
        pin(matrix[t], identity, pre_r[t])
        pin(matrix[t], target, post_r[t])
        pin(matrix[t], identity, pre_c[t], columns=True)
        if dual:
            pin(inverse[t], transpose, pre_c[t])
            pin(inverse[t], identity, post_c[t])
            pin(inverse[t], identity, post_r[t], columns=True)

    # Take the lexicographically first shortest word, ordered by (target, control).
    blocked = {}
    for t, layer in enumerate(gates):
        for gate, flag in blocked.items():
            emit(-flag, -layer[gate])
        if t == steps - 1:
            break
        following = {gate: new() for gate in alphabet}
        for (c, r), flag in following.items():
            conflicts = (targets[t][c], controls[t][r])
            if t:
                emit(-blocked[c, r], *conflicts, flag)
            emit(-target_ge[t][r + 1], *conflicts, flag)
            emit(-targets[t][r], -control_ge[t][c], flag)
        blocked = following

    # Conjugating by a repeated outer gate costs at most two gates unless the
    # middle gate is its reverse. In that case both SWAP words are equivalent.
    for t in range(steps - 2):
        for c, r in alphabet:
            ends = (-gates[t][c, r], -gates[t + 2][c, r])
            if r < c:
                emit(*ends, gates[t + 1][r, c])
            else:
                emit(*ends)

    limit = min(180_000, 100 * n * n * steps)
    for width in range(3, min(4, n) + 1):
        copies = comb(n, width)
        if steps < 3 or copies * (steps - 2) > limit:
            break
        for length, patterns in _rewrites(width).items():
            windows = steps - length + 1
            cost = copies * windows * len(patterns)
            if windows <= 0 or not patterns or cost > limit:
                continue
            limit -= cost
            for labels in combinations(wires, width):
                for pattern in patterns:
                    word = [(labels[c], labels[r]) for c, r in pattern]
                    for t in range(windows):
                        emit(*(-gates[t + i][gate] for i, gate in enumerate(word)))

    # A wire transposition that fixes the target preserves the feasible words.
    for lo, hi in combinations(wires, 2):
        if (target[lo][lo] != target[hi][hi] or target[lo][hi] != target[hi][lo]
                or any(target[lo][j] != target[hi][j] or target[j][lo] != target[j][hi]
                       for j in wires if j != lo and j != hi)):
            continue
        touched = false
        for t, (c, r) in enumerate(zip(controls, targets)):
            emit(touched, -r[hi])
            emit(touched, r[lo], -c[hi])
            if t < steps - 1:
                touched = disjoin((touched, c[lo], c[hi], r[lo], r[hi]))

    return nvars, clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positive = {lit for lit in model_lits if lit > 0}
    gates = []
    for controls, targets in zip(meta.get("controls", ()), meta.get("targets", ())):
        ctrl = next((i for i, lit in enumerate(controls) if lit in positive), None)
        if ctrl is not None:
            dest = next(i for i, lit in enumerate(targets) if lit in positive)
            gates.append([ctrl, dest])
    return {"gates": gates}
