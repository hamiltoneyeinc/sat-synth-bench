"""Sound, high-propagation SAT encoder for clifford_cnot_synth."""

from itertools import permutations


class _CNF:
    def __init__(self):
        self.nvars = 1
        self.clauses = [[1]]

    def var(self):
        self.nvars += 1
        return self.nvars

    def add(self, *lits):
        clause = []
        seen = set()
        for lit in lits:
            if lit == 1 or -lit in seen:
                return
            if lit != -1 and lit not in seen:
                seen.add(lit)
                clause.append(lit)
        self.clauses.append(clause or [-1])

    def either(self, a, b):
        if a == -1:
            return b
        if b == -1:
            return a
        out = self.var()
        self.add(-a, out)
        self.add(-b, out)
        self.add(a, b, -out)
        return out

    def choice(self, bits, active):
        """Select exactly one bit when active and return suffix disjunctions."""
        n = len(bits)
        suffix = [-1] * (n + 1)
        for i in range(n - 1, 0, -1):
            self.add(-bits[i], -suffix[i + 1])
            suffix[i] = self.either(bits[i], suffix[i + 1])
        if n == 1:
            self.add(-active, bits[0])
            self.add(active, -bits[0])
            suffix[0] = active
        elif n > 1:
            self.add(-bits[0], -suffix[1])
            self.add(-bits[0], active)
            self.add(-suffix[1], active)
            self.add(bits[0], suffix[1], -active)
            suffix[0] = active
        return suffix


def _at_most(cnf, lits, limit):
    if limit < 0:
        cnf.add(-1)
        return
    if not lits or limit >= len(lits):
        return
    counts = [1]
    for i, lit in enumerate(lits):
        if len(counts) > limit:
            cnf.add(-lit, -counts[limit])
        if i + 1 == len(lits):
            break
        updated = [1]
        for j in range(1, min(limit, i + 1) + 1):
            out = cnf.var()
            if j < len(counts):
                cnf.add(-counts[j], out)
            cnf.add(-lit, -counts[j - 1], out)
            updated.append(out)
        counts = updated


def _inverse_transpose(target):
    n = len(target)
    rows = [
        (1 << (n + i)) | sum((bit & 1) << j for j, bit in enumerate(row))
        for i, row in enumerate(target)
    ]
    upper = 0
    for col in range(n):
        mask = 1 << col
        if not (rows[col] & mask):
            pivot = next((r for r in range(col + 1, n) if rows[r] & mask), -1)
            if pivot == -1:
                return None, 0
            rows[col] ^= rows[pivot]
            upper += 1
        for r in range(n):
            if r != col and (rows[r] & mask):
                rows[r] ^= rows[col]
                upper += 1
    return [[(row >> (n + col)) & 1 for row in rows] for col in range(n)], upper


def _lower_bound(mat, dual_mat, start):
    n = len(mat)
    need_r = [r for r in range(n) if mat[r] != start[r]]
    lb_r = len(need_r)
    if lb_r and (
        not any(mat[r][r] and sum(mat[r]) == 2 for r in need_r)
        or not any(
            dual_mat[r][r] and sum(dual_mat[i][r] for i in range(n)) == 2
            for r in need_r
        )
    ):
        lb_r += 1
    need_c = [c for c in range(n) if dual_mat[c] != start[c]]
    lb_c = len(need_c)
    if lb_c and (
        not any(dual_mat[c][c] and sum(dual_mat[c]) == 2 for c in need_c)
        or not any(
            mat[c][c] and sum(mat[i][c] for i in range(n)) == 2 for c in need_c
        )
    ):
        lb_c += 1
    return max(lb_r, lb_c)


def _prefix_hits(cnf, writes):
    prefix = [[-1] * len(writes[0])]
    for write in writes:
        prefix.append([cnf.either(a, b) for a, b in zip(prefix[-1], write)])
    return prefix


def _suffix_hits(cnf, writes):
    steps = len(writes)
    suffix = [None] * (steps + 1)
    suffix[steps] = [-1] * len(writes[0])
    for t in range(steps - 1, 0, -1):
        suffix[t] = [cnf.either(a, b) for a, b in zip(writes[t], suffix[t + 1])]
    return suffix


def _anchors(cnf, states, start, goal, writes, prefix, suffix, other_prefix, active):
    steps = len(writes)
    n = len(start)
    required = [a != b for a, b in zip(start, goal)]
    for r, needed in enumerate(required):
        if needed:
            cnf.add(prefix[-1][r])
        else:
            for t, write in enumerate(writes):
                cnf.add(-write[r], prefix[t][r], suffix[t + 1][r])

    for t in range(1, steps):
        for r, row in enumerate(states[t]):
            before, after = prefix[t][r], suffix[t][r]
            if required[r]:
                cnf.add(before, after)
            for bit, initial, final in zip(row, start[r], goal[r]):
                if t >= 2:
                    cnf.add(before, bit if initial else -bit)
                cnf.add(after, bit if final else -bit)
        if t >= 2:
            for c in range(n):
                hit = other_prefix[t][c]
                for r in range(n):
                    bit = states[t][r][c]
                    cnf.add(hit, bit if r == c else -bit)
        if 2 <= t < n:
            _at_most(cnf, prefix[t], t)
        if 2 <= steps - t < n:
            _at_most(cnf, suffix[t], steps - t)

    count = sum(required)
    if count > steps:
        _at_most(cnf, [h for h, req in zip(prefix[-1], required) if req], steps)
        return
    if count:
        cnf.add(active[count - 1])

    slack = steps - count
    optional = [h for h, req in zip(prefix[-1], required) if not req]
    if slack < 2 * len(optional):
        _at_most(cnf, optional, slack // 2)

    if slack < count:
        for previous in (prefix[:-1], suffix[1:]):
            if slack == 0:
                for enabled, write, seen in zip(active, writes, previous):
                    cnf.add(enabled)
                    for r, hit in enumerate(write):
                        cnf.add(-hit, -seen[r] if required[r] else -1)
            else:
                penalties = []
                for enabled, write, seen in zip(active, writes, previous):
                    penalty = cnf.var()
                    penalties.append(penalty)
                    cnf.add(enabled, penalty)
                    for r, hit in enumerate(write):
                        cnf.add(-hit, -seen[r] if required[r] else -1, penalty)
                _at_most(cnf, penalties, slack)


def _frame(cnf, start, goal, reads, writes, gates0, dual, active):
    n = len(start)
    steps = len(active)
    layer1 = [
        [1 if r == c else gates0[(c, r) if dual else (r, c)] for c in range(n)]
        for r in range(n)
    ]
    if steps == 1:
        for r in range(n):
            for c in range(n):
                cnf.add(layer1[r][c] if goal[r][c] else -layer1[r][c])
        return [None, layer1]

    states = [None, layer1]
    for _ in range(2, steps):
        states.append([[cnf.var() for _ in range(n)] for _ in range(n)])
    states.append([[1 if bit else -1 for bit in row] for row in goal])

    for t in range(1, steps):
        before, after = states[t], states[t + 1]
        read, write, enabled = reads[t], writes[t], active[t]
        source = [cnf.var() for _ in range(n)]
        cnf.add(-enabled, *source)
        for s in source:
            cnf.add(-s, enabled)
        for r, (old, new) in enumerate(zip(before, after)):
            rd, wr = read[r], write[r]
            for a, b, s in zip(old, new, source):
                cnf.add(-rd, -s, a)
                cnf.add(-rd, s, -a)
                cnf.add(-rd, -s, b)
                cnf.add(-rd, s, -b)
                cnf.add(wr, -a, b)
                cnf.add(wr, a, -b)
                cnf.add(s, -a, b)
                cnf.add(s, a, -b)
                cnf.add(-wr, -s, a, b)
                cnf.add(-wr, -s, -a, -b)
        if t + 1 < steps:
            for r in range(n):
                cnf.add(*after[r])
            for c in range(n):
                cnf.add(*(after[r][c] for r in range(n)))
    return states


def _symmetry(cnf, gates, control, target, control_ge, target_ge):
    steps = len(gates)
    n = len(control[0])
    blocked_in = [{} for _ in range(steps)]
    for gate in gates[0]:
        r, c = gate
        reverse = (c, r)
        forbidden = seen = blocked = -1
        for t, choice in enumerate(gates):
            blocked_in[t][gate] = blocked
            selected = choice[gate]
            cnf.add(-forbidden, -selected)
            cnf.add(-blocked, -selected)
            if t + 2 < steps:
                middle = gates[t + 1][reverse] if gate < reverse else -1
                cnf.add(-selected, -gates[t + 2][gate], middle)
            if t + 1 == steps:
                break
            into_c, out_r = target[t][c], control[t][r]
            f, s, b = cnf.var(), cnf.var(), cnf.var()
            cnf.add(-forbidden, into_c, out_r, f)
            cnf.add(-target_ge[t][r + 1], into_c, out_r, f)
            cnf.add(-target[t][r], -control_ge[t][c] if c else -1, f)
            cnf.add(-selected, s)
            cnf.add(-seen, into_c, out_r, s)
            cnf.add(-blocked, into_c, out_r, b)
            cnf.add(-seen, -into_c, choice[reverse], b)
            cnf.add(-seen, -out_r, choice[reverse], b)
            forbidden, seen, blocked = f, s, b

    if steps >= 4:
        for gate in gates[0]:
            reverse = (gate[1], gate[0])
            if gate > reverse:
                for t in range(steps - 3):
                    cnf.add(-gates[t][gate], -gates[t + 1][reverse], blocked_in[t + 2][gate])

    if steps >= 3 and n >= 3:
        if n <= 10:
            for i, j, k in permutations(range(n), 3):
                a, b, shortcut = (j, i), (k, j), (k, i)
                for x, y in ((a, b), (b, a)):
                    if shortcut < x:
                        first, second, third = shortcut, x, y
                    elif shortcut < y:
                        first, second, third = x, shortcut, y
                    else:
                        first, second, third = x, y, shortcut
                    for t in range(steps - 2):
                        cnf.add(-gates[t][first], -gates[t + 1][second], blocked_in[t + 2][third])
        else:
            eq_cache = {}

            def eq(kind, p, q):
                v = eq_cache.get((kind, p, q))
                if v is None:
                    v = cnf.var()
                    eq_cache[(kind, p, q)] = v
                    a_vec = control[p] if kind[0] == "c" else target[p]
                    b_vec = control[q] if kind[1] == "c" else target[q]
                    for qbit in range(n):
                        cnf.add(-a_vec[qbit], -b_vec[qbit], v)
                return v

            for t in range(steps - 2):
                ec, eg = eq("cc", t, t + 2), eq("gg", t, t + 2)
                cnf.add(-eq("gc", t, t + 1), -ec, -eq("gg", t + 1, t + 2))
                cnf.add(-eq("cg", t, t + 1), -eq("cc", t + 1, t + 2), -eg)
                cnf.add(-eq("cc", t, t + 1), -eq("gc", t + 1, t + 2), -eg)
                cnf.add(-eq("gg", t, t + 1), -ec, -eq("cg", t + 1, t + 2))
                cnf.add(-eq("cc", t, t + 1), -eq("gc", t, t + 2), -eq("gg", t + 1, t + 2))
                cnf.add(-eq("gg", t, t + 1), -eq("cc", t + 1, t + 2), -eq("cg", t, t + 2))


def encode(instance: dict) -> tuple[int, list[list[int]], dict]:
    n = int(instance["n_qubits"])
    budget = int(instance["budget"])
    empty = {"steps": []}
    if budget < 0:
        return 1, [[1], [-1]], empty
    if n <= 0:
        return 1, [[1]], empty

    goal = [[int(v) & 1 for v in row] for row in instance["target"]]
    start = [[1 if r == c else 0 for c in range(n)] for r in range(n)]
    if budget == 0:
        clauses = []
        v = 0
        for r in range(n):
            for c in range(n):
                v += 1
                clauses.append([v] if r == c else [-v])
                clauses.append([v] if goal[r][c] else [-v])
        return v, clauses, empty

    dual_goal, upper = _inverse_transpose(goal)
    if dual_goal is None:
        return 1, [[1], [-1]], empty

    steps = min(budget, max(1, upper))
    cnf = _CNF()
    active = [cnf.var() for _ in range(steps)]
    control, target, control_ge, target_ge, gates = [], [], [], [], []
    pairs = [(r, c) for r in range(n) for c in range(n) if r != c]
    for t, enabled in enumerate(active):
        if t:
            cnf.add(-enabled, active[t - 1])
        read = [cnf.var() for _ in range(n)]
        write = [cnf.var() for _ in range(n)]
        control.append(read)
        target.append(write)
        control_ge.append(cnf.choice(read, enabled))
        target_ge.append(cnf.choice(write, enabled))
        for c, r in zip(read, write):
            cnf.add(-c, -r)
        choice = {pair: cnf.var() for pair in pairs}
        for (r, c), gate in choice.items():
            cnf.add(-gate, read[c])
            cnf.add(-gate, write[r])
            cnf.add(-read[c], -write[r], gate)
        gates.append(choice)

    lb = _lower_bound(goal, dual_goal, start)
    if lb > 0:
        cnf.add(active[min(steps, lb) - 1])

    p_states = _frame(cnf, start, goal, control, target, gates[0], False, active)
    d_states = _frame(cnf, start, dual_goal, target, control, gates[0], True, active)
    p_pre, p_suf = _prefix_hits(cnf, target), _suffix_hits(cnf, target)
    d_pre, d_suf = _prefix_hits(cnf, control), _suffix_hits(cnf, control)
    _anchors(cnf, p_states, start, goal, target, p_pre, p_suf, d_pre, active)
    _anchors(cnf, d_states, start, dual_goal, control, d_pre, d_suf, p_pre, active)
    _symmetry(cnf, gates, control, target, control_ge, target_ge)
    meta = {"steps": [[a, c, r] for a, c, r in zip(active, control, target)]}
    return cnf.nvars, cnf.clauses, meta


def decode(model_lits: list[int], instance: dict, meta: dict) -> dict:
    positive = {lit for lit in model_lits if lit > 0}
    gates = []
    for enabled, control, target in meta.get("steps", []):
        if enabled in positive:
            c = next(i for i, var in enumerate(control) if var in positive)
            r = next(i for i, var in enumerate(target) if var in positive)
            gates.append([c, r])
    return {"gates": gates}
