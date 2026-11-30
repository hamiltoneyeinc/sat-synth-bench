"""Independent mathematical witness verifiers for eight combinatorial families."""

from __future__ import annotations


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _integer(value, name):
    _require(type(value) is int, f"{name} must be an integer")
    return value


def _array(value, name, length=None):
    _require(isinstance(value, list), f"{name} must be a list")
    if length is not None:
        _require(len(value) == length, f"{name} must contain {length} entries")
    return value


def _integers(value, name, length=None):
    entries = _array(value, name, length)
    _require(all(type(entry) is int for entry in entries),
             f"{name} must contain only integers")
    return entries


def _bounded(value, name, length, lower, upper):
    entries = _integers(value, name, length)
    _require(all(lower <= entry < upper for entry in entries),
             f"{name} contains an out-of-range integer")
    return entries


def _index_pairs(value, name, size):
    for pair in _array(value, name):
        yield _bounded(pair, f"{name} entry", 2, 0, size)


def _row_mask(value, width, name, *, binary):
    row = _integers(value, name, width)
    if binary:
        _require(all(entry in (0, 1) for entry in row),
                 f"{name} must contain only 0 and 1")
    return sum((entry & 1) << column for column, entry in enumerate(row))


def _list_coloring(instance, witness):
    n = _integer(instance["n"], "n")
    _integer(instance["palette"], "palette")
    coloring = _integers(witness["coloring"], "coloring", n)
    lists = _array(instance["lists"], "lists", n)
    for color, allowed in zip(coloring, lists):
        _require(color in _integers(allowed, "allowed colors"),
                 "a vertex color is absent from its list")
    for u, v in _index_pairs(instance["edges"], "edges", n):
        _require(coloring[u] != coloring[v], "an edge has equal endpoint colors")


def _additive_comb(instance, witness):
    size = _integer(instance["N"], "N")
    k = _integer(instance["k"], "k")
    coloring = _bounded(witness["coloring"], "coloring", size, 0, k)
    positions_by_color = {}
    for position, color in enumerate(coloring, start=1):
        positions_by_color.setdefault(color, set()).add(position)

    for rule in _array(instance["rules"], "rules"):
        _require(isinstance(rule, dict), "each rule must be a dictionary")
        color = _integer(rule["color"], "rule color")
        a, b, c = _integers(rule["eq"], "rule equation", 3)
        ap_len = _integer(rule["ap_len"], "ap_len")
        distinct = rule["distinct"]
        _require(type(distinct) is bool, "distinct must be a boolean")
        positions = positions_by_color.get(color)
        if not positions:
            continue

        if a > 0 and b > 0 and c > 0:
            for x in positions:
                for y in positions:
                    z, remainder = divmod(a * x + b * y, c)
                    if remainder != 0 or z not in positions:
                        continue
                    if distinct and (x == y or x == z or y == z):
                        continue
                    raise ValueError("a rule equation has a monochromatic solution")

        if 3 <= ap_len <= len(positions):
            for start in positions:
                max_step = (size - start) // (ap_len - 1)
                for step in range(1, max_step + 1):
                    if all(start + offset * step in positions
                           for offset in range(1, ap_len)):
                        raise ValueError("a rule forbids a monochromatic progression")


def _gf2_remainder(vector, basis):
    while vector:
        pivot = vector.bit_length() - 1
        row = basis.get(pivot)
        if row is None:
            break
        vector ^= row
    return vector


def _synth_css_dist(instance, witness):
    n = _integer(instance["n"], "n")
    k = _integer(instance["k"], "k")
    max_weight = _integer(instance["max_weight"], "max_weight")
    _require(n >= 1 and k >= 1 and max_weight >= 1, "n, k, and max_weight must be positive integers")

    def parse_support(value, name):
        items = _bounded(value, name, None, 0, n)
        _require(len(set(items)) == len(items), f"{name} contains duplicate indices")
        return set(items)

    witness_type = witness["type"]
    _require(witness_type in ("X", "Z"), "type must be X or Z")
    support = parse_support(witness["support"], "support")
    _require(1 <= len(support) <= max_weight, "support weight is out of range")

    matrices = {}
    for name in ("HX", "HZ"):
        matrices[name] = [parse_support(row, name) for row in _array(instance[name], name)]

    same_name, opposite_name = ("HX", "HZ") if witness_type == "X" else ("HZ", "HX")
    _require(not any(len(support & row) % 2 for row in matrices[opposite_name]),
             "Witness anticommutes with an opposite-type stabilizer.")

    basis: dict[int, set[int]] = {}

    def reduce_row(row: set[int]) -> tuple[set[int], int | None]:
        cur = set(row)
        while cur:
            pivot = max(cur)
            if pivot not in basis:
                return cur, pivot
            cur ^= basis[pivot]
        return cur, None

    for row in matrices[same_name]:
        reduced, pivot = reduce_row(row)
        if pivot is not None:
            basis[pivot] = reduced

    _, pivot = reduce_row(support)
    _require(pivot is not None, "Witness is in the same-type stabilizer rowspace.")


def _clifford_cnot_synth(instance, witness):
    n = _integer(instance["n_qubits"], "n_qubits")
    budget = _integer(instance["budget"], "budget")
    gates = _array(witness["gates"], "gates")
    _require(len(gates) <= budget, "gate count exceeds budget")
    target = [
        _row_mask(row, n, "target row", binary=True)
        for row in _array(instance["target"], "target", n)
    ]
    rows = [1 << index for index in range(n)]
    for control, target_row in _index_pairs(gates, "gates", n):
        _require(control != target_row, "a gate has the same control and target")
        rows[target_row] ^= rows[control]
    _require(rows == target, "gate sequence produces a different matrix")


def _covering_const_wt(instance, witness):
    size = _integer(instance["N"], "N")
    weight = _integer(instance["w"], "w")
    min_distance = _integer(instance["d_min"], "d_min")
    count = _integer(instance["M"], "M")
    _require(size >= 0, "N must be nonnegative")
    words = _array(witness["codewords"], "codewords", count)
    forbidden = [
        (1 << i) | (1 << j)
        for i, j in _index_pairs(instance["forbid_pairs"], "forbid_pairs", size)
    ]
    masks = []
    for word in words:
        mask = _row_mask(word, size, "codeword", binary=True)
        _require(bin(mask).count("1") == weight, "a codeword has the wrong weight")
        _require(all((mask & pair) != pair for pair in forbidden),
                 "a codeword contains a forbidden pair")
        for previous in masks:
            _require(bin(mask ^ previous).count("1") >= min_distance,
                     "two codewords are closer than d_min")
        masks.append(mask)


def _l21_labeling(instance, witness):
    n = _integer(instance["n"], "n")
    span = _integer(instance["span"], "span")
    labels = _bounded(witness["labeling"], "labeling", n, 0, span + 1)
    neighbors = [set() for _ in range(n)]
    for u, v in _index_pairs(instance["edges"], "edges", n):
        if u == v:
            continue  # The shortest distance from a vertex to itself is zero.
        _require(abs(labels[u] - labels[v]) >= 2,
                 "adjacent vertices have labels less than two apart")
        neighbors[u].add(v)
        neighbors[v].add(u)

    # Distinct neighbors of a vertex are either adjacent or at distance two.
    for adjacent in neighbors:
        _require(len({labels[v] for v in adjacent}) == len(adjacent),
                 "vertices at distance two have equal labels")


def _dev_tri_pack(instance, witness):
    _integer(instance["radius"], "radius")
    k = _integer(instance["k"], "k")
    points = _array(instance["points"], "points")
    coloring = _bounded(witness["coloring"], "coloring", len(points), 1, k + 1)
    points_by_color = {}
    for point, color in zip(points, coloring):
        x, y = _integers(point, "point", 2)
        same_color = points_by_color.setdefault(color, [])
        threshold = max(1, color - 1)
        for previous_x, previous_y in same_color:
            dx = x - previous_x
            dy = y - previous_y
            _require(max(abs(dx), abs(dy), abs(dx + dy)) > threshold,
                     "two same-color points are within their color threshold")
        same_color.append((x, y))


def _dev_graph_kcolor(instance, witness):
    n = _integer(instance["n"], "n")
    k = _integer(instance["k"], "k")
    coloring = _bounded(witness["coloring"], "coloring", n, 0, k)
    for u, v in _index_pairs(instance["edges"], "edges", n):
        _require(coloring[u] != coloring[v], "an edge has equal endpoint colors")


_VERIFIERS = {
    "list_coloring": _list_coloring,
    "additive_comb": _additive_comb,
    "synth_css_dist": _synth_css_dist,
    "clifford_cnot_synth": _clifford_cnot_synth,
    "covering_const_wt": _covering_const_wt,
    "l21_labeling": _l21_labeling,
    "dev_tri_pack": _dev_tri_pack,
    "dev_graph_kcolor": _dev_graph_kcolor,
}


def verify_witness_v2(instance: dict, witness: dict) -> tuple[bool, str]:
    """Return whether the witness is valid and a short diagnostic."""
    try:
        _require(isinstance(instance, dict), "instance must be a dictionary")
        _require(isinstance(witness, dict), "witness must be a dictionary")
        family = instance["family"]
        _require(isinstance(family, str) and family in _VERIFIERS, "unknown family")
        _VERIFIERS[family](instance, witness)
    except KeyError as error:
        return False, f"missing field {error.args[0]!r}"
    except ValueError as error:
        return False, str(error)
    return True, "valid witness"


if __name__ == "__main__":
    cases = [
        ("list_coloring", dict(n=2, edges=[[0, 1]], lists=[[0], [0, 1]], palette=2),
         dict(coloring=[0, 1]), [dict(coloring=[0, 0])]),
        ("additive_comb", dict(N=4, k=2, rules=[
            dict(color=0, eq=[1, 1, 1], ap_len=0, distinct=True),
            dict(color=1, eq=[0, 0, 0], ap_len=3, distinct=False),
        ]), dict(coloring=[0, 1, 1, 0]),
         [dict(coloring=[0, 0, 0, 1]), dict(coloring=[1, 1, 1, 0])]),
        ("synth_css_dist",
         dict(n=4, HX=[[0, 1], [1, 2]], HZ=[[3]],
              k=1, max_weight=3),
         dict(type="X", support=[0]),
         [dict(type="X", support=[0, 2]), dict(type="X", support=[3])]),
        ("clifford_cnot_synth",
         dict(n_qubits=3, target=[[1, 0, 0], [1, 1, 0], [1, 1, 1]], budget=2),
         dict(gates=[[0, 1], [1, 2]]), [dict(gates=[[1, 2], [0, 1]])]),
        ("covering_const_wt", dict(N=4, w=2, d_min=2, M=2, forbid_pairs=[[0, 1]]),
         dict(codewords=[[1, 0, 1, 0], [0, 1, 0, 1]]),
         [dict(codewords=[[1, 0, 1, 0], [1, 0, 1, 0]]),
          dict(codewords=[[1, 1, 0, 0], [0, 1, 0, 1]])]),
        ("l21_labeling", dict(n=3, edges=[[0, 1], [1, 2]], span=3),
         dict(labeling=[0, 3, 1]), [dict(labeling=[0, 3, 0])]),
        ("dev_tri_pack", dict(radius=2, k=3, points=[[0, 0], [1, 0], [1, 1]]),
         dict(coloring=[2, 3, 2]), [dict(coloring=[3, 2, 3])]),
        ("dev_graph_kcolor", dict(n=2, k=2, edges=[[0, 1]]),
         dict(coloring=[0, 1]), [dict(coloring=[0, 0]), dict(coloring=[False, 1])]),
    ]
    for family, fields, valid, invalid in cases:
        instance = dict(fields, family=family)
        accepted, reason = verify_witness_v2(instance, valid)
        assert accepted, (family, reason)
        for candidate in invalid:
            accepted, reason = verify_witness_v2(instance, candidate)
            assert not accepted, (family, candidate, reason)
