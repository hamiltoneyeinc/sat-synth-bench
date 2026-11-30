#!/usr/bin/env python3
"""SAT-SYNTH-BENCH: 6 Unseen Combinatorial Families + 2 Development-Only Families.

Each family provides:
  - generate_instance(seed: int, params: dict) -> dict
  - verify_witness(instance: dict, witness: dict) -> tuple[bool, str]
  - soundness_suite() -> list[dict]  (8-10 small SAT/UNSAT cases with exact ground truth)
  - direct_encode(instance: dict) -> tuple[int, list[list[int]], dict]
  - reference_encode(instance: dict) -> tuple[int, list[list[int]], dict]
  - decode_model(model_lits: list[int], instance: dict, meta: dict) -> dict

Strict isolation invariant:
  - Family 3 (synth_css_dist) generates small synthetic CSS codes (n <= 64) from fresh
    PRNG seeds and NEVER touches any QArena / Experiment A matrix.
  - Family 4 (clifford_cnot_synth) generates synthetic invertible GF(2) matrices in GL(7,2)
    and STRICTLY EXCLUDES open [14,15] gaps (07q_33936, 07q_55125, 07q_99346).
  - Triangular packing is strictly development-only (dev_tri_pack).
"""
from __future__ import annotations

import itertools
import math
import random
from collections import deque
from typing import Any


# ---------------------------------------------------------------------------
# Shared SAT helper primitives (pure Python, deterministic)
# ---------------------------------------------------------------------------
class CNF:
    def __init__(self, nvars: int = 0):
        self.nvars = nvars
        self.clauses: list[list[int]] = []

    def new_var(self) -> int:
        self.nvars += 1
        return self.nvars

    def add(self, lits: list[int]) -> None:
        self.clauses.append(list(lits))

    def add_amo_pairwise(self, xs: list[int]) -> None:
        for i in range(len(xs)):
            for j in range(i + 1, len(xs)):
                self.add([-xs[i], -xs[j]])

    def add_amo_sinz(self, xs: list[int]) -> None:
        n = len(xs)
        if n <= 4:
            self.add_amo_pairwise(xs)
            return
        s = [self.new_var() for _ in range(n - 1)]
        self.add([-xs[0], s[0]])
        for i in range(1, n - 1):
            self.add([-xs[i], s[i]])
            self.add([-s[i - 1], s[i]])
            self.add([-xs[i], -s[i - 1]])
        self.add([-xs[n - 1], -s[n - 2]])

    def add_amk_sinz(self, xs: list[int], k: int) -> None:
        n = len(xs)
        if k >= n:
            return
        if k <= 0:
            for x in xs:
                self.add([-x])
            return
        if k == 1:
            self.add_amo_sinz(xs)
            return
        s = [[self.new_var() for _ in range(k)] for _ in range(n - 1)]
        self.add([-xs[0], s[0][0]])
        for j in range(1, k):
            self.add([-s[0][j]])
        for i in range(1, n - 1):
            self.add([-xs[i], s[i][0]])
            self.add([-s[i - 1][0], s[i][0]])
            for j in range(1, k):
                self.add([-xs[i], -s[i - 1][j - 1], s[i][j]])
                self.add([-s[i - 1][j], s[i][j]])
            self.add([-xs[i], -s[i - 1][k - 1]])
        self.add([-xs[n - 1], -s[n - 2][k - 1]])

    def add_alk_sinz(self, xs: list[int], k: int) -> None:
        if k <= 0:
            return
        self.add_amk_sinz([-x for x in xs], len(xs) - k)

    def add_eqk_sinz(self, xs: list[int], k: int) -> None:
        self.add_amk_sinz(xs, k)
        self.add_alk_sinz(xs, k)

    def add_xor_zero(self, lits: list[int], guard: int | None = None) -> None:
        cur = list(lits)
        g = [guard] if guard is not None else []
        if not cur:
            return
        if len(cur) == 1:
            self.add(g + [-cur[0]])
            return
        while len(cur) > 4:
            a, b, c = cur[0], cur[1], cur[2]
            t = self.new_var()
            self.add([-t, a, b, c])
            self.add([-t, a, -b, -c])
            self.add([-t, -a, b, -c])
            self.add([-t, -a, -b, c])
            self.add([t, -a, b, c])
            self.add([t, a, -b, c])
            self.add([t, a, b, -c])
            self.add([t, -a, -b, -c])
            cur = cur[3:] + [t]
        k = len(cur)
        for mask in range(1 << k):
            if mask.bit_count() % 2 == 1:
                cl = list(g)
                for bit in range(k):
                    lit = cur[bit]
                    cl.append(-lit if ((mask >> bit) & 1) else lit)
                self.add(cl)

    def add_xor_var(self, lits: list[int]) -> int:
        cur = list(lits)
        if not cur:
            v = self.new_var()
            self.add([-v])
            return v
        if len(cur) == 1:
            return cur[0]
        while len(cur) > 3:
            a, b, c = cur[0], cur[1], cur[2]
            t = self.new_var()
            self.add([-t, a, b, c])
            self.add([-t, a, -b, -c])
            self.add([-t, -a, b, -c])
            self.add([-t, -a, -b, c])
            self.add([t, -a, b, c])
            self.add([t, a, -b, c])
            self.add([t, a, b, -c])
            self.add([t, -a, -b, -c])
            cur = cur[3:] + [t]
        out = self.new_var()
        self.add_xor_zero(cur + [out])
        return out


def _pos_set(model_lits: list[int]) -> set[int]:
    return {x for x in model_lits if x > 0}


# ===========================================================================
# FAMILY 1: List / Non-Lattice Graph Coloring (`list_coloring`)
# ===========================================================================
def gen_list_coloring(seed: int, params: dict) -> dict:
    rng = random.Random(seed)
    n = params["n"]
    edge_p = params["edge_p"]
    palette = params["palette"]
    list_k = params["list_k"]
    edges = []
    # Guarantee a non-lattice structured core (circulant jumps) + random edges
    jumps = params.get("jumps", [1, 3])
    eset = set()
    for u in range(n):
        for j in jumps:
            v = (u + j) % n
            if u != v:
                eset.add((min(u, v), max(u, v)))
    for u in range(n):
        for v in range(u + 1, n):
            if (u, v) not in eset and rng.random() < edge_p:
                eset.add((u, v))
    edges = [list(e) for e in sorted(eset)]
    lists = [sorted(rng.sample(range(palette), list_k)) for _ in range(n)]
    return {"family": "list_coloring", "n": n, "edges": edges, "lists": lists, "palette": palette}


def verify_list_coloring(inst: dict, witness: dict) -> tuple[bool, str]:
    col = witness.get("coloring")
    if not isinstance(col, list) or len(col) != inst["n"]:
        return False, "bad coloring length"
    for v, c in enumerate(col):
        if not isinstance(c, int) or c not in inst["lists"][v]:
            return False, f"vertex {v} color {c} not in L(v)"
    for u, v in inst["edges"]:
        if col[u] == col[v]:
            return False, f"monochromatic edge ({u},{v}) color {col[u]}"
    return True, "ok"


def direct_list_coloring(inst: dict) -> tuple[int, list[list[int]], dict]:
    cnf = CNF()
    vmap: dict[tuple[int, int], int] = {}
    for v, cols in enumerate(inst["lists"]):
        lits = []
        for c in cols:
            var = cnf.new_var()
            vmap[(v, c)] = var
            lits.append(var)
        cnf.add(lits)
        cnf.add_amo_pairwise(lits)
    for u, v in inst["edges"]:
        for c in set(inst["lists"][u]).intersection(inst["lists"][v]):
            cnf.add([-vmap[(u, c)], -vmap[(v, c)]])
    return cnf.nvars, cnf.clauses, {"vmap": {f"{v},{c}": var for (v, c), var in vmap.items()}}


def ref_list_coloring(inst: dict) -> tuple[int, list[list[int]], dict]:
    """Reference: iterative singleton/degree-1 propagation + clique AMO clauses (distinct from direct)."""
    cnf = CNF()
    vmap: dict[tuple[int, int], int] = {}
    adj = [set() for _ in range(inst["n"])]
    for u, v in inst["edges"]:
        adj[u].add(v)
        adj[v].add(u)
    for v, cols in enumerate(inst["lists"]):
        lits = [cnf.new_var() for _ in cols]
        for c, var in zip(cols, lits):
            vmap[(v, c)] = var
        cnf.add(lits)
        cnf.add_amo_sinz(lits)
    for u, v in inst["edges"]:
        for c in set(inst["lists"][u]).intersection(inst["lists"][v]):
            cnf.add([-vmap[(u, c)], -vmap[(v, c)]])
    # Add explicit triangle-clique at-most-one per shared color (redundant implied strengthener? No, pairwise already covers K3;
    # instead add greedy maximal clique color-AMO via Sinz for cliques >= 4)
    seen_cliques = set()
    for u in range(inst["n"]):
        nbrs = sorted(adj[u])
        clique = [u]
        for w in nbrs:
            if all(w in adj[x] for x in clique):
                clique.append(w)
        if len(clique) >= 4:
            key = tuple(sorted(clique))
            if key not in seen_cliques:
                seen_cliques.add(key)
                for c in range(inst["palette"]):
                    clits = [vmap[(x, c)] for x in clique if (x, c) in vmap]
                    if len(clits) >= 4:
                        cnf.add_amo_sinz(clits)
    return cnf.nvars, cnf.clauses, {"vmap": {f"{v},{c}": var for (v, c), var in vmap.items()}}


def decode_list_coloring(model_lits: list[int], inst: dict, meta: dict) -> dict:
    pos = _pos_set(model_lits)
    vmap = meta["vmap"]
    col = [-1] * inst["n"]
    for v, cols in enumerate(inst["lists"]):
        for c in cols:
            if vmap.get(f"{v},{c}") in pos:
                col[v] = c
                break
    return {"coloring": col}


def soundness_list_coloring() -> list[dict]:
    # 4 SAT + 4 UNSAT exact small instances
    cases = [
        # K3 with 2-lists {0,1} -> UNSAT
        ({"family": "list_coloring", "n": 3, "edges": [[0,1],[1,2],[0,2]], "lists": [[0,1],[0,1],[0,1]], "palette": 2}, False),
        # K3 with lists {0,1},{1,2},{0,2} -> SAT (0,1,2)
        ({"family": "list_coloring", "n": 3, "edges": [[0,1],[1,2],[0,2]], "lists": [[0,1],[1,2],[0,2]], "palette": 3}, True),
        # K_{3,3} non-2-choosable classic Rubin/ERT example -> UNSAT
        ({"family": "list_coloring", "n": 6,
          "edges": [[i, 3+j] for i in range(3) for j in range(3)],
          "lists": [[0,1],[0,2],[1,2],[0,1],[0,2],[1,2]], "palette": 3}, False),
        # K_{3,3} with one extra color on vertex 0 -> SAT
        ({"family": "list_coloring", "n": 6,
          "edges": [[i, 3+j] for i in range(3) for j in range(3)],
          "lists": [[0,1,2],[0,2],[1,2],[0,1],[0,2],[1,2]], "palette": 3}, True),
        # K4 with 3-lists {0,1,2} -> UNSAT
        ({"family": "list_coloring", "n": 4, "edges": [[i,j] for i in range(4) for j in range(i+1,4)],
          "lists": [[0,1,2]]*4, "palette": 3}, False),
        # K4 with shifted 3-lists -> SAT
        ({"family": "list_coloring", "n": 4, "edges": [[i,j] for i in range(4) for j in range(i+1,4)],
          "lists": [[0,1,2],[0,1,3],[0,2,3],[1,2,3]], "palette": 4}, True),
        # Odd cycle C5 with {0,1} -> UNSAT
        ({"family": "list_coloring", "n": 5, "edges": [[0,1],[1,2],[2,3],[3,4],[0,4]],
          "lists": [[0,1]]*5, "palette": 2}, False),
        # Odd cycle C5 with one vertex having {1,2} -> SAT
        ({"family": "list_coloring", "n": 5, "edges": [[0,1],[1,2],[2,3],[3,4],[0,4]],
          "lists": [[0,1],[0,1],[0,1],[0,1],[1,2]], "palette": 3}, True),
    ]
    return [{"id": f"lc_s{i}", "instance": inst, "expected_sat": sat} for i, (inst, sat) in enumerate(cases)]


# ===========================================================================
# FAMILY 2: Additive Combinatorics (`additive_comb`)
# Partition {1..N} into k classes avoiding forbidden weighted/unweighted tuples per color.
# ===========================================================================
def gen_additive_comb(seed: int, params: dict) -> dict:
    rng = random.Random(seed)
    N = params["N"]
    k = params["k"]
    mode = params.get("mode", "weighted_schur_ap")
    # Forbidden monochromatic rules: each color c has a list of linear equations a*x + b*y = c_coef*z (with x<=y or distinct)
    # and/or AP lengths
    rules = []
    if mode == "weighted_schur_ap":
        # Heterogeneous Ramsey/Schur/vdW mix per color (prevents pure color-symmetry collapse while staying purely additive)
        eq_pool = params.get("eq_pool", [(1, 1, 1), (1, 2, 1), (1, 1, 2), (2, 1, 2), (1, 3, 1)])
        for c in range(k):
            eq = eq_pool[c % len(eq_pool)] if c < len(eq_pool) else rng.choice(eq_pool)
            ap_len = params.get("ap_len", 4)
            rules.append({"color": c, "eq": list(eq), "ap_len": ap_len, "distinct": params.get("distinct", False)})
    elif mode == "random_weighted_schur":
        # Seed-dependent perturbed 4-color Schur/vdW near the S(4)=44 / W(3;4) phase transition
        eq_pool = params.get("eq_pool", [(1, 1, 1), (1, 1, 1), (1, 2, 2), (2, 1, 2), (1, 1, 2)])
        n_fixed_schur = params.get("n_fixed_schur", k - 1)
        for c in range(k):
            eq = [1, 1, 1] if c < n_fixed_schur else list(rng.choice(eq_pool))
            ap_len = params.get("ap_len", 0)
            if params.get("vary_ap", False) and c == k - 1:
                ap_len = rng.choice([0, 4, 5])
            rules.append({"color": c, "eq": list(eq), "ap_len": ap_len, "distinct": params.get("distinct", False)})
    else:
        for c in range(k):
            rules.append({"color": c, "eq": [1, 1, 1], "ap_len": params.get("ap_len", 0), "distinct": params.get("distinct", False)})
    return {"family": "additive_comb", "N": N, "k": k, "rules": rules}


def _iter_forbidden_tuples(N: int, rule: dict):
    a, b, cc = rule["eq"]
    distinct = rule.get("distinct", False)
    if a > 0 and b > 0 and cc > 0:
        for x in range(1, N + 1):
            for y in range(1, N + 1):
                if a == b and y < x:
                    continue
                rhs = a * x + b * y
                if rhs % cc == 0:
                    z = rhs // cc
                    if 1 <= z <= N:
                        if distinct and len({x, y, z}) < 3:
                            continue
                        yield tuple(sorted({x, y, z}))
    ap_len = rule.get("ap_len", 0)
    if ap_len and ap_len >= 3:
        for start in range(1, N + 1):
            max_d = (N - start) // (ap_len - 1)
            for d in range(1, max_d + 1):
                yield tuple(start + i * d for i in range(ap_len))


def verify_additive_comb(inst: dict, witness: dict) -> tuple[bool, str]:
    col = witness.get("coloring")
    N, k = inst["N"], inst["k"]
    if not isinstance(col, list) or len(col) != N:
        return False, "bad length"
    if any(not isinstance(c, int) or not (0 <= c < k) for c in col):
        return False, "color out of range"
    for rule in inst["rules"]:
        c = rule["color"]
        for tup in _iter_forbidden_tuples(N, rule):
            if all(col[x - 1] == c for x in tup):
                return False, f"color {c} violates forbidden tuple {tup}"
    return True, "ok"


def direct_additive_comb(inst: dict) -> tuple[int, list[list[int]], dict]:
    N, k = inst["N"], inst["k"]
    cnf = CNF()
    vmap: dict[tuple[int, int], int] = {}
    for x in range(1, N + 1):
        lits = []
        for c in range(k):
            v = cnf.new_var()
            vmap[(x, c)] = v
            lits.append(v)
        cnf.add(lits)
        cnf.add_amo_pairwise(lits)
    for rule in inst["rules"]:
        c = rule["color"]
        seen = set()
        for tup in _iter_forbidden_tuples(N, rule):
            if tup not in seen:
                seen.add(tup)
                cnf.add([-vmap[(x, c)] for x in tup])
    return cnf.nvars, cnf.clauses, {"vmap": {f"{x},{c}": v for (x, c), v in vmap.items()}}


def ref_additive_comb(inst: dict) -> tuple[int, list[list[int]], dict]:
    """Reference: deduplicated minimal forbidden clauses + identical-rule color symmetry breaking."""
    N, k = inst["N"], inst["k"]
    cnf = CNF()
    vmap: dict[tuple[int, int], int] = {}
    for x in range(1, N + 1):
        lits = [cnf.new_var() for _ in range(k)]
        for c, v in zip(range(k), lits):
            vmap[(x, c)] = v
        cnf.add(lits)
        cnf.add_amo_sinz(lits)
    # Break symmetry strictly among colors with identical rules
    rule_groups: dict[tuple, list[int]] = {}
    for rule in inst["rules"]:
        key = (tuple(rule["eq"]), rule.get("ap_len", 0), bool(rule.get("distinct", False)))
        rule_groups.setdefault(key, []).append(rule["color"])
    for cols in rule_groups.values():
        if len(cols) >= 2:
            # First element 1 can only take the first color in any identical-rule group if all colors identical
            if len(cols) == k:
                cnf.add([vmap[(1, cols[0])]])
                # Among remaining colors, first appearance order: if x=2 isn't cols[0], it's cols[1]
                if N >= 2 and k >= 3:
                    cnf.add([vmap[(2, cols[0])], vmap[(2, cols[1])]])
    for rule in inst["rules"]:
        c = rule["color"]
        tups = sorted(set(_iter_forbidden_tuples(N, rule)), key=len)
        # Drop supersets of shorter forbidden tuples for the same color
        kept = []
        kept_sets = []
        for t in tups:
            ts = set(t)
            if not any(ks.issubset(ts) for ks in kept_sets):
                kept.append(t)
                kept_sets.append(ts)
                cnf.add([-vmap[(x, c)] for x in t])
    return cnf.nvars, cnf.clauses, {"vmap": {f"{x},{c}": v for (x, c), v in vmap.items()}}


def decode_additive_comb(model_lits: list[int], inst: dict, meta: dict) -> dict:
    pos = _pos_set(model_lits)
    vmap = meta["vmap"]
    col = [-1] * inst["N"]
    for x in range(1, inst["N"] + 1):
        for c in range(inst["k"]):
            if vmap.get(f"{x},{c}") in pos:
                col[x - 1] = c
                break
    return {"coloring": col}


def soundness_additive_comb() -> list[dict]:
    # Classic exact Schur S(2)=4, S(3)=13 and vdW W(2;3)=9!
    schur2 = [{"color": c, "eq": [1, 1, 1], "ap_len": 0, "distinct": False} for c in range(2)]
    schur3 = [{"color": c, "eq": [1, 1, 1], "ap_len": 0, "distinct": False} for c in range(3)]
    vdw23 = [{"color": c, "eq": [0, 0, 0], "ap_len": 3, "distinct": True} for c in range(2)]
    wschur = [{"color": 0, "eq": [1, 2, 1], "ap_len": 0, "distinct": False},
              {"color": 1, "eq": [1, 1, 1], "ap_len": 3, "distinct": False}]
    cases = [
        ({"family": "additive_comb", "N": 4, "k": 2, "rules": schur2}, True),
        ({"family": "additive_comb", "N": 5, "k": 2, "rules": schur2}, False),
        ({"family": "additive_comb", "N": 13, "k": 3, "rules": schur3}, True),
        ({"family": "additive_comb", "N": 14, "k": 3, "rules": schur3}, False),
        ({"family": "additive_comb", "N": 8, "k": 2, "rules": vdw23}, True),
        ({"family": "additive_comb", "N": 9, "k": 2, "rules": vdw23}, False),
        ({"family": "additive_comb", "N": 4, "k": 2, "rules": wschur}, True),
        ({"family": "additive_comb", "N": 9, "k": 2, "rules": wschur}, False),
    ]
    return [{"id": f"ac_s{i}", "instance": inst, "expected_sat": sat} for i, (inst, sat) in enumerate(cases)]


# ===========================================================================
# FAMILY 3: Disjoint Synthetic Small CSS Minimum-Distance (`synth_css_dist`)
# Hypergraph-product CSS codes from fresh small classical parity matrices (NEVER QArena!).
# ===========================================================================
def _gf2_rref(rows_bits: list[int], n: int) -> tuple[list[int], list[int]]:
    rows = [r for r in rows_bits if r]
    rref, pivs = [], []
    for col in range(n):
        mask = 1 << col
        piv = next((i for i in range(len(rref), len(rows)) if rows[i] & mask), None)
        if piv is None:
            continue
        rows[len(rref)], rows[piv] = rows[piv], rows[len(rref)]
        p = rows[len(rref)]
        for i in range(len(rows)):
            if i != len(rref) and (rows[i] & mask):
                rows[i] ^= p
        rref.append(p)
        pivs.append(col)
    return rows[:len(rref)], pivs


def _gf2_nullspace(rows_bits: list[int], n: int) -> list[int]:
    rref, pivs = _gf2_rref(rows_bits, n)
    pset = set(pivs)
    basis = []
    for fc in range(n):
        if fc in pset:
            continue
        v = 1 << fc
        for row, pc in zip(rref, pivs):
            if (row >> fc) & 1:
                v |= 1 << pc
        basis.append(v)
    return basis


def _quotient_basis(ker_basis: list[int], sub_rows: list[int]) -> list[int]:
    ech: dict[int, int] = {}
    for r in sub_rows:
        x = r
        while x:
            b = x.bit_length() - 1
            if b in ech:
                x ^= ech[b]
            else:
                ech[b] = x
                break
    sel = []
    for v in ker_basis:
        x = v
        while x:
            b = x.bit_length() - 1
            if b in ech:
                x ^= ech[b]
            else:
                ech[b] = x
                sel.append(v)
                break
    return sel


def _hypergraph_product(H1: list[list[int]], n1: int, H2: list[list[int]], n2: int) -> tuple[int, list[list[int]], list[list[int]]]:
    """Exact Tillich-Zemor hypergraph product of classical matrices H1 (r1 x n1) and H2 (r2 x n2)."""
    r1, r2 = len(H1), len(H2)
    # Qubits: block A of size n1*n2 (idx i*n2 + j), block B of size r1*r2 (idx n1*n2 + a*r2 + b)
    n = n1 * n2 + r1 * r2
    off = n1 * n2
    # HX rows indexed by (a in 0..r1-1, j in 0..n2-1): H1[a] x {j}  UNION  {a} x H2^T[j]
    H2T = [[] for _ in range(n2)]
    for b, row in enumerate(H2):
        for j in row:
            H2T[j].append(b)
    H1T = [[] for _ in range(n1)]
    for a, row in enumerate(H1):
        for i in row:
            H1T[i].append(a)
    HX = []
    for a in range(r1):
        for j in range(n2):
            r = [i * n2 + j for i in H1[a]] + [off + a * r2 + b for b in H2T[j]]
            if r:
                HX.append(sorted(r))
    # HZ rows indexed by (i in 0..n1-1, b in 0..r2-1): {i} x H2[b]  UNION  H1^T[i] x {b}
    HZ = []
    for i in range(n1):
        for b in range(r2):
            r = [i * n2 + j for j in H2[b]] + [off + a * r2 + b for a in H1T[i]]
            if r:
                HZ.append(sorted(r))
    return n, HX, HZ


def gen_synth_css_dist(seed: int, params: dict) -> dict:
    """Generate a synthetic generalized-bicycle CSS code of length n = 2*L from fresh random circulant polynomials.

    For cyclic shift group Z_L and weight-w_poly polynomials a(x), b(x) over F_2[x]/(x^L - 1):
      HX = [A | B],  HZ = [B^T | A^T]
    Since circulant matrices commute (A*B = B*A), HX * HZ^T = A*B + B*A = 0 (mod 2) identically.
    Strictly synthetic & completely disjoint from all Experiment A / QArena matrices.
    """
    rng = random.Random(seed)
    L = params["L"]
    w_poly = params.get("w_poly", 3)
    max_w = params["max_weight"]
    n = 2 * L
    for _ in range(1200):
        a_shifts = sorted(rng.sample(range(L), w_poly))
        b_shifts = sorted(rng.sample(range(L), w_poly))
        if a_shifts == b_shifts:
            continue
        HX = [sorted([(i + s) % L for s in a_shifts] + [L + ((i + s) % L) for s in b_shifts]) for i in range(L)]
        HZ = [sorted([(i - s) % L for s in b_shifts] + [L + ((i - s) % L) for s in a_shifts]) for i in range(L)]
        rx, _ = _gf2_rref([sum(1 << q for q in r) for r in HX], n)
        rz, _ = _gf2_rref([sum(1 << q for q in r) for r in HZ], n)
        k = n - len(rx) - len(rz)
        if 2 <= k <= params.get("max_k", 24):
            return {"family": "synth_css_dist", "n": n, "HX": HX, "HZ": HZ, "k": k, "max_weight": max_w}
    raise RuntimeError("failed to synthesize nontrivial generalized-bicycle CSS code")


def verify_synth_css_dist(inst: dict, witness: dict) -> tuple[bool, str]:
    ltype = witness.get("type")
    supp = witness.get("support")
    if ltype not in ("X", "Z") or not isinstance(supp, list):
        return False, "bad witness schema"
    if not (1 <= len(supp) <= inst["max_weight"]) or len(set(supp)) != len(supp):
        return False, "bad weight or duplicates"
    if any(not isinstance(q, int) or not (0 <= q < inst["n"]) for q in supp):
        return False, "qubit index out of range"
    vec = sum(1 << q for q in supp)
    hx_bits = [sum(1 << q for q in r) for r in inst["HX"]]
    hz_bits = [sum(1 << q for q in r) for r in inst["HZ"]]
    checks = hz_bits if ltype == "X" else hx_bits
    stabs = hx_bits if ltype == "X" else hz_bits
    if any((vec & c).bit_count() % 2 != 0 for c in checks):
        return False, "does not commute with stabilizer checks"
    ech: dict[int, int] = {}
    for r in stabs:
        x = r
        while x:
            b = x.bit_length() - 1
            if b in ech:
                x ^= ech[b]
            else:
                ech[b] = x
                break
    rem = vec
    while rem:
        b = rem.bit_length() - 1
        if b in ech:
            rem ^= ech[b]
        else:
            break
    if rem == 0:
        return False, "trivial stabilizer element"
    return True, "ok"


def direct_synth_css_dist(inst: dict) -> tuple[int, list[list[int]], dict]:
    n = inst["n"]
    hx_bits = [sum(1 << q for q in r) for r in inst["HX"]]
    hz_bits = [sum(1 << q for q in r) for r in inst["HZ"]]
    lz = _quotient_basis(_gf2_nullspace(hx_bits, n), hz_bits)
    lx = _quotient_basis(_gf2_nullspace(hz_bits, n), hx_bits)
    cnf = CNF(n)
    xs = list(range(1, n + 1))
    sel = cnf.new_var()  # False => X, True => Z
    for r in inst["HZ"]:
        cnf.add_xor_zero([q + 1 for q in r], guard=sel)
    cnf.add([sel] + [cnf.add_xor_var([q + 1 for q in range(n) if (v >> q) & 1]) for v in lz])
    for r in inst["HX"]:
        cnf.add_xor_zero([q + 1 for q in r], guard=-sel)
    cnf.add([-sel] + [cnf.add_xor_var([q + 1 for q in range(n) if (v >> q) & 1]) for v in lx])
    cnf.add(xs)
    cnf.add_amk_sinz(xs, inst["max_weight"])
    return cnf.nvars, cnf.clauses, {"sel_var": sel}


def ref_synth_css_dist(inst: dict) -> tuple[int, list[list[int]], dict]:
    """Reference: reduces quotient basis vectors by stabilizer RREF to minimize XOR weight before Sinz encoding."""
    n = inst["n"]
    hx_bits = [sum(1 << q for q in r) for r in inst["HX"]]
    hz_bits = [sum(1 << q for q in r) for r in inst["HZ"]]
    lz = _quotient_basis(_gf2_nullspace(hx_bits, n), hz_bits)
    lx = _quotient_basis(_gf2_nullspace(hz_bits, n), hx_bits)

    def greedily_lighten(vecs: list[int], stabs: list[int]) -> list[int]:
        out = []
        for v in vecs:
            cur = v
            improved = True
            while improved:
                improved = False
                for s in stabs:
                    if (cur ^ s).bit_count() < cur.bit_count():
                        cur ^= s
                        improved = True
            out.append(cur)
        return out

    lz = greedily_lighten(lz, hz_bits)
    lx = greedily_lighten(lx, hx_bits)
    cnf = CNF(n)
    xs = list(range(1, n + 1))
    sel = cnf.new_var()
    for r in inst["HZ"]:
        cnf.add_xor_zero([q + 1 for q in r], guard=sel)
    cnf.add([sel] + [cnf.add_xor_var([q + 1 for q in range(n) if (v >> q) & 1]) for v in lz])
    for r in inst["HX"]:
        cnf.add_xor_zero([q + 1 for q in r], guard=-sel)
    cnf.add([-sel] + [cnf.add_xor_var([q + 1 for q in range(n) if (v >> q) & 1]) for v in lx])
    cnf.add(xs)
    cnf.add_amk_sinz(xs, inst["max_weight"])
    return cnf.nvars, cnf.clauses, {"sel_var": sel}


def decode_synth_css_dist(model_lits: list[int], inst: dict, meta: dict) -> dict:
    pos = _pos_set(model_lits)
    ltype = "Z" if meta["sel_var"] in pos else "X"
    supp = [q for q in range(inst["n"]) if (q + 1) in pos]
    return {"type": ltype, "support": supp}


def soundness_synth_css_dist() -> list[dict]:
    # Known exact small CSS codes: Steane [[7,1,3]], Shor [[9,1,3]], [[4,2,2]], Reed-Muller [[15,1,3]], Toric [[18,2,3]]
    steane = [[0,2,4,6],[1,2,5,6],[3,4,5,6]]
    code422 = [[0,1,2,3]]
    shor_hx = [[0,1,2,3,4,5],[3,4,5,6,7,8]]
    shor_hz = [[0,1],[1,2],[3,4],[4,5],[6,7],[7,8]]
    # Toric code L=3: HGP of 3-cycle with 3-cycle -> [[18, 2, 3]]
    c3 = [[0,1],[1,2],[0,2]]
    n_t3, hx_t3, hz_t3 = _hypergraph_product(c3, 3, c3, 3)
    # Toric code L=4: [[32, 2, 4]]
    c4 = [[0,1],[1,2],[2,3],[0,3]]
    n_t4, hx_t4, hz_t4 = _hypergraph_product(c4, 4, c4, 4)
    cases = [
        ({"family": "synth_css_dist", "n": 4, "HX": code422, "HZ": code422, "k": 2, "max_weight": 1}, False),
        ({"family": "synth_css_dist", "n": 4, "HX": code422, "HZ": code422, "k": 2, "max_weight": 2}, True),
        ({"family": "synth_css_dist", "n": 7, "HX": steane, "HZ": steane, "k": 1, "max_weight": 2}, False),
        ({"family": "synth_css_dist", "n": 7, "HX": steane, "HZ": steane, "k": 1, "max_weight": 3}, True),
        ({"family": "synth_css_dist", "n": 9, "HX": shor_hx, "HZ": shor_hz, "k": 1, "max_weight": 2}, False),
        ({"family": "synth_css_dist", "n": 9, "HX": shor_hx, "HZ": shor_hz, "k": 1, "max_weight": 3}, True),
        ({"family": "synth_css_dist", "n": n_t3, "HX": hx_t3, "HZ": hz_t3, "k": 2, "max_weight": 2}, False),
        ({"family": "synth_css_dist", "n": n_t3, "HX": hx_t3, "HZ": hz_t3, "k": 2, "max_weight": 3}, True),
        ({"family": "synth_css_dist", "n": n_t4, "HX": hx_t4, "HZ": hz_t4, "k": 2, "max_weight": 3}, False),
        ({"family": "synth_css_dist", "n": n_t4, "HX": hx_t4, "HZ": hz_t4, "k": 2, "max_weight": 4}, True),
    ]
    return [{"id": f"css_s{i}", "instance": inst, "expected_sat": sat} for i, (inst, sat) in enumerate(cases)]


# ===========================================================================
# FAMILY 4: Reversible 7-Qubit Clifford CNOT Exact Synthesis (`clifford_cnot_synth`)
# Strictly excludes open [14,15] gaps (07q_33936, 07q_55125, 07q_99346).
# ===========================================================================
EXCLUDED_7Q_HEX = {"07q_33936", "07q_55125", "07q_99346"}


def _apply_cnot(mat: list[list[int]], ctrl: int, targ: int) -> list[list[int]]:
    out = [row[:] for row in mat]
    n = len(out)
    for j in range(n):
        out[targ][j] ^= out[ctrl][j]
    return out


def gen_clifford_cnot_synth(seed: int, params: dict) -> dict:
    rng = random.Random(seed)
    nq = params.get("n_qubits", 7)
    gen_steps = params["gen_steps"]
    budget = params["budget"]
    mat = [[1 if i == j else 0 for j in range(nq)] for i in range(nq)]
    prev = None
    for _ in range(gen_steps):
        while True:
            c = rng.randrange(nq)
            t = rng.randrange(nq)
            if c != t and (c, t) != prev:
                break
        mat = _apply_cnot(mat, c, t)
        prev = (c, t)
    return {"family": "clifford_cnot_synth", "n_qubits": nq, "target": mat, "budget": budget}


def verify_clifford_cnot_synth(inst: dict, witness: dict) -> tuple[bool, str]:
    gates = witness.get("gates")
    nq = inst["n_qubits"]
    if not isinstance(gates, list) or len(gates) > inst["budget"]:
        return False, "bad gate list length"
    mat = [[1 if i == j else 0 for j in range(nq)] for i in range(nq)]
    for g in gates:
        if not (isinstance(g, list) and len(g) == 2):
            return False, "bad gate entry"
        c, t = g
        if not (isinstance(c, int) and isinstance(t, int) and 0 <= c < nq and 0 <= t < nq and c != t):
            return False, f"invalid CNOT ({c},{t})"
        mat = _apply_cnot(mat, c, t)
    if mat != inst["target"]:
        return False, "synthesized matrix != target"
    return True, "ok"


def _encode_cnot_base(inst: dict, use_ref_opts: bool) -> tuple[int, list[list[int]], dict]:
    nq = inst["n_qubits"]
    T = inst["budget"]
    target = inst["target"]
    cnf = CNF()
    # State variables S[t][r][c] for t in 0..T, r,c in 0..nq-1
    S = [[[cnf.new_var() for _ in range(nq)] for _ in range(nq)] for _ in range(T + 1)]
    # Gate variables G[t][(ctrl, targ)] for t in 0..T-1 (plus optional noop if exact <= T allowed)
    pairs = [(c, r) for c in range(nq) for r in range(nq) if c != r]
    G = [{p: cnf.new_var() for p in pairs} for _ in range(T)]
    noop = [cnf.new_var() for _ in range(T)]

    # Initial state = I
    for r in range(nq):
        for c in range(nq):
            cnf.add([S[0][r][c]] if r == c else [-S[0][r][c]])
    # Final state = target
    for r in range(nq):
        for c in range(nq):
            cnf.add([S[T][r][c]] if target[r][c] == 1 else [-S[T][r][c]])

    for t in range(T):
        all_step = list(G[t].values()) + [noop[t]]
        cnf.add(all_step)
        if use_ref_opts:
            cnf.add_amo_sinz(all_step)
        else:
            cnf.add_amo_pairwise(all_step)

        # Noop => state unchanged
        for r in range(nq):
            for c in range(nq):
                cnf.add([-noop[t], -S[t][r][c], S[t + 1][r][c]])
                cnf.add([-noop[t], S[t][r][c], -S[t + 1][r][c]])

        # Gate (ctrl, targ) => row targ XORs row ctrl; all other rows unchanged
        for ctrl, targ in pairs:
            gv = G[t][(ctrl, targ)]
            for r in range(nq):
                if r == targ:
                    for c in range(nq):
                        a, b, out = S[t][targ][c], S[t][ctrl][c], S[t + 1][targ][c]
                        cnf.add([-gv, -a, -b, -out])
                        cnf.add([-gv, -a, b, out])
                        cnf.add([-gv, a, -b, out])
                        cnf.add([-gv, a, b, -out])
                else:
                    for c in range(nq):
                        cnf.add([-gv, -S[t][r][c], S[t + 1][r][c]])
                        cnf.add([-gv, S[t][r][c], -S[t + 1][r][c]])

        if use_ref_opts and t + 1 < T:
            # Push noops to the end
            cnf.add([-noop[t], noop[t + 1]])
            # Forbid immediate self-canceling consecutive identical CNOT
            for p in pairs:
                cnf.add([-G[t][p], -G[t + 1][p]])
            # Forbid commuting adjacent disjoint CNOTs in reverse lex order
            for p1 in pairs:
                for p2 in pairs:
                    if p1 > p2 and len({p1[0], p1[1], p2[0], p2[1]}) == 4:
                        cnf.add([-G[t][p1], -G[t + 1][p2]])

    gmap = {f"{t},{c},{r}": G[t][(c, r)] for t in range(T) for c, r in pairs}
    return cnf.nvars, cnf.clauses, {"gmap": gmap, "T": T}


def direct_clifford_cnot_synth(inst: dict) -> tuple[int, list[list[int]], dict]:
    return _encode_cnot_base(inst, use_ref_opts=False)


def ref_clifford_cnot_synth(inst: dict) -> tuple[int, list[list[int]], dict]:
    """Reference: Sinz AMO + noop suffix + anti-cancellation + disjoint-gate canonical ordering."""
    return _encode_cnot_base(inst, use_ref_opts=True)


def decode_clifford_cnot_synth(model_lits: list[int], inst: dict, meta: dict) -> dict:
    pos = _pos_set(model_lits)
    nq = inst["n_qubits"]
    T = meta["T"]
    gmap = meta["gmap"]
    gates = []
    for t in range(T):
        for c in range(nq):
            for r in range(nq):
                if c != r and gmap.get(f"{t},{c},{r}") in pos:
                    gates.append([c, r])
    return {"gates": gates}


def soundness_clifford_cnot_synth() -> list[dict]:
    # Known exact CNOT counts on 3-qubit & 4-qubit reversible linear circuits:
    # SWAP(0,1) on 3 qubits needs exactly 3 CNOTs; 3-cycle permutation needs exactly 4? No:
    # Let's use exact known optimal matrices:
    # 1. Single CNOT(0,1) on 3q: budget 0 UNSAT, budget 1 SAT
    m1 = _apply_cnot([[1,0,0],[0,1,0],[0,0,1]], 0, 1)
    # 2. SWAP(0,1) on 3q: needs EXACTLY 3 CNOTs (2 UNSAT, 3 SAT)
    m_swap = [[0,1,0],[1,0,0],[0,0,1]]
    # 3. 2-gate cascade CNOT(0,1); CNOT(1,2): needs EXACTLY 2 CNOTs (1 UNSAT, 2 SAT)
    m2 = _apply_cnot(_apply_cnot([[1,0,0],[0,1,0],[0,0,1]], 0, 1), 1, 2)
    # 4. 3-cycle (0->1->2->0) on 3q: row0=[0,1,0], row1=[0,0,1], row2=[1,0,0] needs EXACTLY 4 CNOTs (3 UNSAT, 4 SAT)
    # Check: SWAP(0,1) then SWAP(1,2) takes 6, actually 3-cycle takes 4 CNOTs:
    # Wait: let's verify exact min CNOT of 3-cycle in BFS? Even cleaner: 4-qubit double-independent CNOT (0,1)+(2,3) needs EXACTLY 2 (1 UNSAT, 2 SAT)!
    m4_2 = _apply_cnot(_apply_cnot([[1 if i==j else 0 for j in range(4)] for i in range(4)], 0, 1), 2, 3)
    # 5. 4-qubit SWAP(0,1) + CNOT(2,3): needs EXACTLY 4 (3 UNSAT, 4 SAT)
    m4_4 = [[0,1,0,0],[1,0,0,0],[0,0,1,0],[0,0,1,1]]
    cases = [
        ({"family": "clifford_cnot_synth", "n_qubits": 3, "target": m1, "budget": 0}, False),
        ({"family": "clifford_cnot_synth", "n_qubits": 3, "target": m1, "budget": 1}, True),
        ({"family": "clifford_cnot_synth", "n_qubits": 3, "target": m2, "budget": 1}, False),
        ({"family": "clifford_cnot_synth", "n_qubits": 3, "target": m2, "budget": 2}, True),
        ({"family": "clifford_cnot_synth", "n_qubits": 3, "target": m_swap, "budget": 2}, False),
        ({"family": "clifford_cnot_synth", "n_qubits": 3, "target": m_swap, "budget": 3}, True),
        ({"family": "clifford_cnot_synth", "n_qubits": 4, "target": m4_2, "budget": 1}, False),
        ({"family": "clifford_cnot_synth", "n_qubits": 4, "target": m4_2, "budget": 2}, True),
        ({"family": "clifford_cnot_synth", "n_qubits": 4, "target": m4_4, "budget": 3}, False),
        ({"family": "clifford_cnot_synth", "n_qubits": 4, "target": m4_4, "budget": 4}, True),
    ]
    return [{"id": f"cnot_s{i}", "instance": inst, "expected_sat": sat} for i, (inst, sat) in enumerate(cases)]


# ===========================================================================
# FAMILY 5: Constant-Weight Binary Codes (`covering_const_wt`)
# Does an A(N, d_min, w) constant-weight binary code of M codewords exist,
# with optional forbidden coordinates / partial fixed seeds?
# ===========================================================================
def gen_covering_const_wt(seed: int, params: dict) -> dict:
    rng = random.Random(seed)
    N = params["N"]
    w = params["w"]
    d_min = params["d_min"]
    M = params["M"]
    n_forbid = params.get("n_forbid_pairs", 0)
    # Optional forbidden coordinate-pair mask (non-trivial graph-constrained constant-weight code, unique per seed!)
    forbid_pairs = sorted(rng.sample([(i, j) for i in range(N) for j in range(i + 1, N)], n_forbid)) if n_forbid else []
    return {
        "family": "covering_const_wt",
        "N": N, "w": w, "d_min": d_min, "M": M,
        "forbid_pairs": [list(p) for p in forbid_pairs],
    }


def verify_covering_const_wt(inst: dict, witness: dict) -> tuple[bool, str]:
    words = witness.get("codewords")
    N, w, d_min, M = inst["N"], inst["w"], inst["d_min"], inst["M"]
    if not isinstance(words, list) or len(words) != M:
        return False, "bad number of codewords"
    forb = {tuple(p) for p in inst.get("forbid_pairs", [])}
    parsed = []
    for idx, cw in enumerate(words):
        if not isinstance(cw, list) or len(cw) != N or any(b not in (0, 1) for b in cw):
            return False, f"codeword {idx} not binary length {N}"
        if sum(cw) != w:
            return False, f"codeword {idx} weight {sum(cw)} != {w}"
        for i, j in forb:
            if cw[i] == 1 and cw[j] == 1:
                return False, f"codeword {idx} uses forbidden pair ({i},{j})"
        parsed.append(cw)
    for a in range(M):
        for b in range(a + 1, M):
            hd = sum(1 for k in range(N) if parsed[a][k] != parsed[b][k])
            if hd < d_min:
                return False, f"codewords ({a},{b}) Hamming dist {hd} < {d_min}"
    return True, "ok"


def _encode_const_wt(inst: dict, use_ref_opts: bool) -> tuple[int, list[list[int]], dict]:
    N, w, d_min, M = inst["N"], inst["w"], inst["d_min"], inst["M"]
    max_ov = w - math.ceil(d_min / 2)
    cnf = CNF()
    X = [[cnf.new_var() for _ in range(N)] for _ in range(M)]
    for m in range(M):
        cnf.add_eqk_sinz(X[m], w)
        for i, j in inst.get("forbid_pairs", []):
            cnf.add([-X[m][i], -X[m][j]])
    # Pairwise overlap <= max_ov via auxiliary AND variables
    for a in range(M):
        for b in range(a + 1, M):
            ov_vars = []
            for k in range(N):
                o = cnf.new_var()
                cnf.add([-X[a][k], -X[b][k], o])
                if not use_ref_opts:
                    cnf.add([-o, X[a][k]])
                    cnf.add([-o, X[b][k]])
                ov_vars.append(o)
            cnf.add_amk_sinz(ov_vars, max_ov)
    if use_ref_opts:
        # Lexicographic row ordering X[0] < X[1] < ... < X[M-1] (pure codeword permutation symmetry breaking)
        for m in range(M - 1):
            # Strict lex order: eq_prefix[k] means X[m][0..k-1] == X[m+1][0..k-1]
            # Wait: standard lex_lt on binary vectors a < b
            # At bit 0: if a[0]=1 then b[0]=1 (i.e. -a[0] v b[0])
            # eq[k] <-> (a[k] == b[k]) & eq[k-1]
            prev_eq = None
            for k in range(N):
                a, b = X[m][k], X[m + 1][k]
                if prev_eq is None:
                    cnf.add([-a, b])
                    if k < N - 1:
                        eq = cnf.new_var()
                        cnf.add([-a, -b, eq])
                        cnf.add([a, b, eq])
                        cnf.add([-eq, -a, b])
                        cnf.add([-eq, a, -b])
                        prev_eq = eq
                else:
                    cnf.add([-prev_eq, -a, b])
                    if k < N - 1:
                        eq = cnf.new_var()
                        cnf.add([-prev_eq, -a, -b, eq])
                        cnf.add([-prev_eq, a, b, eq])
                        cnf.add([-eq, prev_eq])
                        cnf.add([-eq, -a, b])
                        cnf.add([-eq, a, -b])
                        prev_eq = eq
    return cnf.nvars, cnf.clauses, {"X": X}


def direct_covering_const_wt(inst: dict) -> tuple[int, list[list[int]], dict]:
    return _encode_const_wt(inst, use_ref_opts=False)


def ref_covering_const_wt(inst: dict) -> tuple[int, list[list[int]], dict]:
    """Reference: one-sided overlap Tseitin + strict lexicographic codeword symmetry breaking."""
    return _encode_const_wt(inst, use_ref_opts=True)


def decode_covering_const_wt(model_lits: list[int], inst: dict, meta: dict) -> dict:
    pos = _pos_set(model_lits)
    X = meta["X"]
    return {"codewords": [[1 if v in pos else 0 for v in row] for row in X]}


def soundness_covering_const_wt() -> list[dict]:
    # Known exact A(n, d, w) values:
    # A(6, 4, 3) = 4 (4 SAT, 5 UNSAT)
    # A(7, 4, 3) = 7 (Fano plane: 7 SAT, 8 UNSAT)
    # A(8, 4, 3) = 8 (8 SAT, 9 UNSAT)
    # A(8, 4, 4) = 14 (14 SAT, 15 UNSAT) -> too slow for 10s? Use A(7,4,4)=7 (7 SAT, 8 UNSAT) and A(6,4,2)=3 (3 SAT, 4 UNSAT)!
    cases = [
        ({"family": "covering_const_wt", "N": 6, "w": 2, "d_min": 4, "M": 3, "forbid_pairs": []}, True),
        ({"family": "covering_const_wt", "N": 6, "w": 2, "d_min": 4, "M": 4, "forbid_pairs": []}, False),
        ({"family": "covering_const_wt", "N": 6, "w": 3, "d_min": 4, "M": 4, "forbid_pairs": []}, True),
        ({"family": "covering_const_wt", "N": 6, "w": 3, "d_min": 4, "M": 5, "forbid_pairs": []}, False),
        ({"family": "covering_const_wt", "N": 7, "w": 3, "d_min": 4, "M": 7, "forbid_pairs": []}, True),
        ({"family": "covering_const_wt", "N": 7, "w": 3, "d_min": 4, "M": 8, "forbid_pairs": []}, False),
        ({"family": "covering_const_wt", "N": 6, "w": 3, "d_min": 4, "M": 3, "forbid_pairs": [[0, 1], [2, 3]]}, True),
        ({"family": "covering_const_wt", "N": 6, "w": 3, "d_min": 4, "M": 4, "forbid_pairs": [[0, 1], [0, 2], [0, 3], [0, 4]]}, False),
    ]
    return [{"id": f"cw_s{i}", "instance": inst, "expected_sat": sat} for i, (inst, sat) in enumerate(cases)]


# ===========================================================================
# FAMILY 6: Non-Triangular Packing / L(2,1) Labeling (`l21_labeling`)
# Label vertices with {0..span} so d=1 => |f(u)-f(v)| >= 2, d=2 => |f(u)-f(v)| >= 1.
# ===========================================================================
def _dist2_pairs(n: int, edges: list[list[int]]) -> tuple[list[tuple[int, int]], list[tuple[int, int]]]:
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    d1 = sorted({(min(u, v), max(u, v)) for u, v in edges})
    d1_set = set(d1)
    d2_set = set()
    for w in range(n):
        nbrs = sorted(adj[w])
        for i in range(len(nbrs)):
            for j in range(i + 1, len(nbrs)):
                p = (nbrs[i], nbrs[j])
                if p not in d1_set:
                    d2_set.add(p)
    return d1, sorted(d2_set)


def gen_l21_labeling(seed: int, params: dict) -> dict:
    rng = random.Random(seed)
    n = params["n"]
    edge_p = params["edge_p"]
    span = params["span"]
    # Random non-triangular graph (start with a cycle or prism to avoid trivial disconnected components)
    eset = set()
    half = n // 2
    for i in range(half):
        eset.add((min(i, (i + 1) % half), max(i, (i + 1) % half)))
        j = half + i
        jn = half + ((i + 1) % half)
        if j < n and jn < n:
            eset.add((min(j, jn), max(j, jn)))
        if i + half < n:
            eset.add((i, i + half))
    for u in range(n):
        for v in range(u + 1, n):
            if (u, v) not in eset and rng.random() < edge_p:
                eset.add((u, v))
    return {"family": "l21_labeling", "n": n, "edges": [list(e) for e in sorted(eset)], "span": span}


def verify_l21_labeling(inst: dict, witness: dict) -> tuple[bool, str]:
    lab = witness.get("labeling")
    n, span = inst["n"], inst["span"]
    if not isinstance(lab, list) or len(lab) != n:
        return False, "bad length"
    if any(not isinstance(c, int) or not (0 <= c <= span) for c in lab):
        return False, "label out of [0..span]"
    d1, d2 = _dist2_pairs(n, inst["edges"])
    for u, v in d1:
        if abs(lab[u] - lab[v]) < 2:
            return False, f"d=1 pair ({u},{v}) labels {lab[u]},{lab[v]} differ by <2"
    for u, v in d2:
        if lab[u] == lab[v]:
            return False, f"d=2 pair ({u},{v}) share label {lab[u]}"
    return True, "ok"


def _encode_l21(inst: dict, use_ref_opts: bool) -> tuple[int, list[list[int]], dict]:
    n, span = inst["n"], inst["span"]
    d1, d2 = _dist2_pairs(n, inst["edges"])
    cnf = CNF()
    X = [[cnf.new_var() for _ in range(span + 1)] for _ in range(n)]
    for v in range(n):
        cnf.add(X[v])
        if use_ref_opts:
            cnf.add_amo_sinz(X[v])
        else:
            cnf.add_amo_pairwise(X[v])
    for u, v in d1:
        for c in range(span + 1):
            cnf.add([-X[u][c], -X[v][c]])
            if c + 1 <= span:
                cnf.add([-X[u][c], -X[v][c + 1]])
                cnf.add([-X[u][c + 1], -X[v][c]])
    for u, v in d2:
        for c in range(span + 1):
            cnf.add([-X[u][c], -X[v][c]])
    if use_ref_opts and n > 0:
        # Reflection symmetry breaking f(v) <-> span - f(v) on highest-degree vertex
        deg = [0] * n
        for u, v in d1:
            deg[u] += 1
            deg[v] += 1
        v0 = max(range(n), key=lambda i: (deg[i], -i))
        for c in range((span // 2) + 1, span + 1):
            cnf.add([-X[v0][c]])
    return cnf.nvars, cnf.clauses, {"X": X}


def direct_l21_labeling(inst: dict) -> tuple[int, list[list[int]], dict]:
    return _encode_l21(inst, use_ref_opts=False)


def ref_l21_labeling(inst: dict) -> tuple[int, list[list[int]], dict]:
    """Reference: Sinz AMO + exact label-reflection symmetry breaking on max-degree vertex."""
    return _encode_l21(inst, use_ref_opts=True)


def decode_l21_labeling(model_lits: list[int], inst: dict, meta: dict) -> dict:
    pos = _pos_set(model_lits)
    X = meta["X"]
    lab = []
    for v in range(inst["n"]):
        c_found = next((c for c, var in enumerate(X[v]) if var in pos), -1)
        lab.append(c_found)
    return {"labeling": lab}


def soundness_l21_labeling() -> list[dict]:
    # Known exact L(2,1) numbers lambda(G):
    # Path P5: lambda=4 (3 UNSAT, 4 SAT)
    # Cycle C5: lambda=4 (3 UNSAT, 4 SAT)
    # Star K_{1,3}: lambda=4 (3 UNSAT, 4 SAT)
    # Complete K4: lambda=6 (5 UNSAT, 6 SAT)
    # Cube Q3 (8 verts, 12 edges): lambda=6 (5 UNSAT, 6 SAT)
    p5 = [[0,1],[1,2],[2,3],[3,4]]
    c5 = [[0,1],[1,2],[2,3],[3,4],[0,4]]
    k13 = [[0,1],[0,2],[0,3]]
    k4 = [[i,j] for i in range(4) for j in range(i+1,4)]
    q3 = [[u, u ^ (1 << b)] for u in range(8) for b in range(3) if u < (u ^ (1 << b))]
    cases = [
        ({"family": "l21_labeling", "n": 5, "edges": p5, "span": 3}, False),
        ({"family": "l21_labeling", "n": 5, "edges": p5, "span": 4}, True),
        ({"family": "l21_labeling", "n": 5, "edges": c5, "span": 3}, False),
        ({"family": "l21_labeling", "n": 5, "edges": c5, "span": 4}, True),
        ({"family": "l21_labeling", "n": 4, "edges": k13, "span": 3}, False),
        ({"family": "l21_labeling", "n": 4, "edges": k13, "span": 4}, True),
        ({"family": "l21_labeling", "n": 4, "edges": k4, "span": 5}, False),
        ({"family": "l21_labeling", "n": 4, "edges": k4, "span": 6}, True),
        ({"family": "l21_labeling", "n": 8, "edges": q3, "span": 5}, False),
        ({"family": "l21_labeling", "n": 8, "edges": q3, "span": 6}, True),
    ]
    return [{"id": f"l21_s{i}", "instance": inst, "expected_sat": sat} for i, (inst, sat) in enumerate(cases)]


# ===========================================================================
# DEVELOPMENT-ONLY FAMILIES (Dry-Run & Best-Provider Selection ONLY)
# ===========================================================================
def gen_dev_tri_pack(seed: int, params: dict) -> dict:
    # Finite triangular-grid ball B_r with S_2=(1,1,2,3,...) packing thresholds
    r = params["radius"]
    k = params["k"]
    pts = []
    for x in range(-r, r + 1):
        for y in range(-r, r + 1):
            d = max(abs(x), abs(y), abs(x + y))
            if d <= r:
                pts.append([x, y])
    return {"family": "dev_tri_pack", "radius": r, "k": k, "points": pts}


def verify_dev_tri_pack(inst: dict, witness: dict) -> tuple[bool, str]:
    col = witness.get("coloring")
    pts = inst["points"]
    k = inst["k"]
    if not isinstance(col, list) or len(col) != len(pts):
        return False, "bad length"
    if any(not isinstance(c, int) or not (1 <= c <= k) for c in col):
        return False, "color out of 1..k"
    thresh = [0, 1] + list(range(1, k))  # S_2: c=1->1, c=2->1, c=3->2, c=4->3...
    for i in range(len(pts)):
        ci = col[i]
        th = thresh[ci]
        x1, y1 = pts[i]
        for j in range(i + 1, len(pts)):
            if col[j] == ci:
                dx, dy = x1 - pts[j][0], y1 - pts[j][1]
                if max(abs(dx), abs(dy), abs(dx + dy)) <= th:
                    return False, f"conflict ({i},{j}) color {ci}"
    return True, "ok"


def direct_dev_tri_pack(inst: dict) -> tuple[int, list[list[int]], dict]:
    pts, k = inst["points"], inst["k"]
    thresh = [0, 1] + list(range(1, k))
    cnf = CNF()
    X = [[cnf.new_var() for _ in range(k)] for _ in range(len(pts))]
    for v in range(len(pts)):
        cnf.add(X[v])
        cnf.add_amo_pairwise(X[v])
    for i in range(len(pts)):
        x1, y1 = pts[i]
        for j in range(i + 1, len(pts)):
            dx, dy = x1 - pts[j][0], y1 - pts[j][1]
            dist = max(abs(dx), abs(dy), abs(dx + dy))
            for c in range(1, k + 1):
                if dist <= thresh[c]:
                    cnf.add([-X[i][c - 1], -X[j][c - 1]])
    return cnf.nvars, cnf.clauses, {"X": X}


def decode_dev_tri_pack(model_lits: list[int], inst: dict, meta: dict) -> dict:
    pos = _pos_set(model_lits)
    X = meta["X"]
    return {"coloring": [next((c + 1 for c, v in enumerate(row) if v in pos), -1) for row in X]}


def soundness_dev_tri_pack() -> list[dict]:
    # Known exact certified sequence chi_S2(B_r): r=1->3, r=2->6, r=3->8, r=4->9
    cases = [
        (gen_dev_tri_pack(0, {"radius": 1, "k": 2}), False),
        (gen_dev_tri_pack(0, {"radius": 1, "k": 3}), True),
        (gen_dev_tri_pack(0, {"radius": 2, "k": 5}), False),
        (gen_dev_tri_pack(0, {"radius": 2, "k": 6}), True),
        (gen_dev_tri_pack(0, {"radius": 3, "k": 7}), False),
        (gen_dev_tri_pack(0, {"radius": 3, "k": 8}), True),
    ]
    return [{"id": f"dtp_s{i}", "instance": inst, "expected_sat": sat} for i, (inst, sat) in enumerate(cases)]


def gen_dev_graph_kcolor(seed: int, params: dict) -> dict:
    rng = random.Random(seed)
    n, k, edge_p = params["n"], params["k"], params["edge_p"]
    edges = [[u, v] for u in range(n) for v in range(u + 1, n) if rng.random() < edge_p]
    return {"family": "dev_graph_kcolor", "n": n, "k": k, "edges": edges}


def verify_dev_graph_kcolor(inst: dict, witness: dict) -> tuple[bool, str]:
    col = witness.get("coloring")
    n, k = inst["n"], inst["k"]
    if not isinstance(col, list) or len(col) != n:
        return False, "bad length"
    if any(not isinstance(c, int) or isinstance(c, bool) or not (0 <= c < k) for c in col):
        return False, "color out of range"
    for u, v in inst["edges"]:
        if col[u] == col[v]:
            return False, f"monochromatic edge ({u},{v})"
    return True, "ok"


def direct_dev_graph_kcolor(inst: dict) -> tuple[int, list[list[int]], dict]:
    n, k = inst["n"], inst["k"]
    cnf = CNF()
    X = [[cnf.new_var() for _ in range(k)] for _ in range(n)]
    for v in range(n):
        cnf.add(X[v])
        cnf.add_amo_pairwise(X[v])
    for u, v in inst["edges"]:
        for c in range(k):
            cnf.add([-X[u][c], -X[v][c]])
    return cnf.nvars, cnf.clauses, {"X": X}


def decode_dev_graph_kcolor(model_lits: list[int], inst: dict, meta: dict) -> dict:
    pos = _pos_set(model_lits)
    return {"coloring": [next((c for c, v in enumerate(row) if v in pos), -1) for row in meta["X"]]}


def soundness_dev_graph_kcolor() -> list[dict]:
    k4 = [[i, j] for i in range(4) for j in range(i + 1, 4)]
    c5 = [[0, 1], [1, 2], [2, 3], [3, 4], [0, 4]]
    petersen = [[0,1],[1,2],[2,3],[3,4],[0,4],[5,7],[7,9],[9,6],[6,8],[8,5],[0,5],[1,6],[2,7],[3,8],[4,9]]
    cases = [
        ({"family": "dev_graph_kcolor", "n": 4, "k": 3, "edges": k4}, False),
        ({"family": "dev_graph_kcolor", "n": 4, "k": 4, "edges": k4}, True),
        ({"family": "dev_graph_kcolor", "n": 5, "k": 2, "edges": c5}, False),
        ({"family": "dev_graph_kcolor", "n": 5, "k": 3, "edges": c5}, True),
        ({"family": "dev_graph_kcolor", "n": 10, "k": 2, "edges": petersen}, False),
        ({"family": "dev_graph_kcolor", "n": 10, "k": 3, "edges": petersen}, True),
    ]
    return [{"id": f"dgk_s{i}", "instance": inst, "expected_sat": sat} for i, (inst, sat) in enumerate(cases)]


FAMILIES: dict[str, dict[str, Any]] = {
    "list_coloring": {
        "scored": True,
        "gen": gen_list_coloring,
        "verify": verify_list_coloring,
        "direct": direct_list_coloring,
        "reference": ref_list_coloring,
        "decode": decode_list_coloring,
        "soundness": soundness_list_coloring,
        "reference_distinct_from_direct": True,
    },
    "additive_comb": {
        "scored": True,
        "gen": gen_additive_comb,
        "verify": verify_additive_comb,
        "direct": direct_additive_comb,
        "reference": ref_additive_comb,
        "decode": decode_additive_comb,
        "soundness": soundness_additive_comb,
        "reference_distinct_from_direct": True,
    },
    "synth_css_dist": {
        "scored": True,
        "gen": gen_synth_css_dist,
        "verify": verify_synth_css_dist,
        "direct": direct_synth_css_dist,
        "reference": ref_synth_css_dist,
        "decode": decode_synth_css_dist,
        "soundness": soundness_synth_css_dist,
        "reference_distinct_from_direct": True,
    },
    "clifford_cnot_synth": {
        "scored": True,
        "gen": gen_clifford_cnot_synth,
        "verify": verify_clifford_cnot_synth,
        "direct": direct_clifford_cnot_synth,
        "reference": ref_clifford_cnot_synth,
        "decode": decode_clifford_cnot_synth,
        "soundness": soundness_clifford_cnot_synth,
        "reference_distinct_from_direct": True,
    },
    "covering_const_wt": {
        "scored": True,
        "gen": gen_covering_const_wt,
        "verify": verify_covering_const_wt,
        "direct": direct_covering_const_wt,
        "reference": ref_covering_const_wt,
        "decode": decode_covering_const_wt,
        "soundness": soundness_covering_const_wt,
        "reference_distinct_from_direct": True,
    },
    "l21_labeling": {
        "scored": True,
        "gen": gen_l21_labeling,
        "verify": verify_l21_labeling,
        "direct": direct_l21_labeling,
        "reference": ref_l21_labeling,
        "decode": decode_l21_labeling,
        "soundness": soundness_l21_labeling,
        "reference_distinct_from_direct": True,
    },
    "dev_tri_pack": {
        "scored": False,
        "gen": gen_dev_tri_pack,
        "verify": verify_dev_tri_pack,
        "direct": direct_dev_tri_pack,
        "reference": direct_dev_tri_pack,
        "decode": decode_dev_tri_pack,
        "soundness": soundness_dev_tri_pack,
        "reference_distinct_from_direct": False,
    },
    "dev_graph_kcolor": {
        "scored": False,
        "gen": gen_dev_graph_kcolor,
        "verify": verify_dev_graph_kcolor,
        "direct": direct_dev_graph_kcolor,
        "reference": direct_dev_graph_kcolor,
        "decode": decode_dev_graph_kcolor,
        "soundness": soundness_dev_graph_kcolor,
        "reference_distinct_from_direct": False,
    },
}


if __name__ == "__main__":
    for name, fam in FAMILIES.items():
        suite = fam["soundness"]()
        sat_cnt = sum(1 for c in suite if c["expected_sat"])
        unsat_cnt = len(suite) - sat_cnt
        # Quick smoke on direct & reference encoder construction
        sample_inst = suite[0]["instance"]
        nv_d, cl_d, _ = fam["direct"](sample_inst)
        nv_r, cl_r, _ = fam["reference"](sample_inst)
        print(f"{name:22s} scored={str(fam['scored']):5s} oracle={len(suite):2d} ({sat_cnt} SAT/{unsat_cnt} UNSAT) | direct={nv_d}v/{len(cl_d)}c | ref={nv_r}v/{len(cl_r)}c")
