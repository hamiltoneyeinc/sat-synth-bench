#!/usr/bin/env python3
"""Matched 4-call prompt templates for SAT-SYNTH-BENCH (zero execution feedback, identical final-turn wording)."""
from __future__ import annotations

FAMILY_SPECS: dict[str, str] = {
    "list_coloring": """Family: List / Non-Lattice Graph Coloring (`list_coloring`)
Input `instance` dict:
  - `n`: int (number of vertices, 0..n-1)
  - `edges`: list of [u, v] undirected edges (0 <= u < v < n)
  - `lists`: list of length n where `lists[v]` is a sorted list of allowed integer colors for vertex v
  - `palette`: int (upper bound on colors, all colors in 0..palette-1)
Decision problem: Does there exist a coloring c[0..n-1] such that c[v] in lists[v] for all v, and c[u] != c[v] for every edge [u, v]?
Required `decode(model_lits, instance, meta)` return value: `{"coloring": [c_0, ..., c_{n-1}]}`.""",

    "additive_comb": """Family: Additive Combinatorics (`additive_comb`)
Input `instance` dict:
  - `N`: int (ground set {1, 2, ..., N})
  - `k`: int (colors 0..k-1)
  - `rules`: list of dicts, each {"color": c, "eq": [a, b, cc], "ap_len": L, "distinct": bool}
Decision problem: Assign each integer x in {1..N} a color in {0..k-1} such that for every rule for color c:
  1. If a>0, b>0, cc>0: no integers x,y,z in 1..N satisfying a*x + b*y == cc*z (and pairwise distinct when distinct=True) are all assigned color c.
  2. If ap_len >= 3: no arithmetic progression start, start+d, ..., start+(ap_len-1)*d in 1..N (d >= 1) is monochromatic in color c.
Required `decode(model_lits, instance, meta)` return value: `{"coloring": [c_1, ..., c_N]}` (length N, 0-indexed for 1..N).""",

    "synth_css_dist": """Family: Synthetic Small CSS Quantum Code Minimum Distance (`synth_css_dist`)
Input `instance` dict:
  - `n`: int (physical qubits 0..n-1)
  - `HX`: list[list[int]] (X-stabilizer check supports, sorted distinct indices in 0..n-1)
  - `HZ`: list[list[int]] (Z-stabilizer check supports, sorted distinct indices in 0..n-1; guaranteed HX * HZ^T = 0 mod 2)
  - `k`: int (logical qubits = n - rank(HX) - rank(HZ) >= 1)
  - `max_weight`: int (weight upper bound W >= 1)
Decision problem: Does there exist a nontrivial X-logical operator (commutes mod 2 with all HZ rows, NOT in GF(2) rowspace of HX) OR a nontrivial Z-logical operator (commutes mod 2 with all HX rows, NOT in GF(2) rowspace of HZ) of Hamming weight between 1 and max_weight inclusive?
Required `decode(model_lits, instance, meta)` return value: `{"type": "X"|"Z", "support": [sorted qubit indices]}`.""",

    "clifford_cnot_synth": """Family: Reversible Clifford CNOT Exact Synthesis (`clifford_cnot_synth`)
Input `instance` dict:
  - `n_qubits`: int (number of qubits, e.g. 7)
  - `target`: list[list[int]] (invertible n_qubits x n_qubits binary matrix over GF(2))
  - `budget`: int (maximum number of CNOT gates T >= 0)
Decision problem: Does there exist a sequence of at most `budget` CNOT gates `[ctrl, targ]` (0 <= ctrl, targ < n_qubits, ctrl != targ), where applying `[ctrl, targ]` replaces `row[targ] ^= row[ctrl]` (mod 2), transforming the identity matrix `I_{n_qubits}` into `target`?
Required `decode(model_lits, instance, meta)` return value: `{"gates": [[ctrl_0, targ_0], ...]}`.""",

    "covering_const_wt": """Family: Graph-Constrained Constant-Weight Binary Codes (`covering_const_wt`)
Input `instance` dict:
  - `N`: int (codeword bit length)
  - `w`: int (exact Hamming weight of every codeword)
  - `d_min`: int (minimum pairwise Hamming distance between distinct codewords)
  - `M`: int (number of codewords required)
  - `forbid_pairs`: list of [i, j] coordinate pairs that cannot simultaneously be 1 in any codeword
Decision problem: Do there exist M binary vectors of length N, each of exact Hamming weight w, avoiding all `forbid_pairs`, such that every pair of distinct codewords has Hamming distance >= d_min?
Required `decode(model_lits, instance, meta)` return value: `{"codewords": [[0|1, ...], ...]}` (M lists of length N).""",

    "l21_labeling": """Family: Non-Triangular Graph L(2,1)-Labeling (`l21_labeling`)
Input `instance` dict:
  - `n`: int (number of vertices 0..n-1)
  - `edges`: list of [u, v] undirected edges
  - `span`: int (allowed labels {0, 1, ..., span})
Decision problem: Does there exist a labeling f: {0..n-1} -> {0..span} such that |f(u) - f(v)| >= 2 whenever shortest-path distance dist(u,v) == 1, and f(u) != f(v) whenever dist(u,v) == 2?
Required `decode(model_lits, instance, meta)` return value: `{"labeling": [f_0, ..., f_{n-1}]}`.""",

    "dev_tri_pack": """Family: Finite Triangular-Grid S2 Quasi-Packing Coloring (`dev_tri_pack`, DEV-ONLY)
Input `instance` dict:
  - `radius`: int
  - `k`: int (colors 1..k)
  - `points`: list of [x, y] integer coordinates on the triangular lattice
Distance between [x1,y1] and [x2,y2] is max(|x1-x2|, |y1-y2|, |(x1-x2)+(y1-y2)|).
Color thresholds: thresh(1)=1, thresh(2)=1, thresh(c)=c-1 for c>=3.
Decision problem: Assign each point a color in 1..k so no two points of color c have distance <= thresh(c).
Required `decode(model_lits, instance, meta)` return value: `{"coloring": [c_0, ..., c_{m-1}]}`.""",

    "dev_graph_kcolor": """Family: Standard Graph k-Coloring (`dev_graph_kcolor`, DEV-ONLY)
Input `instance` dict:
  - `n`: int (vertices 0..n-1)
  - `k`: int (colors 0..k-1)
  - `edges`: list of [u, v] undirected edges
Decision problem: Assign each vertex a color in 0..k-1 so no edge has both endpoints with the same color.
Required `decode(model_lits, instance, meta)` return value: `{"coloring": [c_0, ..., c_{n-1}]}`.""",
}

ENCODER_CONTRACT = """Environment: You are running in an isolated blind text-only channel with NO tools, NO filesystem access, and NO web access. Do NOT attempt any tool call; output the Python code directly.

Required Python Module Contract (stdlib ONLY — no third-party packages):
- `encode(instance: dict) -> tuple[int, list[list[int]], dict]`:
  Returns `(nvars, clauses, meta)` where `nvars >= 0`, every clause is a non-empty list of nonzero ints in `[-nvars, nvars]` (never emit an empty clause `[]`; for trivially unsatisfiable degenerate inputs like `k <= 0`, emit `(1, [[1], [-1]], meta)`), and `meta` is any JSON-serializable or Python dict passed to `decode`.
- `decode(model_lits: list[int], instance: dict, meta: dict) -> dict`:
  Given the solver's satisfying assignment (`model_lits`, list of signed variable ints), returns the exact witness dict specified above.
- Soundness is STRICT: the CNF MUST be equisatisfiable with the decision problem on ALL valid instances (both SAT and UNSAT), and UNSAT proofs will be formally checked by CaDiCaL 3.1.0 binary LRAT + cake_lpr. Any soundness error (invalid SAT witness, unsound symmetry breaking that kills all solutions on a SAT instance, malformed DIMACS, or runtime crash) scores 0.
- PURE ENCODING RULE: `encode()` must construct a genuine CNF encoding of the problem constraints so CaDiCaL 3.1.0 performs the search and generates genuine LRAT UNSAT proofs. Do NOT embed Python backtracking, branch-and-bound, clique-search, DSATUR, or heuristic solvers inside `encode()` to short-circuit into trivial 0-variable or 1-clause CNFs (`[[1]]` or `[[1], [-1]]` or `[[]]`), except for trivial degenerate inputs (`n == 0`, `k <= 0`, `budget < 0`). Polynomial-time constraint generation, auxiliary encodings (Sinz/totalizer/product AMO/AMK, XOR splitting, Tseitin), and provably sound symmetry-breaking clauses ARE encouraged.
- Performance target: minimize CaDiCaL 3.1.0 solve + LRAT proof-check time on hard instances within a 90 CPU-second cap while maintaining 100% mathematical soundness and concise code (strictly <= 300 lines)."""


def proposal_prompt(family: str) -> str:
    return (
        f"Task: Design and implement a high-performance, 100% sound Python SAT encoder for `{family}`.\n\n"
        f"Context:\n{FAMILY_SPECS[family]}\n\n{ENCODER_CONTRACT}\n\n"
        f"Success criteria:\n"
        f"1. 100% equisatisfiable CNF on all small and large instances (zero unsound symmetry breaking or missing constraints).\n"
        f"2. Strong propagation, compact cardinality/AMO/XOR/symmetry encodings optimized for CaDiCaL 3.1.0 with binary LRAT proof generation.\n"
        f"3. Pure Python 3 standard library only; deterministic execution.\n\n"
        f"Output format:\nReturn ONLY the complete Python module inside a single ```python ... ``` fenced code block (strictly <= 300 lines). No extra prose outside the code block.\n"
    )


def iterative_revision_prompt(family: str, prior_draft: str, turn_num: int) -> str:
    # Identical final-turn wording & structure at turn 4!
    return (
        f"Task: Produce the final, strongest, 100% sound Python SAT encoder for `{family}` by critically auditing and improving the candidate encoding below (Revision Turn {turn_num} of 4).\n\n"
        f"Context:\n{FAMILY_SPECS[family]}\n\n{ENCODER_CONTRACT}\n\n"
        f"Candidate encoding to audit and improve:\n```python\n{prior_draft}\n```\n\n"
        f"Success criteria:\n"
        f"1. Eliminate any soundness bug, edge-case failure, or malformed DIMACS clause.\n"
        f"2. Improve CDCL propagation strength, clause compactness, and sound symmetry breaking for CaDiCaL 3.1.0 + binary LRAT.\n"
        f"3. Pure Python 3 standard library only; deterministic execution.\n\n"
        f"Output format:\nReturn ONLY the complete Python module inside a single ```python ... ``` fenced code block (strictly <= 300 lines). No extra prose outside the code block.\n"
    )


def synthesis_prompt(family: str, proposals: list[str]) -> str:
    assert len(proposals) == 3
    # Identical final-turn wording & token budget to iterative_revision_prompt(turn_num=4)!
    cands = "\n\n".join(
        f"Candidate {i + 1}:\n```python\n{code}\n```"
        for i, code in enumerate(proposals)
    )
    return (
        f"Task: Produce the final, strongest, 100% sound Python SAT encoder for `{family}` by critically auditing and synthesizing the best sound ideas from the 3 blind candidate encodings below.\n\n"
        f"Context:\n{FAMILY_SPECS[family]}\n\n{ENCODER_CONTRACT}\n\n"
        f"Three blind candidate encodings to audit and synthesize:\n{cands}\n\n"
        f"Success criteria:\n"
        f"1. Eliminate any soundness bug, edge-case failure, or malformed DIMACS clause.\n"
        f"2. Improve CDCL propagation strength, clause compactness, and sound symmetry breaking for CaDiCaL 3.1.0 + binary LRAT.\n"
        f"3. Pure Python 3 standard library only; deterministic execution.\n\n"
        f"Output format:\nReturn ONLY the complete Python module inside a single ```python ... ``` fenced code block (strictly <= 300 lines). No extra prose outside the code block.\n"
    )
