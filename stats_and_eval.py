#!/usr/bin/env python3
"""Pre-specified statistical evaluation for SAT-SYNTH-BENCH.

Co-primary endpoints on the 6 unseen family means via exact sign-flip permutation test
(all 2^6 = 64 sign flips, one-sided and two-sided exact p-values):
  (i)  Triharness-3Fam vs. each matched AI control (SameFam-Blind, Single-Iterative)
  (ii) Triharness-3Fam vs. the best single provider's controls (selected on dev families)
Win criterion: >= +10 pp over each AI control with exact permutation p < 0.05.

Soundness & conflict rules:
  - Any soundness oracle failure => 0 solves for that family.
  - A verified SAT witness contradicting another encoder's UNSAT voids the false-UNSAT encoder.
  - Single-arm-only UNSATs are isolated into a sensitivity table.
  - Incomplete blocks are dropped across all arms; infrastructure-missing blocks reported separately.
"""
from __future__ import annotations

import itertools
import json
import math
import pathlib
from typing import Sequence


def exact_sign_flip_permutation_test(diffs: Sequence[float]) -> dict:
    """Exact sign-flip permutation test over n paired family-mean differences."""
    n = len(diffs)
    if n == 0:
        return {"n": 0, "mean_diff": 0.0, "p_one_sided_gt": 1.0, "p_two_sided": 1.0}
    obs = sum(diffs) / n
    total = 1 << n
    ge_one = 0
    ge_two = 0
    eps = 1e-12
    for signs in itertools.product((-1.0, 1.0), repeat=n):
        stat = sum(s * d for s, d in zip(signs, diffs)) / n
        if stat >= obs - eps:
            ge_one += 1
        if abs(stat) >= abs(obs) - eps:
            ge_two += 1
    return {
        "n": n,
        "mean_diff": round(obs, 6),
        "mean_diff_pp": round(obs * 100.0, 2),
        "p_one_sided_gt": round(ge_one / total, 6),
        "p_two_sided": round(ge_two / total, 6),
        "min_achievable_one_sided_p": round(1.0 / total, 6),
        "diffs": [round(d, 4) for d in diffs],
    }


def detect_cross_arm_conflicts(instance_outcomes: dict[str, dict[str, str]]) -> dict:
    """Audit per-instance outcomes across arms for verified SAT vs UNSAT contradictions
    and single-arm-only UNSATs.

    instance_outcomes: {instance_id: {arm_key: 'SAT_VERIFIED' | 'UNSAT_VERIFIED' | 'TIMEOUT' | 'ERROR'}}
    """
    voided_arms: list[dict] = []
    single_arm_unsats: list[dict] = []
    for inst_id, arm_map in sorted(instance_outcomes.items()):
        sat_arms = [a for a, st in arm_map.items() if st == "SAT_VERIFIED"]
        unsat_arms = [a for a, st in arm_map.items() if st == "UNSAT_VERIFIED"]
        if sat_arms and unsat_arms:
            for bad in unsat_arms:
                voided_arms.append({
                    "instance_id": inst_id,
                    "voided_arm": bad,
                    "contradicted_by_verified_sat": sat_arms,
                })
        elif len(unsat_arms) == 1 and not sat_arms:
            single_arm_unsats.append({
                "instance_id": inst_id,
                "only_unsat_arm": unsat_arms[0],
            })
    return {
        "voided_false_unsats": voided_arms,
        "single_arm_only_unsats": single_arm_unsats,
    }


if __name__ == "__main__":
    # Self-test exact sign-flip math: 6/6 positive diffs => one-sided p = 1/64 = 0.015625
    t = exact_sign_flip_permutation_test([0.15, 0.12, 0.20, 0.10, 0.14, 0.18])
    assert abs(t["p_one_sided_gt"] - (1.0 / 64.0)) < 1e-9
    t_null = exact_sign_flip_permutation_test([0.05, -0.05, 0.02, -0.02, 0.0, 0.01])
    print("Self-test 6/6 positive:", t)
    print("Self-test null:", t_null)
