#!/usr/bin/env python3
"""Zero-dependency offline cryptographic and statistical verifier for SAT-SYNTH-BENCH Wave 3.

Safe under python3 -O -B (zero bare assert statements for validation).
Checks:
  1. SHA256SUMS integrity for every shipped file in this repository.
  2. PROTOCOL_FREEZE.json canonical protocol_sha256 + 7/7 shipped portable frozen harness SHA-256s.
  3. transcripts_manifest.json (216/216 resolved scored slots, 0 fallbacks) -> exact recomputed
     all_arm_transcripts_sha256 and cryptographic HELDOUT_SEED.
  4. Bit-for-bit deterministic regeneration of all 60 held-out instances from families.py +
     PROTOCOL_FREEZE.json + HELDOUT_SEED compared against HELDOUT_INSTANCES.json.
  5. Exact rational (fractions.Fraction) recomputation of all 6 families, conflict/void audit,
     2^6 = 64 exact sign-flip permutation p-values, primary + sensitivity tables, and conjunctive
     joint-win verdict compared against results/bench_exact_summary.json.
"""
from __future__ import annotations

import hashlib
import importlib.util
import itertools
import json
import pathlib
import sys
from fractions import Fraction

ROOT = pathlib.Path(__file__).resolve().parent
SCORED_FAMILIES = (
    "list_coloring",
    "additive_comb",
    "synth_css_dist",
    "clifford_cnot_synth",
    "covering_const_wt",
    "l21_labeling",
)
PROVIDERS = ("claude", "codex", "neon")
ARMS = ("triharness_3fam", "samefam_blind", "single_iterative")
PORTABLE_FROZEN_SCRIPTS = (
    "families.py",
    "verifier_v2.py",
    "prompts.py",
    "kvm_eval_worker.py",
    "encode_helper.py",
    "blrat_to_alrat.py",
    "stats_and_eval.py",
)


def fail(msg: str) -> None:
    print(f"VERIFY_FAIL: {msg}", file=sys.stderr)
    raise SystemExit(1)


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def exact_sign_flip_test(diffs: list[Fraction]) -> dict:
    if len(diffs) != 6:
        fail(f"Expected 6 family diffs, got {len(diffs)}")
    n = len(diffs)
    obs_sum = sum(diffs, Fraction(0))
    obs_mean = obs_sum / n
    ge_one = 0
    ge_two = 0
    abs_obs = abs(obs_sum)
    for signs in itertools.product((-1, 1), repeat=n):
        t_sum = sum((s * d for s, d in zip(signs, diffs)), Fraction(0))
        if t_sum >= obs_sum:
            ge_one += 1
        if abs(t_sum) >= abs_obs:
            ge_two += 1
    p_one = Fraction(ge_one, 1 << n)
    p_two = Fraction(ge_two, 1 << n)
    return {
        "n_families": n,
        "mean_diff_exact": f"{obs_mean.numerator}/{obs_mean.denominator}",
        "mean_diff_pp": round(float(obs_mean * 100), 2),
        "p_one_sided_exact": f"{p_one.numerator}/{p_one.denominator}",
        "p_one_sided_gt": float(p_one),
        "p_two_sided_exact": f"{p_two.numerator}/{p_two.denominator}",
        "p_two_sided": float(p_two),
        "meets_win_criterion": bool(obs_mean >= Fraction(1, 10) and p_one < Fraction(1, 20)),
    }


def verify_sha256sums() -> int:
    sums_path = ROOT / "SHA256SUMS"
    if not sums_path.is_file():
        fail("Missing SHA256SUMS")
    expected: dict[str, str] = {}
    for line in sums_path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        parts = line.split("  ", 1)
        if len(parts) != 2:
            fail(f"Malformed SHA256SUMS line: {line}")
        digest, rel = parts
        expected[rel] = digest
    actual_files = sorted(
        p.relative_to(ROOT).as_posix()
        for p in ROOT.rglob("*")
        if p.is_file()
        and p.name != "SHA256SUMS"
        and ".git" not in p.relative_to(ROOT).parts
        and "__pycache__" not in p.relative_to(ROOT).parts
    )
    if sorted(expected.keys()) != actual_files:
        missing = sorted(set(expected) - set(actual_files))
        extra = sorted(set(actual_files) - set(expected))
        fail(f"SHA256SUMS inventory mismatch: missing={missing[:5]} extra={extra[:5]}")
    for rel, exp_sha in expected.items():
        got = sha256_file(ROOT / rel)
        if got != exp_sha:
            fail(f"SHA256 mismatch on {rel}: expected={exp_sha} got={got}")
    return len(expected)


def main() -> int:
    n_hashed = verify_sha256sums()

    freeze = json.loads((ROOT / "PROTOCOL_FREEZE.json").read_text(encoding="utf-8"))
    body = {k: v for k, v in freeze.items() if k != "protocol_sha256"}
    calc_proto = hashlib.sha256(
        json.dumps(body, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    if calc_proto != freeze["protocol_sha256"]:
        fail(f"protocol_sha256 mismatch: calc={calc_proto} recorded={freeze['protocol_sha256']}")

    harness_hashes = freeze.get("harness_sha256", {})
    for fname in PORTABLE_FROZEN_SCRIPTS:
        fp = ROOT / fname
        if not fp.is_file():
            fail(f"Missing frozen script: {fname}")
        got = sha256_file(fp)
        if got != harness_hashes.get(fname):
            fail(f"Frozen harness SHA mismatch for {fname}: got={got} expected={harness_hashes.get(fname)}")

    manifest = json.loads((ROOT / "transcripts_manifest.json").read_text(encoding="utf-8"))
    slots = manifest.get("slots", [])
    if len(slots) != 216:
        fail(f"Expected 216 completed slots in transcripts_manifest.json, got {len(slots)}")
    bad_status = [s["call_id"] for s in slots if s.get("status") != "completed"]
    if bad_status:
        fail(f"Non-completed slot statuses in transcripts_manifest.json: {bad_status[:5]}")
    fallbacks = [s["call_id"] for s in slots if int(s.get("is_fallback", 0)) != 0]
    if fallbacks:
        fail(f"Unexpected fallback slots: {fallbacks[:5]}")
    missing_fields = [
        s["call_id"]
        for s in slots
        if not all(s.get(k) for k in ("call_id", "family", "provider", "arm", "served_model", "response_sha256"))
    ]
    if missing_fields:
        fail(f"Incomplete manifest metadata fields on: {missing_fields[:5]}")
    digest_lines = sorted(f"{s['call_id']}:{s['response_sha256']}" for s in slots)
    all_tr_sha = hashlib.sha256("\n".join(digest_lines).encode("utf-8")).hexdigest()
    derived_seed = hashlib.sha256((calc_proto + all_tr_sha).encode("utf-8")).hexdigest()
    if all_tr_sha != manifest.get("all_arm_transcripts_sha256"):
        fail("all_arm_transcripts_sha256 mismatch vs transcripts_manifest.json")
    if derived_seed != manifest.get("heldout_seed_sha256"):
        fail("heldout_seed_sha256 mismatch vs transcripts_manifest.json")

    hold = json.loads((ROOT / "HELDOUT_INSTANCES.json").read_text(encoding="utf-8"))
    if hold.get("heldout_seed_sha256") != derived_seed:
        fail("HELDOUT_INSTANCES.json seed mismatch")
    if hold.get("protocol_sha256") != calc_proto:
        fail("HELDOUT_INSTANCES.json protocol_sha256 mismatch")

    spec = importlib.util.spec_from_file_location("families_mod", ROOT / "families.py")
    if spec is None or spec.loader is None:
        fail("Could not load families.py")
    fam_mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(fam_mod)

    base_int = int(derived_seed[:16], 16)
    regen_count = 0
    for f_idx, fam_name in enumerate(SCORED_FAMILIES):
        fam = fam_mod.FAMILIES[fam_name]
        params = freeze["calibrated_params"][fam_name]
        expected_insts = hold["families"].get(fam_name, [])
        if len(expected_insts) != 10:
            fail(f"Family {fam_name}: expected 10 heldout instances, got {len(expected_insts)}")
        for i in range(10):
            s = (base_int + f_idx * 1000003 + i * 97) % (2**31 - 1)
            regen = {"id": f"{fam_name}_h{i}", "seed": s, "instance": fam["gen"](s, params)}
            if regen != expected_insts[i]:
                fail(f"Heldout instance regeneration mismatch on {fam_name}_h{i}")
            regen_count += 1
    if regen_count != 60:
        fail(f"Expected 60 regenerated instances, got {regen_count}")

    enc_dir = ROOT / "scored_encoders"
    enc_files = sorted(enc_dir.glob("*.py"))
    c4_files = sorted(enc_dir.glob("*__c4_*.py"))
    if len(enc_files) != 216 or len(c4_files) != 54:
        fail(f"Expected 216 scored_encoders/*.py (54 final c4), got {len(enc_files)} total / {len(c4_files)} c4")

    res_doc = json.loads((ROOT / "results" / "heldout_results.json").read_text(encoding="utf-8"))
    if res_doc.get("heldout_seed") != derived_seed:
        fail("heldout_results.json heldout_seed mismatch")
    if len(res_doc.get("results", [])) != 66:
        fail(f"Expected 66 evaluated encoders, got {len(res_doc.get('results', []))}")

    by_enc = {r["encoder"]: r for r in res_doc["results"]}
    best_dev = freeze["dev_best_provider_selection"]["best_single_provider_on_dev"]

    voided: set[str] = set()
    single_arm_unsat: set[tuple[str, str]] = set()
    total_ids: set[tuple[str, str]] = set()
    for fam in SCORED_FAMILIES:
        inst_statuses: dict[str, dict[str, str]] = {}
        for r in res_doc["results"]:
            if r["family"] != fam:
                continue
            for er in r.get("eval_results", []):
                total_ids.add((fam, er["id"]))
                if r.get("sound"):
                    inst_statuses.setdefault(er["id"], {})[r["encoder"]] = er["status"]
        for inst_id, smap in inst_statuses.items():
            sat_encs = [e for e, st in smap.items() if st == "SAT_VERIFIED"]
            unsat_encs = [e for e, st in smap.items() if st == "UNSAT_VERIFIED"]
            if sat_encs and unsat_encs:
                voided.update(unsat_encs)
            elif len(unsat_encs) == 1 and not sat_encs:
                single_arm_unsat.add((fam, inst_id))

    if len(total_ids) != 60:
        fail(f"Expected 60 unique held-out instances in results, got {len(total_ids)}")

    def enc_frac(enc_name: str, drop_single: bool = False) -> Fraction:
        r = by_enc.get(enc_name)
        if r is None:
            fail(f"Missing encoder result: {enc_name}")
        tot = int(r["total"])
        if tot <= 0:
            fail(f"Invalid total={tot} for {enc_name}")
        if not r.get("sound") or enc_name in voided:
            return Fraction(0, tot)
        solved = 0
        for er in r.get("eval_results", []):
            st = er["status"]
            if st == "SAT_VERIFIED":
                solved += 1
            elif st == "UNSAT_VERIFIED":
                if drop_single and (r["family"], er["id"]) in single_arm_unsat:
                    continue
                solved += 1
        return Fraction(solved, tot)

    def compute_exact(drop_single: bool = False) -> dict:
        rows = []
        raw_series: dict[str, list[Fraction]] = {
            k: []
            for k in (
                "triharness_3fam",
                "samefam_blind",
                "single_iterative",
                "best_dev_tri",
                "best_dev_samefam",
                "best_dev_iterative",
                "direct",
                "reference",
            )
        }
        for fam in SCORED_FAMILIES:
            arm_fracs: dict[str, list[Fraction]] = {a: [] for a in ARMS}
            best_vals: dict[str, Fraction] = {}
            for synth in PROVIDERS:
                for a in ARMS:
                    cid = f"{fam}__{synth}__{a}__c4_{synth}"
                    fval = enc_frac(cid, drop_single=drop_single)
                    arm_fracs[a].append(fval)
                    if synth == best_dev:
                        best_vals[a] = fval
            tri_m = sum(arm_fracs["triharness_3fam"], Fraction(0)) / 3
            sf_m = sum(arm_fracs["samefam_blind"], Fraction(0)) / 3
            it_m = sum(arm_fracs["single_iterative"], Fraction(0)) / 3
            d_m = enc_frac(f"{fam}__direct", drop_single=drop_single)
            r_m = enc_frac(f"{fam}__reference", drop_single=drop_single)

            raw_series["triharness_3fam"].append(tri_m)
            raw_series["samefam_blind"].append(sf_m)
            raw_series["single_iterative"].append(it_m)
            raw_series["best_dev_tri"].append(best_vals["triharness_3fam"])
            raw_series["best_dev_samefam"].append(best_vals["samefam_blind"])
            raw_series["best_dev_iterative"].append(best_vals["single_iterative"])
            raw_series["direct"].append(d_m)
            raw_series["reference"].append(r_m)
            rows.append(
                {
                    "family": fam,
                    "direct_pct": round(float(d_m * 100), 1),
                    "reference_pct": round(float(r_m * 100), 1),
                    "triharness_3fam_pct": round(float(tri_m * 100), 1),
                    "samefam_blind_pct": round(float(sf_m * 100), 1),
                    "single_iterative_pct": round(float(it_m * 100), 1),
                    "best_dev_samefam_pct": round(float(best_vals["samefam_blind"] * 100), 1),
                    "best_dev_iterative_pct": round(float(best_vals["single_iterative"] * 100), 1),
                }
            )

        def contrast(k1: str, k2: str) -> dict:
            return exact_sign_flip_test([a - b for a, b in zip(raw_series[k1], raw_series[k2])])

        endpoints = {
            "co_primary_1a_tri_vs_samefam": contrast("triharness_3fam", "samefam_blind"),
            "co_primary_1b_tri_vs_iterative": contrast("triharness_3fam", "single_iterative"),
            "co_primary_2a_tri_vs_best_dev_samefam": contrast("triharness_3fam", "best_dev_samefam"),
            "co_primary_2b_tri_vs_best_dev_iterative": contrast("triharness_3fam", "best_dev_iterative"),
            "sensitivity_matched_synth_tri_vs_samefam": contrast("best_dev_tri", "best_dev_samefam"),
            "sensitivity_matched_synth_tri_vs_iterative": contrast("best_dev_tri", "best_dev_iterative"),
            "secondary_tri_vs_direct": contrast("triharness_3fam", "direct"),
            "secondary_tri_vs_reference": contrast("triharness_3fam", "reference"),
        }
        joint_win = all(
            endpoints[k]["meets_win_criterion"]
            for k in (
                "co_primary_1a_tri_vs_samefam",
                "co_primary_1b_tri_vs_iterative",
                "co_primary_2a_tri_vs_best_dev_samefam",
                "co_primary_2b_tri_vs_best_dev_iterative",
            )
        )
        overall_means_pct = {
            k: round(float((sum(v, Fraction(0)) / len(v)) * 100), 2) for k, v in raw_series.items()
        }
        return {
            "per_family": rows,
            "overall_means_pct": overall_means_pct,
            "endpoints": endpoints,
            "conjunctive_joint_win": joint_win,
        }

    recomputed = {
        "protocol_sha256": calc_proto,
        "all_arm_transcripts_sha256": all_tr_sha,
        "heldout_seed": derived_seed,
        "registration_status": freeze["registration_status"],
        "best_dev_provider": best_dev,
        "voided_false_unsat_encoders": sorted(voided),
        "single_arm_only_unsat_count": len(single_arm_unsat),
        "primary_analysis": compute_exact(drop_single=False),
        "sensitivity_without_single_arm_unsat": compute_exact(drop_single=True),
    }

    shipped = json.loads((ROOT / "results" / "bench_exact_summary.json").read_text(encoding="utf-8"))
    if recomputed != shipped:
        fail("Exact Fraction recomputation differs from results/bench_exact_summary.json")

    sound_ran = sum(1 for r in res_doc["results"] if r.get("sound") and len(r.get("eval_results", [])) == 10)
    unsound_zero = sum(1 for r in res_doc["results"] if not r.get("sound") and len(r.get("eval_results", [])) == 0)
    if sound_ran + unsound_zero != 66:
        fail(f"Unexpected soundness/eval partition: sound_ran={sound_ran} unsound_zero={unsound_zero}")
    solved_instances = len({
        (r["family"], er["id"])
        for r in res_doc["results"]
        if r.get("sound")
        for er in r.get("eval_results", [])
        if er["status"] in ("SAT_VERIFIED", "UNSAT_VERIFIED")
    })

    print(
        json.dumps(
            {
                "status": "VERIFY_WAVE3_PASS",
                "sha256sums_verified": n_hashed,
                "portable_frozen_scripts_verified": len(PORTABLE_FROZEN_SCRIPTS),
                "completed_manifest_slots": 216,
                "fallbacks": 0,
                "regenerated_heldout_instances": regen_count,
                "scored_encoders": 66,
                "sound_encoders_evaluated_on_heldout": sound_ran,
                "unsound_encoders_scored_zero": unsound_zero,
                "heldout_instances_with_verified_solve": solved_instances,
                "voided_false_unsat_encoders": len(voided),
                "single_arm_only_unsat_count": len(single_arm_unsat),
                "primary_conjunctive_joint_win": recomputed["primary_analysis"]["conjunctive_joint_win"],
                "sensitivity_conjunctive_joint_win": recomputed["sensitivity_without_single_arm_unsat"]["conjunctive_joint_win"],
                "protocol_sha256": calc_proto,
                "heldout_seed": derived_seed,
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
