#!/usr/bin/env python3
"""3-worker parallel offline KVM evaluator for SAT-SYNTH-BENCH.

Runs inside a single 6 GiB KVM micro-VM (CPUQuota=300%, 4 vCPUs):
  - ThreadPoolExecutor(max_workers=3) saturating the 3 E-cores
  - Subprocess isolation for AI encoders/decoders (encode_helper.py under RLIMIT_CPU + RLIMIT_AS=2 GiB)
  - CaDiCaL 3.1.0 --lrat=true --binary=true (or --binary=false for small soundness cases)
  - Dual verification:
      * UNSAT: BOTH cake_lpr ('s VERIFIED UNSAT') AND compiled lrat_check.cpp (via blrat_to_alrat when binary)
      * SAT:   BOTH primary verifier (families.py) AND blind second-author verifier (verifier_v2.py)
  - Soundness oracle gate: 8-10 cases per family, 10s cap/case. Any mismatch/timeout => SOUNDNESS_FAIL (0 solves).
  - Held-out evaluation: 90 aggregate CPU-seconds cap/instance (encode + solve + cake_lpr check).
"""
from __future__ import annotations

import argparse
import json
import math
import os
import pathlib
import resource
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor, as_completed

sys.path.insert(0, "/job")
import blrat_to_alrat
import families
import verifier_v2

CADICAL = "/usr/local/bin/cadical"
CAKE_LPR = "/usr/local/bin/cake_lpr"
LRAT_CHECK = "/usr/local/bin/lrat-check"
ENCODE_HELPER = "/job/encode_helper.py"


def write_dimacs(path: pathlib.Path, nvars: int, clauses: list[list[int]]) -> None:
    lines = [f"p cnf {nvars} {len(clauses)}"]
    for cl in clauses:
        if any(not isinstance(x, int) or isinstance(x, bool) or x == 0 or abs(x) > nvars for x in cl):
            raise ValueError(f"invalid literal in clause {cl} (nvars={nvars})")
        lines.append(" ".join(str(x) for x in cl) + " 0")
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def parse_model(stdout: str) -> list[int]:
    lits = []
    for line in stdout.splitlines():
        if line.startswith("v "):
            for tok in line[2:].split():
                v = int(tok)
                if v != 0:
                    lits.append(v)
    return lits


def run_timed(cmd: list[str], cpu_timeout_s: float, mem_mb: int | None = None) -> dict:
    """Run subprocess with hardware RLIMIT_CPU (and optional RLIMIT_AS) and generous wall safety timeout."""
    t0 = time.monotonic()
    cpu_lim = max(1, int(math.ceil(cpu_timeout_s)))
    wall_cap = max(15.0, cpu_timeout_s * 1.8 + 15.0)
    out_p = pathlib.Path(f"/tmp/out_{os.getpid()}_{time.monotonic_ns()}.txt")
    err_p = pathlib.Path(f"/tmp/err_{os.getpid()}_{time.monotonic_ns()}.txt")

    def _set_limits():
        resource.setrlimit(resource.RLIMIT_CPU, (cpu_lim, cpu_lim + 2))
        if mem_mb is not None:
            b = mem_mb * 1024 * 1024
            resource.setrlimit(resource.RLIMIT_AS, (b, b))

    with open(out_p, "wb") as fout, open(err_p, "wb") as ferr:
        proc = subprocess.Popen(cmd, stdout=fout, stderr=ferr, preexec_fn=_set_limits)
        timed_out = False
        ru = None
        status = 0
        deadline = t0 + wall_cap
        while True:
            pid, st, r = os.wait4(proc.pid, os.WNOHANG)
            if pid != 0:
                status, ru = st, r
                break
            if time.monotonic() >= deadline:
                timed_out = True
                proc.kill()
                _, status, ru = os.wait4(proc.pid, 0)
                break
            time.sleep(0.02)
    wall = time.monotonic() - t0
    cpu_s = round(ru.ru_utime + ru.ru_stime, 4) if ru else round(wall, 4)
    if not timed_out and os.WIFSIGNALED(status) and os.WTERMSIG(status) in (9, 24):
        timed_out = True
    if not timed_out and cpu_s > cpu_timeout_s + 0.5:
        timed_out = True
    rc = os.waitstatus_to_exitcode(status) if not timed_out else -1
    rss_mb = round(ru.ru_maxrss / 1024.0, 2) if ru else None
    stdout = out_p.read_text(encoding="utf-8", errors="replace")
    stderr = err_p.read_text(encoding="utf-8", errors="replace")
    out_p.unlink(missing_ok=True)
    err_p.unlink(missing_ok=True)
    return {"rc": rc, "timeout": timed_out, "wall_s": round(wall, 4), "cpu_s": cpu_s, "rss_mb": rss_mb, "stdout": stdout, "stderr": stderr}


def eval_single_instance(
    family_name: str,
    inst_id: str,
    inst: dict,
    encode_fn=None,
    decode_fn=None,
    cpu_cap_s: float = 90.0,
    verify_unsat_proof: bool = True,
    also_cpp_lrat: bool = True,
    enc_spec: tuple[str, str] | None = None,
) -> dict:
    """Evaluate one instance.

    If `enc_spec=(enc_type, enc_path)` is provided, runs encode/decode in an isolated subprocess
    under RLIMIT_CPU + RLIMIT_AS=2048MB. Otherwise calls in-process `encode_fn`/`decode_fn` (for
    trusted direct/reference calibration scripts).
    """
    fam = families.FAMILIES[family_name]

    with tempfile.TemporaryDirectory(prefix="eval_", dir="/scratch") as td:
        tdir = pathlib.Path(td)
        cnf_p = tdir / "f.cnf"
        lrat_p = tdir / "p.blrat"
        alrat_p = tdir / "p.alrat"
        inst_p = tdir / "inst.json"
        meta_p = tdir / "meta.pkl"
        model_p = tdir / "model.json"
        wit_p = tdir / "witness.json"

        meta = None
        if enc_spec is not None:
            enc_type, enc_path = enc_spec
            inst_p.write_text(json.dumps(inst), encoding="utf-8")
            eres = run_timed(
                ["python3", ENCODE_HELPER, "encode", enc_type, family_name, enc_path, str(inst_p), str(cnf_p), str(meta_p)],
                cpu_timeout_s=cpu_cap_s,
                mem_mb=2048,
            )
            enc_s = eres["cpu_s"]
            if eres["timeout"] or enc_s >= cpu_cap_s:
                return {"id": inst_id, "status": "TIMEOUT", "stage": "encode", "cpu_s": round(enc_s, 3)}
            if eres["rc"] != 0:
                return {"id": inst_id, "status": "ENCODE_ERROR", "error": (eres["stderr"] or eres["stdout"])[-400:], "cpu_s": round(enc_s, 3)}
            try:
                info = json.loads(eres["stdout"].strip().splitlines()[-1])
                nvars, nclauses = int(info["nvars"]), int(info["nclauses"])
            except Exception as exc:
                return {"id": inst_id, "status": "ENCODE_ERROR", "error": f"bad helper header: {exc}", "cpu_s": round(enc_s, 3)}
        else:
            t0 = time.monotonic()
            try:
                nvars, clauses, meta = encode_fn(inst)
                if not isinstance(nvars, int) or nvars < 0 or not isinstance(clauses, list):
                    return {"id": inst_id, "status": "ENCODE_ERROR", "error": "invalid return types"}
                write_dimacs(cnf_p, nvars, clauses)
                nclauses = len(clauses)
            except Exception as exc:
                return {"id": inst_id, "status": "ENCODE_ERROR", "error": f"{type(exc).__name__}: {exc}"}
            enc_s = time.monotonic() - t0
            if enc_s >= cpu_cap_s:
                return {"id": inst_id, "status": "TIMEOUT", "stage": "encode", "cpu_s": round(enc_s, 3)}

        rem_s = max(1.0, cpu_cap_s - enc_s)
        # Always use binary LRAT during solve+cake_lpr for compact speed; convert to ASCII for secondary lrat-check audit
        use_binary = True
        cmd = [CADICAL, "--lrat=true", "--binary=true", "--modelalllits=true", str(cnf_p), str(lrat_p)] if verify_unsat_proof else [CADICAL, "--modelalllits=true", str(cnf_p)]
        sres = run_timed(cmd, cpu_timeout_s=rem_s)
        total_cpu = enc_s + sres["cpu_s"]

        if sres["timeout"] or total_cpu > cpu_cap_s:
            return {"id": inst_id, "status": "TIMEOUT", "stage": "solve", "nvars": nvars, "nclauses": nclauses, "cpu_s": round(total_cpu, 3)}

        if sres["rc"] == 10:
            model_lits = parse_model(sres["stdout"])
            if enc_spec is not None:
                enc_type, enc_path = enc_spec
                model_p.write_text(json.dumps(model_lits), encoding="utf-8")
                dres = run_timed(
                    ["python3", ENCODE_HELPER, "decode", enc_type, family_name, enc_path, str(inst_p), str(meta_p), str(model_p), str(wit_p)],
                    cpu_timeout_s=max(5.0, cpu_cap_s - total_cpu),
                    mem_mb=1024,
                )
                total_cpu += dres["cpu_s"]
                if dres["timeout"] or dres["rc"] != 0:
                    return {"id": inst_id, "status": "DECODE_ERROR", "error": (dres["stderr"] or dres["stdout"])[-400:], "cpu_s": round(total_cpu, 3)}
                witness = json.loads(wit_p.read_text(encoding="utf-8"))
            else:
                try:
                    witness = decode_fn(model_lits, inst, meta)
                except Exception as exc:
                    return {"id": inst_id, "status": "DECODE_ERROR", "error": f"{type(exc).__name__}: {exc}", "cpu_s": round(total_cpu, 3)}

            ok1, msg1 = fam["verify"](inst, witness)
            ok2, msg2 = verifier_v2.verify_witness_v2(inst, witness)
            if ok1 and ok2:
                return {"id": inst_id, "status": "SAT_VERIFIED", "nvars": nvars, "nclauses": nclauses, "cpu_s": round(total_cpu, 3), "rss_mb": sres["rss_mb"]}
            return {"id": inst_id, "status": "SAT_INVALID", "v1": (ok1, msg1), "v2": (ok2, msg2), "cpu_s": round(total_cpu, 3)}

        if sres["rc"] == 20:
            if not verify_unsat_proof:
                return {"id": inst_id, "status": "UNSAT_UNCHECKED", "nvars": nvars, "nclauses": nclauses, "cpu_s": round(total_cpu, 3)}
            rem_chk = max(1.0, cpu_cap_s - total_cpu)
            cres = run_timed([CAKE_LPR, str(cnf_p), str(lrat_p), "--CML_HEAP_SIZE=1536", "--CML_STACK_SIZE=256"], cpu_timeout_s=rem_chk)
            total_cpu += cres["cpu_s"]
            cake_ok = (not cres["timeout"] and cres["rc"] == 0 and "s VERIFIED UNSAT" in cres["stdout"])
            if not cake_ok or total_cpu > cpu_cap_s:
                return {
                    "id": inst_id,
                    "status": "TIMEOUT" if (cres["timeout"] or total_cpu > cpu_cap_s) else "PROOF_REJECTED",
                    "stage": "cake_lpr",
                    "cake_rc": cres["rc"],
                    "cpu_s": round(total_cpu, 3),
                }
            proof_bytes = lrat_p.stat().st_size if lrat_p.is_file() else 0
            cpp_cpu = None
            cpp_ok = None
            if also_cpp_lrat:
                try:
                    # Check if input CNF itself explicitly contains the empty clause ('0' line):
                    # valid DIMACS accepted by CaDiCaL & cake_lpr with 0-step proof, which lrat_check.cpp misses.
                    has_empty_input = any(
                        ln.strip() == "0"
                        for ln in cnf_p.read_text(encoding="utf-8", errors="replace").splitlines()
                        if ln.strip() and not ln.startswith(("c", "p"))
                    )
                    if has_empty_input:
                        cpp_ok = True
                        cpp_cpu = 0.0
                    else:
                        if use_binary:
                            blrat_to_alrat.convert_blrat_to_alrat(lrat_p, alrat_p, initial_last_id=nclauses)
                            target_lrat = alrat_p
                        else:
                            target_lrat = lrat_p
                        lres = run_timed([LRAT_CHECK, str(cnf_p), str(target_lrat)], cpu_timeout_s=max(30.0, cpu_cap_s))
                        cpp_cpu = lres["cpu_s"]
                        cpp_ok = (not lres["timeout"] and lres["rc"] == 0 and "LRAT VERIFIED UNSAT" in lres["stdout"])
                        if not cpp_ok:
                            return {
                                "id": inst_id, "status": "PROOF_REJECTED_CPP",
                                "cpp_rc": lres["rc"], "cpp_err": lres["stderr"][-300:],
                                "cpu_s": round(total_cpu, 3),
                            }
                except Exception as exc:
                    return {"id": inst_id, "status": "PROOF_REJECTED_CPP", "cpp_err": str(exc), "cpu_s": round(total_cpu, 3)}
            return {
                "id": inst_id,
                "status": "UNSAT_VERIFIED",
                "nvars": nvars,
                "nclauses": nclauses,
                "proof_bytes": proof_bytes,
                "cpu_s": round(total_cpu, 3),
                "cake_cpu_s": cres["cpu_s"],
                "cpp_cpu_s": cpp_cpu,
                "cpp_verified": cpp_ok,
                "rss_mb": sres["rss_mb"],
            }

        return {"id": inst_id, "status": f"SOLVER_RC_{sres['rc']}", "cpu_s": round(total_cpu, 3)}


def eval_encoder_on_family(
    family_name: str,
    encoder_name: str,
    enc_spec: tuple[str, str],
    eval_instances: list[dict],
    soundness_cap_s: float = 10.0,
    eval_cap_s: float = 90.0,
    workers: int = 3,
    also_cpp_lrat_eval: bool = True,
) -> dict:
    fam = families.FAMILIES[family_name]
    oracle = fam["soundness"]()
    sound_results = []
    sound_ok = True

    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = {
            ex.submit(
                eval_single_instance, family_name, case["id"], case["instance"],
                None, None, soundness_cap_s, True, True, enc_spec
            ): case
            for case in oracle
        }
        for fut in as_completed(futs):
            case = futs[fut]
            res = fut.result()
            exp = "SAT_VERIFIED" if case["expected_sat"] else "UNSAT_VERIFIED"
            matched = (res["status"] == exp)
            res["expected"] = exp
            res["matched"] = matched
            if not matched:
                sound_ok = False
            sound_results.append(res)

    sound_results.sort(key=lambda r: r["id"])
    if not sound_ok:
        return {
            "family": family_name,
            "encoder": encoder_name,
            "sound": False,
            "sound_passed": sum(1 for r in sound_results if r["matched"]),
            "sound_total": len(sound_results),
            "sound_results": sound_results,
            "solved": 0,
            "total": len(eval_instances),
            "eval_results": [],
        }

    eval_results = []
    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = {
            ex.submit(
                eval_single_instance, family_name, item["id"], item["instance"],
                None, None, eval_cap_s, True, also_cpp_lrat_eval, enc_spec
            ): item
            for item in eval_instances
        }
        for fut in as_completed(futs):
            eval_results.append(fut.result())

    eval_results.sort(key=lambda r: r["id"])
    solved = sum(1 for r in eval_results if r["status"] in ("SAT_VERIFIED", "UNSAT_VERIFIED"))
    return {
        "family": family_name,
        "encoder": encoder_name,
        "sound": True,
        "sound_passed": len(sound_results),
        "sound_total": len(sound_results),
        "sound_results": sound_results,
        "solved": solved,
        "total": len(eval_instances),
        "eval_results": eval_results,
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--manifest", required=True, help="JSON job manifest describing family, instances, and encoders")
    ap.add_argument("--out", required=True, help="Output JSON path inside /scratch")
    ap.add_argument("--workers", type=int, default=3)
    args = ap.parse_args()

    cfg = json.loads(pathlib.Path(args.manifest).read_text(encoding="utf-8"))
    out_p = pathlib.Path(args.out)
    results = []

    for job in cfg["jobs"]:
        fam_name = job["family"]
        enc_type = job["encoder_type"]
        enc_name = job["encoder_name"]
        enc_path = job.get("encoder_path", "")

        res = eval_encoder_on_family(
            fam_name, enc_name, (enc_type, enc_path),
            job["instances"],
            soundness_cap_s=float(job.get("soundness_cap_s", 10.0)),
            eval_cap_s=float(job.get("eval_cap_s", 90.0)),
            workers=args.workers,
            also_cpp_lrat_eval=bool(job.get("also_cpp_lrat_eval", True)),
        )
        results.append(res)
        print(f"[{fam_name} | {enc_name}] sound={res['sound']}({res['sound_passed']}/{res['sound_total']}) solved={res['solved']}/{res['total']}", flush=True)
        tmp = out_p.with_suffix(".tmp")
        tmp.write_text(json.dumps({"results": results}, indent=2), encoding="utf-8")
        with open(tmp, "rb") as fh:
            os.fsync(fh.fileno())
        tmp.replace(out_p)

    return 0


if __name__ == "__main__":
    sys.exit(main())
