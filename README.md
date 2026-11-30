# SAT-SYNTH-BENCH — Controlled Multi-Model SAT Encoding Synthesis Benchmark

> **Status:** Locally frozen protocol (not externally preregistered). Hydrated after all `216/216` core scored slots completed (`0` fallbacks) and all `66` scored encoders completed offline KVM evaluation (`64` sound encoders run on all `60` post-collection held-out instances; `2` encoders failed soundness and received score `0` per protocol; `49/60` held-out instances achieved at least one verified solve and `11/60` timed out across all sound encoders).

- **Canonical Protocol SHA-256:** `6de8615cfd3bee9747b2565cc71764340ba08d11fe63546b077cd298fee12750`
- **All-Arm Transcripts SHA-256:** `4922ae8b91e5e5b1ac8d1d8d5d628e16f9039cd225767bcb32a58f3023724225`
- **Derived Cryptographic Held-Out Seed:** `a0c644fa7bae32d52848dec6f44a9068509508dd7ff3e19f75bb0d1881d37c18`
- **Pre-Scoring Dev-Selected Best Provider:** `neon`
- **Conjunctive Joint-Win Outcome:** **DID NOT MEET** the pre-specified conjunctive joint-win criterion (reported identically under the locally frozen protocol)

## Protocol Deviations
1. `2026-11-27 01:18 ET` — Disclosed rerun of 2 OAuth-only zero-byte login failures (`list_coloring__neon__samefam_blind__c1_neon`, `c2_neon`); original transcripts preserved untouched.
2. `2026-11-27 07:43 ET` — Pacing-only daily dispatch cap lift #1 (`35/day` -> `108/day`) via external non-hashed wrapper after freeze integrity check passed; total cap (`252`), prompts, models, and firewall untouched.
3. `2026-11-27 08:45 ET` — Pre-data unrounded rational analysis amendment (`fractions.Fraction` through all 64 sign flips; rounding for display only).
4. `2026-11-27 10:25 ET / 12:54 ET` — Pacing-only daily dispatch cap lift #2 via external non-hashed wrapper after `108/day` pass exited cleanly; total cap (`252`), Claude cap (`84`), prompts, models, blackout, and hard quota pause untouched.
5. `2026-11-27 17:02 ET -> 2026-11-29 20:28 ET` — Hard Pause (`rc=75`) triggered on Claude Fable 5.2 rate limit at `173/216` resolved; halted immediately until owner confirmed quota reset and live `claude-fable-5-2` smoke check passed, then resumed cleanly to `216/216` (`0` fallback-served encoders, `232/252` total attempts, `77/84` Claude attempts).
6. `2026-11-30 01:08 ET` — Operational-only overnight blackout override (`01:25–04:00 ET`) authorized for remaining offline `expB_eval` KVM chunks (lane cap raised to `30.0` CPU-hrs within the `100.0` cumulative ceiling, preserving all host RAM, latency p95, and sandbox isolation guards); zero changes to `PROTOCOL_FREEZE.json`, `9/9` hashed files, held-out instances, verifiers, `90 CPU-s` cap, or statistical analysis.

## Manuscript
- **Compiled PDF:** [`paper/main.pdf`](paper/main.pdf)
- **LaTeX Source & Bibliography:** [`paper/main.tex`](paper/main.tex), [`paper/references.bib`](paper/references.bib)

### Abstract
Does combining blind proposals from three distinct frontier language-model families outperform matched-budget single-family diversity or iterative self-revision when synthesizing combinatorial SAT encodings? Under a locally frozen, zero-leakage protocol across six unseen combinatorial families and three pinned models (`claude-fable-5-2`, `gpt-6.2-sol`, `gemini-4-neon-high`), all 216/216 scored generation slots completed with 0 fallbacks and 64/66 sound encoders were evaluated inside an offline KVM sandbox using `CaDiCaL 3.1.0`, dual `SAT` witness checks, and dual `UNSAT` proof checking (`cake_lpr` + `lrat-check`). `triharness_3fam` achieved the highest three-provider mean solve rate (`76.11%` vs `65.56%` `samefam_blind`, `66.11%` `single_iterative`, `45.00%` `reference`, `30.00%` `direct`) and was the only arm with `18/18` (`100%`) soundness, yet did not clear the pre-specified conjunctive statistical criterion (`>= +10.0` pp and exact one-sided `p < 0.05` across all four co-primary contrasts).

## Contact
- Christopher Hamilton (`christopherhamiltonresearch@gmail.com`)

## Primary Held-Out Results (Exact Rational Arithmetic, 6 Unseen Families)

| Family | Direct | Reference | Triharness-3Fam | SameFam-Blind | Single-Iterative | Best-Dev SameFam | Best-Dev Iterative |
|---|---:|---:|---:|---:|---:|---:|---:|
| `list_coloring` | 50.0% | 50.0% | 50.0% | 50.0% | 50.0% | 50.0% | 50.0% |
| `additive_comb` | 40.0% | 40.0% | 40.0% | 40.0% | 40.0% | 40.0% | 40.0% |
| `synth_css_dist` | 10.0% | 10.0% | 66.7% | 36.7% | 40.0% | 90.0% | 100.0% |
| `clifford_cnot_synth` | 30.0% | 20.0% | 100.0% | 100.0% | 66.7% | 100.0% | 0.0% |
| `covering_const_wt` | 30.0% | 50.0% | 100.0% | 66.7% | 100.0% | 100.0% | 100.0% |
| `l21_labeling` | 20.0% | 100.0% | 100.0% | 100.0% | 100.0% | 100.0% | 100.0% |
| **Mean** | **30.00%** | **45.00%** | **76.11%** | **65.56%** | **66.11%** | **80.00%** | **65.00%** |

## Co-Primary, Sensitivity & Secondary Contrasts (`2^6 = 64` Exact Sign Flips)

| Endpoint | Exact Mean Diff | Mean Diff (pp) | One-Sided Exact `p` | Two-Sided Exact `p` | Win (>=+10.0 pp & p<0.05) |
|---|---:|---:|---:|---:|---|
| `co_primary_1a_tri_vs_samefam` | `19/180` | +10.56 | `1/4` (0.2500) | `1/2` (0.5000) | **NO** |
| `co_primary_1b_tri_vs_iterative` | `1/10` | +10.00 | `1/4` (0.2500) | `1/2` (0.5000) | **NO** |
| `co_primary_2a_tri_vs_best_dev_samefam` | `-7/180` | -3.89 | `1/1` (1.0000) | `1/1` (1.0000) | **NO** |
| `co_primary_2b_tri_vs_best_dev_iterative` | `1/9` | +11.11 | `1/2` (0.5000) | `1/1` (1.0000) | **NO** |
| `sensitivity_matched_synth_tri_vs_samefam` | `1/60` | +1.67 | `1/2` (0.5000) | `1/1` (1.0000) | **NO** |
| `sensitivity_matched_synth_tri_vs_iterative` | `1/6` | +16.67 | `1/2` (0.5000) | `1/1` (1.0000) | **NO** |
| `sensitivity_posthoc_best_sf` (`neon`) | `-7/180` | -3.89 | `1/1` (1.0000) | `1/1` (1.0000) | **NO** |
| `sensitivity_posthoc_best_iter` (`claude`/`codex`) | `17/180` | +9.44 | `1/2` (0.5000) | `1/1` (1.0000) | **NO** |
| `secondary_tri_vs_direct` | `83/180` | +46.11 | `1/16` (0.0625) | `1/8` (0.1250) | **NO** |
| `secondary_tri_vs_reference` | `14/45` | +31.11 | `1/8` (0.1250) | `1/4` (0.2500) | **NO** |

*Post-hoc empirical best-provider note:* Overall across held-out sets, `neon` was empirically highest (`136/180` across all arms; `87/120` across single-family arms; `48/60` on `samefam_blind`), matching dev selection; on `single_iterative` alone, `claude` and `codex` tied empirically at `40/60` with identical family counts `[5,4,1,10,10,10]` (ahead of `neon`'s `39/60`), still yielding a null outcome (`+9.44` pp, one-sided `p = 1/2`).

## Conflict & Sensitivity Audit
- **Voided False-UNSAT Encoders:** `0` ([])
- **Single-Arm-Only UNSAT Instances:** `0`
- **Conjunctive Joint Win (Primary):** `False`
- **Conjunctive Joint Win (Excluding Single-Arm-Only UNSAT):** `False`

## Verification & Reproducibility
Run the zero-dependency offline verifier (checks `SHA256SUMS`, `PROTOCOL_FREEZE.json`, `7/7` portable frozen scripts, `216/216` completed manifest rows -> `HELDOUT_SEED`, deterministic regeneration of all `60` held-out instances, and exact `fractions.Fraction` statistical recomputation):
```bash
python3 -O -B verify_wave3.py
```

*Verification boundary & omitted artifacts:*
- The two host-specific API dispatch scripts (`blind_runner.py`, `orchestrator.py`) contain local host paths and are omitted from this public archive while remaining attested by their exact SHA-256 digests in `PROTOCOL_FREEZE.json`.
- Raw LLM conversation transcripts, raw KVM `.blrat` proof blobs, and `dev_shootout.json` are not bundled in the lightweight Git repository; all 7 portable frozen scripts, all 216 extracted round artifacts including all 54 evaluated final `c4` encoders (`scored_encoders/`), all 60 held-out instances (`HELDOUT_INSTANCES.json`), and full evaluation receipts (`results/heldout_results.json`) are included verbatim.
- `stats_and_eval.py` is preserved unmodified at its frozen SHA-256 (floating-point implementation), whereas `verify_wave3.py` implements Deviation #3 (exact `fractions.Fraction` arithmetic).
- `PROTOCOL_FREEZE.json` is preserved byte-for-byte to maintain `protocol_sha256` and therefore retains benign local runner metadata fields (containing no secrets or credentials).

## Citation
```bibtex
@misc{hamilton2026satsynthbench,
  author       = {Christopher Hamilton},
  title        = {SAT-SYNTH-BENCH: Controlled Evaluation of Cross-Family vs. Single-Family Language-Model SAT Encoding Synthesis Under Machine-Checked Proof Oracles},
  year         = {2026},
  month        = nov,
  howpublished = {GitHub repository and Zenodo archive},
  url          = {https://github.com/hamiltoneyeinc/sat-synth-bench}
}
```

## Licensing
- **Software and verification scripts:** MIT License (see `LICENSE`).
- **Datasets, synthesized artifacts, evaluation receipts, summaries, and manuscript** (`HELDOUT_INSTANCES.json`, `transcripts_manifest.json`, `scored_encoders/`, `results/`, `paper/`): CC-BY-4.0 (see `LICENSE-DATA`).
