# SAT-SYNTH-BENCH — Controlled Evaluation of Cross-Family vs. Single-Family Language-Model SAT Encoding Synthesis Under Machine-Checked Proof Oracles

> **Status:** Locally frozen protocol (not externally preregistered). All `216/216` core scored slots completed (`0` fallbacks), and all `66` scored encoders completed offline KVM evaluation (`64` sound encoders each evaluated on the `10` held-out instances of their assigned family = `640` evaluations; `2` encoders failed soundness and received score `0` per protocol; `49/60` held-out IDs — spanning `48` distinct inputs out of `57` distinct inputs across the `60` IDs due to additive-family collisions — achieved at least one verified solve and `11/60` timed out across all sound encoders). **Confirmatory outcome: NULL** (did not meet the pre-specified conjunctive joint-win criterion).

**Author:** Christopher Hamilton (ORCID [0009-0007-5367-8615](https://orcid.org/0009-0007-5367-8615); `christopherhamiltonresearch@gmail.com`)

- **Preprint PDF (13 pages, v1.1.0):** [`paper/main.pdf`](paper/main.pdf) (SHA-256 `c17403c6e5ea9aac5ab2e602f2b196756ffe6606ba4ab54a21c210c02b302e1a`; [LaTeX source](paper/main.tex), [bibliography](paper/references.bib), [figure script](paper/make_figures.py))
- **Zenodo DOI (`v1.1.0`):** [`10.5281/zenodo.25334631`](https://doi.org/10.5281/zenodo.25334631) (evergreen concept DOI: [`10.5281/zenodo.24685681`](https://doi.org/10.5281/zenodo.24685681); historical `v1.0.0`: [`10.5281/zenodo.24685682`](https://doi.org/10.5281/zenodo.24685682))
- **Canonical Protocol SHA-256:** `6de8615cfd3bee9747b2565cc71764340ba08d11fe63546b077cd298fee12750`
- **All-Arm Transcripts SHA-256:** `4922ae8b91e5e5b1ac8d1d8d5d628e16f9039cd225767bcb32a58f3023724225`
- **Derived Held-Out Seed:** `a0c644fa7bae32d52848dec6f44a9068509508dd7ff3e19f75bb0d1881d37c18`
- **Pre-Scoring Dev-Selected Best Provider:** `neon`

## Abstract
Does combining blind proposals from three language-model families yield better SAT encoders than spending the same number of calls on one family? SAT-SYNTH-BENCH tests this question on six combinatorial families under a locally frozen protocol that was not externally preregistered. Each of three pinned models synthesizes final encoders in three four-call arms: cross-family blind proposals, single-family blind proposals, and iterative self-revision. The 60 held-out instances are derived only after all 216 model responses are hashed, and a solve counts only when two checkers accept the satisfying witness or the unsatisfiability proof. The cross-family arm has the highest mean verified solve rate, 76.11%, against 65.56% for single-family blind, 66.11% for iterative revision, 45.00% for a hand-engineered reference, and 30.00% for a direct encoding. It is also the only arm in which all 18 encoders pass the soundness suite. It nevertheless fails the pre-specified joint criterion, which requires a gain of at least 10 percentage points and an exact one-sided p < 0.05 on all four co-primary contrasts. No contrast reaches p < 0.05, and the arm trails the development-selected single-family control by 3.89 points. Ties between arms leave the six-family permutation test with little power. The confirmatory result is null, and outcomes differ sharply across final synthesizers.

## Primary Held-Out Results (Exact Rational Arithmetic, 6 Unseen Families)

| Family | Direct | Reference | Cross-family (`triharness_3fam`) | Single-family blind (`samefam_blind`) | Iterative revision (`single_iterative`) | Neon Single-family | Neon Iterative |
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

*Key forensic disclosures (detailed in `paper/main.pdf` Sections 2.1, 3.3, 4.3, 6 & Table 9):*
- Held-out input collisions: the 60 held-out IDs in `HELDOUT_INSTANCES.json` span 57 distinct inputs (`additive_comb_h0 = h8` and `h1 = h2 = h6`), so the 49 solved IDs cover 48 distinct inputs; regenerating calibration seeds `5000..5009` reproduces 8 of 10 additive held-out IDs (models never saw calibration or held-out inputs during synthesis; frozen ID-based scores are preserved unchanged).
- Across the 640 held-out evaluations of the 64 sound encoders: 74 verified SAT solves, 345 verified UNSAT solves, and 221 timeouts (217 in solving + 4 during proof checking after solving finished, including one at 90.843 CPU-s accounting for Neon single-family blind's 48 vs. 49 gap; 3 of the 221 timeouts stopped below 90.0 CPU-s at 84.917, 86.368, and 87.388 CPU-s). Minimum UNSAT support is 3 encoders (on `synth_css_dist_h1` across all 3 Neon arms and `synth_css_dist_h3` across Claude cross-family, Neon cross-family, and Neon iterative), and every UNSAT ID is supported by at least two model arms.
- The two zero-scored encoders had distinct soundness failures (Neon iterative CNOT raised an index error on three budget-1 cases; Codex single-family constant-weight returned one invalid witness on `cw_s6`; neither produced a false UNSAT). Descriptive post hoc zero-score bounds if both had solved 10/10 held-out instances: contrast 1a `+5.00 pp`, 1b `+4.44 pp`, 2b `-5.56 pp`.
- Conflict & sensitivity audit: `0` voided false-UNSAT encoders, `0` single-arm-only UNSAT instances, conjunctive joint win `False` under all primary and sensitivity analyses.

## Protocol Deviations (2026)
1. `Nov 27, 01:18 ET` — Disclosed rerun of 2 OAuth-only zero-byte login failures (`list_coloring__neon__samefam_blind__c1_neon`, `c2_neon`); original transcripts preserved untouched.
2. `Nov 27, 07:43 ET` — Pacing-only daily dispatch cap lift #1 (`35/day` -> `108/day`) via external non-hashed wrapper after freeze integrity check passed.
3. `Nov 27, 08:45 ET` — Pre-data exact rational analysis amendment (`fractions.Fraction` through all 64 sign flips; rounding for display only).
4. `Nov 27, 10:25 / 12:54 ET` — Pacing-only daily dispatch cap lift #2 via external non-hashed wrapper after `108/day` pass exited cleanly.
5. `Nov 27, 17:02 ET -> Nov 29, 20:28 ET` — Pre-specified Hard Pause (`rc=75`) on Claude Fable 5.2 rate limit at `173/216` resolved; halted until owner confirmed quota reset and live smoke check passed, then resumed cleanly to `216/216` (`0` fallbacks; `232/252` total attempts and `77/84` Claude attempts from the external run log).
6. `Nov 30, 01:08 ET` — Operational-only overnight blackout override (`01:25–04:00 ET`) for remaining offline `expB_eval` KVM chunks (budget raised to `30.0` CPU-hrs within the `100.0` cumulative ceiling, preserving all host RAM, latency p95, and sandbox isolation guards); zero changes to `PROTOCOL_FREEZE.json`, `9/9` hashed files, held-out instances, verifiers, `90.0 CPU-s` cap, or statistical analysis.

## Verification & Reproducibility
Run the zero-dependency offline verifier first (checks `SHA256SUMS`, `PROTOCOL_FREEZE.json`, `7/7` shipped frozen scripts, `216/216` manifest rows -> `HELDOUT_SEED`, deterministic regeneration of all `60` held-out instances, and exact `fractions.Fraction` recomputation of the eight archived contrasts):
```bash
python3 -O -B verify_wave3.py
```

To regenerate the two pure `Liberation Sans` vector figures (which also verify the remaining receipt counts, soundness failures, early timeouts, post hoc contrasts, and zero-score bounds) and deterministic PDF (`SOURCE_DATE_EPOCH=1797465600`):
```bash
python3 paper/make_figures.py
(cd paper && SOURCE_DATE_EPOCH=1797465600 make)
```
*(Run `verify_wave3.py` on a pristine checkout or run `(cd paper && make clean-aux)` after LaTeX compilation — do not run `make clean`, which removes `paper/main.pdf` — because `verify_wave3.py` enforces exact file-tree coverage against `SHA256SUMS`. Using a different `matplotlib` version updates producer metadata in `paper/figures/*.pdf` and may change regenerated hashes relative to `SHA256SUMS`.)*

*Verification boundary & omitted artifacts:*
- Host-specific dispatch scripts (`blind_runner.py`, `orchestrator.py`) contain local paths and are omitted while attested by SHA-256 in `PROTOCOL_FREEZE.json`.
- Raw LLM conversation transcripts, raw `.blrat` proofs, and `dev_shootout.json` are omitted; all 7 portable frozen scripts, all 216 extracted code artifacts (including all 54 final `c4` encoders), all 60 held-out instances (`HELDOUT_INSTANCES.json`), and full evaluation receipts (`results/heldout_results.json`) are included verbatim.
- `stats_and_eval.py` is preserved unmodified at its frozen SHA-256 (floating-point implementation), whereas `verify_wave3.py` implements Deviation #3 exact rational arithmetic. `PROTOCOL_FREEZE.json` is preserved byte-for-byte to preserve `protocol_sha256`.

## Release History
- **v1.1.0 (2026-12-17, `10.5281/zenodo.25334631`):** Upgrades the manuscript (`paper/main.pdf`, 13 pages) to Rule 18 house style with two pure `Liberation Sans` vector figures (`paper/make_figures.py`), full outcome table (Table 5), verified DOIs/URLs across all 11 references, synchronized title/abstract/DOIs across `README.md`, `CITATION.cff`, and `.zenodo.json`, and forensic disclosures (Table 9: exact causes of the two soundness failures, non-identifiability of proposal causality, 18/18 vs 17/18 soundness non-inference, formula-vs-instance UNSAT checker boundary, local-freeze trust boundary, three early timeouts, four proof-checking timeouts, and descriptive zero-score bounds). All v1.0.0 protocol, encoder, instance, script, and receipt files remain preserved byte-for-byte.
- **v1.0.0 (2026-11-30, `10.5281/zenodo.24685682`):** Initial public release.

## Citation
```bibtex
@misc{hamilton2026satsynthbench,
  author    = {Hamilton, Christopher},
  title     = {SAT-SYNTH-BENCH: Controlled Evaluation of Cross-Family vs. Single-Family Language-Model SAT Encoding Synthesis Under Machine-Checked Proof Oracles},
  year      = {2026},
  month     = dec,
  publisher = {Zenodo},
  version   = {1.1.0},
  doi       = {10.5281/zenodo.25334631},
  url       = {https://doi.org/10.5281/zenodo.25334631}
}
```

## Licensing
- **Software and verification scripts:** MIT License (`LICENSE`).
- **Datasets, synthesized artifacts, evaluation receipts, summaries, and manuscript** (`HELDOUT_INSTANCES.json`, `transcripts_manifest.json`, `scored_encoders/`, `results/`, `paper/`): CC-BY-4.0 (`LICENSE-DATA`).
