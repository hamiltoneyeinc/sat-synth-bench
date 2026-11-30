# SAT-SYNTH-BENCH Exact Rational Statistical Summary

- **Protocol Status:** LOCALLY FROZEN PROTOCOL — NOT EXTERNALLY PREREGISTERED
- **Protocol SHA-256:** `6de8615cfd3bee9747b2565cc71764340ba08d11fe63546b077cd298fee12750`
- **All-Arm Transcripts SHA-256 (216 completed slots, 0 fallbacks):** `4922ae8b91e5e5b1ac8d1d8d5d628e16f9039cd225767bcb32a58f3023724225`
- **Derived Cryptographic Held-Out Seed:** `a0c644fa7bae32d52848dec6f44a9068509508dd7ff3e19f75bb0d1881d37c18`
- **Dev-Selected Best Single Provider:** `neon`
- **Conjunctive Joint Win (All 4 Co-Primaries >=+10.0 pp & p<0.05, exact Fraction):** **False** (without single-arm-only UNSATs: **False**)
- **Voided False-UNSAT Encoders:** 0 ([])
- **Single-Arm-Only UNSAT Instances:** 0

## Primary Family Solve Rates (6 Unseen Families, 64 Sound Encoders Evaluated on 60 Held-Out Instances; 2 Unsound Scored 0)

| Family | Direct | Reference | Triharness-3Fam | SameFam-Blind | Single-Iterative | Best-Dev SameFam | Best-Dev Iterative |
|---|---:|---:|---:|---:|---:|---:|---:|
| `list_coloring` | 50.0% | 50.0% | 50.0% | 50.0% | 50.0% | 50.0% | 50.0% |
| `additive_comb` | 40.0% | 40.0% | 40.0% | 40.0% | 40.0% | 40.0% | 40.0% |
| `synth_css_dist` | 10.0% | 10.0% | 66.7% | 36.7% | 40.0% | 90.0% | 100.0% |
| `clifford_cnot_synth` | 30.0% | 20.0% | 100.0% | 100.0% | 66.7% | 100.0% | 0.0% |
| `covering_const_wt` | 30.0% | 50.0% | 100.0% | 66.7% | 100.0% | 100.0% | 100.0% |
| `l21_labeling` | 20.0% | 100.0% | 100.0% | 100.0% | 100.0% | 100.0% | 100.0% |
| **Mean** | **30.00%** | **45.00%** | **76.11%** | **65.56%** | **66.11%** | **80.00%** | **65.00%** |

## Exact Sign-Flip Permutation Tests (`2^6 = 64` Flips, Unrounded `fractions.Fraction`)

| Endpoint | Exact Mean Diff | Mean Diff (pp) | One-Sided Exact `p` | Two-Sided Exact `p` | Win (>=+10.0 pp & p<0.05) |
|---|---:|---:|---:|---:|---|
| `co_primary_1a_tri_vs_samefam` | `19/180` | +10.56 | `1/4` (0.2500) | `1/2` (0.5000) | **NO** |
| `co_primary_1b_tri_vs_iterative` | `1/10` | +10.00 | `1/4` (0.2500) | `1/2` (0.5000) | **NO** |
| `co_primary_2a_tri_vs_best_dev_samefam` | `-7/180` | -3.89 | `1/1` (1.0000) | `1/1` (1.0000) | **NO** |
| `co_primary_2b_tri_vs_best_dev_iterative` | `1/9` | +11.11 | `1/2` (0.5000) | `1/1` (1.0000) | **NO** |
| `sensitivity_matched_synth_tri_vs_samefam` | `1/60` | +1.67 | `1/2` (0.5000) | `1/1` (1.0000) | **NO** |
| `sensitivity_matched_synth_tri_vs_iterative` | `1/6` | +16.67 | `1/2` (0.5000) | `1/1` (1.0000) | **NO** |
| `secondary_tri_vs_direct` | `83/180` | +46.11 | `1/16` (0.0625) | `1/8` (0.1250) | **NO** |
| `secondary_tri_vs_reference` | `14/45` | +31.11 | `1/8` (0.1250) | `1/4` (0.2500) | **NO** |
