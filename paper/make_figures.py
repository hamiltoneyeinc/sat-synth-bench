#!/usr/bin/env python3
"""Generate Figures 1 and 2 of paper/main.tex as vector PDFs.

Run from the repository root:

    python3 paper/make_figures.py          # writes paper/figures/*.pdf
    python3 paper/make_figures.py --png    # also writes 300-DPI PNG previews

Every plotted value is read from results/bench_exact_summary.json or
results/heldout_results.json. Before drawing, the check functions recompute the
receipt-derived counts, rates, post hoc contrasts, and zero-score bounds listed in
Section 7.1 against Python constants matching the manuscript and stop on any disagreement.
Figures are drawn at their placed width (6.50 in), so font sizes print at true size.
"""
from __future__ import annotations

import argparse
import itertools
import json
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib import font_manager  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "paper" / "figures"
SUMMARY_PATH = ROOT / "results" / "bench_exact_summary.json"
HELDOUT_PATH = ROOT / "results" / "heldout_results.json"

WIDTH = 6.50  # inches: US Letter with 1 in side margins

BLACK = "#000000"
WHITE = "#ffffff"
GRID = "#5a6772"
# Okabe-Ito colors
BLUE = "#0072B2"
ORANGE = "#E69F00"
GREEN = "#009E73"
SKY = "#56B4E9"
YELLOW = "#F0E442"

FAMILIES = (
    "list_coloring", "additive_comb", "synth_css_dist",
    "clifford_cnot_synth", "covering_const_wt", "l21_labeling",
)
PROVIDERS = ("claude", "codex", "neon")
ARMS = ("triharness_3fam", "samefam_blind", "single_iterative")
BASELINES = ("direct", "reference")
VERIFIED = ("SAT_VERIFIED", "UNSAT_VERIFIED")

ARM_LABEL = {
    "triharness_3fam": "Cross-family",
    "samefam_blind": "Single-family blind",
    "single_iterative": "Iterative revision",
}
ARM_COLOR = {"triharness_3fam": BLUE, "samefam_blind": ORANGE, "single_iterative": GREEN}
PROVIDER_LABEL = {"claude": "Claude", "codex": "Codex", "neon": "Neon"}

# Numbers printed in paper/main.tex: solves out of 10 in FAMILIES order.
PAPER_COUNTS = {
    ("triharness_3fam", "claude"): (5, 4, 9, 10, 10, 10),
    ("triharness_3fam", "codex"): (5, 4, 1, 10, 10, 10),
    ("triharness_3fam", "neon"): (5, 4, 10, 10, 10, 10),
    ("samefam_blind", "claude"): (5, 4, 1, 10, 10, 10),
    ("samefam_blind", "codex"): (5, 4, 1, 10, 0, 10),
    ("samefam_blind", "neon"): (5, 4, 9, 10, 10, 10),
    ("single_iterative", "claude"): (5, 4, 1, 10, 10, 10),
    ("single_iterative", "codex"): (5, 4, 1, 10, 10, 10),
    ("single_iterative", "neon"): (5, 4, 10, 0, 10, 10),
    ("direct", ""): (5, 4, 1, 3, 3, 2),
    ("reference", ""): (5, 4, 1, 2, 5, 10),
}
# family -> (distinct SAT instances, distinct UNSAT instances)
PAPER_TRUTH = {
    "list_coloring": (0, 5), "additive_comb": (4, 0), "synth_css_dist": (0, 10),
    "clifford_cnot_synth": (0, 10), "covering_const_wt": (3, 7), "l21_labeling": (0, 10),
}
# family -> (sound encoders, SAT verified, UNSAT verified, solve timeouts, proof-check timeouts)
PAPER_OUTCOMES = {
    "list_coloring": (11, 0, 55, 55, 0),
    "additive_comb": (11, 44, 0, 66, 0),
    "synth_css_dist": (11, 0, 45, 64, 1),
    "clifford_cnot_synth": (10, 0, 85, 13, 2),
    "covering_const_wt": (10, 30, 58, 12, 0),
    "l21_labeling": (11, 0, 102, 7, 1),
}
# The four failed soundness cases: (encoder, case) -> status
PAPER_SOUNDNESS_FAILURES = {
    ("clifford_cnot_synth__neon__single_iterative__c4_neon", "cnot_s1"): "ENCODE_ERROR",
    ("clifford_cnot_synth__neon__single_iterative__c4_neon", "cnot_s2"): "ENCODE_ERROR",
    ("clifford_cnot_synth__neon__single_iterative__c4_neon", "cnot_s6"): "ENCODE_ERROR",
    ("covering_const_wt__codex__samefam_blind__c4_codex", "cw_s6"): "SAT_INVALID",
}
# Timeouts recorded below 90 CPU-seconds: (encoder, instance) -> recorded CPU-seconds
PAPER_EARLY_TIMEOUTS = {
    ("additive_comb__neon__triharness_3fam__c4_neon", "additive_comb_h5"): 86.368,
    ("additive_comb__neon__single_iterative__c4_neon", "additive_comb_h5"): 84.917,
    ("additive_comb__neon__samefam_blind__c4_neon", "additive_comb_h5"): 87.388,
}
# endpoint -> (exact mean difference, one-sided p, two-sided p)
PAPER_ENDPOINTS = {
    "co_primary_1a_tri_vs_samefam": ("19/180", "1/4", "1/2"),
    "co_primary_1b_tri_vs_iterative": ("1/10", "1/4", "1/2"),
    "co_primary_2a_tri_vs_best_dev_samefam": ("-7/180", "1/1", "1/1"),
    "co_primary_2b_tri_vs_best_dev_iterative": ("1/9", "1/2", "1/1"),
    "sensitivity_matched_synth_tri_vs_samefam": ("1/60", "1/2", "1/1"),
    "sensitivity_matched_synth_tri_vs_iterative": ("1/6", "1/2", "1/1"),
    "secondary_tri_vs_direct": ("83/180", "1/16", "1/8"),
    "secondary_tri_vs_reference": ("14/45", "1/8", "1/4"),
}

plt.rcParams.update({
    "font.family": "sans-serif",
    "font.sans-serif": ["Liberation Sans", "DejaVu Sans"],
    "mathtext.fontset": "custom",
    "mathtext.rm": "Liberation Sans",
    "mathtext.it": "Liberation Sans:italic",
    "mathtext.bf": "Liberation Sans:bold",
    "mathtext.cal": "Liberation Sans",
    "mathtext.sf": "Liberation Sans",
    "mathtext.tt": "DejaVu Sans",
    "mathtext.fallback": None,
    "font.size": 8.5,
    "axes.titlesize": 9,
    "axes.titlepad": 5,
    "axes.labelsize": 8.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.5,
    "text.color": BLACK,
    "axes.edgecolor": BLACK,
    "axes.labelcolor": BLACK,
    "xtick.color": BLACK,
    "ytick.color": BLACK,
    "axes.linewidth": 0.6,
    "xtick.major.width": 0.6,
    "ytick.major.width": 0.6,
    "xtick.major.size": 3,
    "ytick.major.size": 3,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.axisbelow": True,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})


def require(condition: bool, message: str) -> None:
    if not condition:
        raise SystemExit(f"Receipt check failed: {message}")


def as_text(value: Fraction) -> str:
    return f"{value.numerator}/{value.denominator}"


def mean(values) -> Fraction:
    values = list(values)
    return sum(values, Fraction(0)) / len(values)


def encoder_name(family: str, arm: str, provider: str) -> str:
    return f"{family}__{arm}" if arm in BASELINES else f"{family}__{provider}__{arm}__c4_{provider}"


def check_heldout(data: dict) -> dict[tuple[str, str], tuple[int, ...]]:
    """Verify the receipt-derived held-out counts listed in Section 7.1 against Python constants."""
    rows = {row["encoder"]: row for row in data["results"]}
    require(len(data["results"]) == len(rows) == 66, "66 distinct encoders")

    expected = {encoder_name(f, arm, p) for (arm, p) in PAPER_COUNTS for f in FAMILIES}
    require(set(rows) == expected, "encoder names")

    failures, early = {}, {}
    matched = cases = 0
    verdicts: dict[str, set[str]] = defaultdict(set)
    unsat_arms: dict[str, set[str]] = defaultdict(set)
    unsat_encoders: dict[str, set[str]] = defaultdict(set)
    instances: set[str] = set()
    outcomes = {family: Counter() for family in FAMILIES}
    sat_cpu, unsat_cpu = [], []
    for name, row in rows.items():
        family = row["family"]
        for case in row["sound_results"]:
            cases += 1
            matched += case["matched"]
            if not case["matched"]:
                failures[(name, case["id"])] = case["status"]
        all_matched = all(case["matched"] for case in row["sound_results"])
        require(row["sound"] is all_matched, f"{name}: soundness flag")
        evaluations = row["eval_results"]
        require(row["total"] == 10, f"{name}: ten held-out instances")
        require(len(evaluations) == (10 if row["sound"] else 0), f"{name}: evaluation count")
        require(row["solved"] == sum(e["status"] in VERIFIED for e in evaluations), f"{name}: solved")
        outcomes[family]["sound"] += row["sound"]
        arm = next(a for a in ARMS + BASELINES if f"__{a}" in name)
        for e in evaluations:
            status = e["status"]
            instances.add(e["id"])
            if status == "TIMEOUT":
                require(e["stage"] in ("solve", "cake_lpr"), f"{name}: timeout stage")
                outcomes[family][e["stage"]] += 1
                if e["cpu_s"] < 90.0:
                    early[(name, e["id"])] = e["cpu_s"]
                continue
            require(status in VERIFIED, f"{name}: unexpected status {status}")
            outcomes[family][status] += 1
            verdicts[e["id"]].add(status)
            if status == "SAT_VERIFIED":
                sat_cpu.append(e["cpu_s"])
            else:
                require(e["cpp_verified"] is True and e["cpp_cpu_s"] > 0, f"{name}: lrat-check ran")
                unsat_cpu.append(e["cpu_s"])
                unsat_arms[e["id"]].add(arm)
                unsat_encoders[e["id"]].add(name)

    require((matched, cases) == (590, 594), "590 of 594 soundness cases")
    require(failures == PAPER_SOUNDNESS_FAILURES, "the four failed soundness cases")
    require(early == PAPER_EARLY_TIMEOUTS, "the three timeouts below 90 CPU-seconds")
    require(len(instances) == 60, "60 held-out instances")
    require(all(len(v) == 1 for v in verdicts.values()), "no SAT/UNSAT conflict")
    require(all(len(set(a) & set(ARMS)) >= 2 for a in unsat_arms.values()), "each UNSAT has two model arms")
    min_enc = min(len(v) for v in unsat_encoders.values())
    require(min_enc == 3, f"min encoder support across 42 UNSAT IDs is 3, got {min_enc}")
    min_ids = sorted(k for k, v in unsat_encoders.items() if len(v) == 3)
    require(min_ids == ["synth_css_dist_h1", "synth_css_dist_h3"], f"3-encoder UNSAT IDs: {min_ids}")
    heldout_raw = json.loads((ROOT / "HELDOUT_INSTANCES.json").read_text(encoding="utf-8"))
    by_canon: dict[str, list[str]] = defaultdict(list)
    for items in heldout_raw["families"].values():
        for it in items:
            by_canon[json.dumps(it["instance"], sort_keys=True)].append(it["id"])
    require(len(by_canon) == 57, f"expected 57 distinct inputs across 60 IDs, got {len(by_canon)}")
    solved_distinct = {
        json.dumps(it["instance"], sort_keys=True)
        for items in heldout_raw["families"].values()
        for it in items
        if it["id"] in verdicts
    }
    require(len(solved_distinct) == 48, f"expected 48 distinct solved inputs, got {len(solved_distinct)}")
    require((len(sat_cpu), max(sat_cpu)) == (74, 26.13), "74 SAT solves, maximum 26.13 s")
    require((len(unsat_cpu), max(unsat_cpu)) == (345, 88.32), "345 UNSAT solves, maximum 88.32 s")

    for family in FAMILIES:
        c = outcomes[family]
        got = (c["sound"], c["SAT_VERIFIED"], c["UNSAT_VERIFIED"], c["solve"], c["cake_lpr"])
        require(got == PAPER_OUTCOMES[family], f"{family}: outcome row {got}")
        truth = Counter(next(iter(v)) for i, v in verdicts.items() if i.startswith(f"{family}_h"))
        require((truth["SAT_VERIFIED"], truth["UNSAT_VERIFIED"]) == PAPER_TRUTH[family], f"{family}: verdicts")

    counts = {
        key: tuple(rows[encoder_name(family, *key)]["solved"] for family in FAMILIES)
        for key in PAPER_COUNTS
    }
    require(counts == PAPER_COUNTS, "solve counts by arm, synthesizer and family")
    require(len(verdicts) == sum(counts[("triharness_3fam", "neon")]) == 49, "49 solved instances")
    return counts


def rates(counts: dict, arm: str, provider: str | None = None) -> list[Fraction]:
    """Per-family solve rate, averaged over the three synthesizers unless one is named."""
    keys = [(arm, "")] if arm in BASELINES else [(arm, p) for p in PROVIDERS if provider in (None, p)]
    return [mean(Fraction(counts[key][i], 10) for key in keys) for i in range(len(FAMILIES))]


def sign_flip(a: list[Fraction], b: list[Fraction]) -> tuple[str, str, str]:
    """Exact mean difference and sign-flip p-values over all 64 sign vectors."""
    diffs = [x - y for x, y in zip(a, b)]
    observed = sum(diffs, Fraction(0))
    sums = [sum((s * d for s, d in zip(signs, diffs)), Fraction(0))
            for signs in itertools.product((-1, 1), repeat=len(diffs))]
    one = Fraction(sum(t >= observed for t in sums), len(sums))
    two = Fraction(sum(abs(t) >= abs(observed) for t in sums), len(sums))
    return as_text(observed / len(diffs)), as_text(one), as_text(two)


def check_statistics(counts: dict, summary: dict) -> dict:
    """Compare exact recomputation, the archived summary and the paper."""
    tri = rates(counts, "triharness_3fam")
    series = {
        "triharness_3fam": tri,
        "samefam_blind": rates(counts, "samefam_blind"),
        "single_iterative": rates(counts, "single_iterative"),
        "best_dev_tri": rates(counts, "triharness_3fam", "neon"),
        "best_dev_samefam": rates(counts, "samefam_blind", "neon"),
        "best_dev_iterative": rates(counts, "single_iterative", "neon"),
        "direct": rates(counts, "direct"),
        "reference": rates(counts, "reference"),
    }
    pairs = {
        "co_primary_1a_tri_vs_samefam": ("triharness_3fam", "samefam_blind"),
        "co_primary_1b_tri_vs_iterative": ("triharness_3fam", "single_iterative"),
        "co_primary_2a_tri_vs_best_dev_samefam": ("triharness_3fam", "best_dev_samefam"),
        "co_primary_2b_tri_vs_best_dev_iterative": ("triharness_3fam", "best_dev_iterative"),
        "sensitivity_matched_synth_tri_vs_samefam": ("best_dev_tri", "best_dev_samefam"),
        "sensitivity_matched_synth_tri_vs_iterative": ("best_dev_tri", "best_dev_iterative"),
        "secondary_tri_vs_direct": ("triharness_3fam", "direct"),
        "secondary_tri_vs_reference": ("triharness_3fam", "reference"),
    }
    require(summary["best_dev_provider"] == "neon", "development-selected provider")
    require(summary["voided_false_unsat_encoders"] == [], "no voided encoder")
    require(summary["single_arm_only_unsat_count"] == 0, "no single-encoder UNSAT")
    primary = summary["primary_analysis"]
    require(primary == summary["sensitivity_without_single_arm_unsat"], "identical sensitivity analysis")
    require(primary["conjunctive_joint_win"] is False, "joint criterion not met")
    for key, values in series.items():
        require(round(float(mean(values) * 100), 2) == primary["overall_means_pct"][key], f"mean of {key}")
    require(set(primary["endpoints"]) == set(PAPER_ENDPOINTS), "endpoint names")
    for key, (a, b) in pairs.items():
        stored = primary["endpoints"][key]
        archived = (stored["mean_diff_exact"], stored["p_one_sided_exact"], stored["p_two_sided_exact"])
        require(sign_flip(series[a], series[b]) == archived == PAPER_ENDPOINTS[key], f"endpoint {key}")
        require(stored["meets_win_criterion"] is False, f"endpoint {key} misses the criterion")

    # Post hoc best-provider rows, which are not part of the archived summary.
    single = {p: sum(counts[("samefam_blind", p)]) + sum(counts[("single_iterative", p)]) for p in PROVIDERS}
    overall = {p: single[p] + sum(counts[("triharness_3fam", p)]) for p in PROVIDERS}
    require(single == {"claude": 80, "codex": 70, "neon": 87}, "single-family totals out of 120")
    require(overall == {"claude": 128, "codex": 110, "neon": 136}, "provider totals out of 180")
    for provider in ("claude", "codex"):
        got = sign_flip(tri, rates(counts, "single_iterative", provider))
        require(got == ("17/180", "1/2", "1/1"), f"post hoc iterative contrast with {provider}")

    # Upper bounds on each control if its one zero-scored encoder had solved all ten instances.
    bound = dict(counts)
    bound[("samefam_blind", "codex")] = (5, 4, 1, 10, 10, 10)
    bound[("single_iterative", "neon")] = (5, 4, 10, 10, 10, 10)
    for arm, provider, expected in (
        ("samefam_blind", None, "1/20"),
        ("single_iterative", None, "2/45"),
        ("single_iterative", "neon", "-1/18"),
    ):
        require(sign_flip(tri, rates(bound, arm, provider))[0] == expected, f"bound for {arm} {provider}")
    return primary


def add_axes_inches(fig, left: float, bottom: float, width: float, height: float):
    """Add axes at a position given in inches."""
    fig_w, fig_h = fig.get_size_inches()
    return fig.add_axes([left / fig_w, bottom / fig_h, width / fig_w, height / fig_h])


def add_grid(ax, axis: str) -> None:
    ax.grid(axis=axis, linestyle="--", linewidth=0.5, color=GRID, alpha=0.35)


def save(fig, name: str, png: bool) -> None:
    OUT.mkdir(parents=True, exist_ok=True)
    pdf_path = OUT / f"{name}.pdf"
    fig.savefig(pdf_path, metadata={"CreationDate": None})
    print(f"Generated {pdf_path.relative_to(ROOT)}")
    if png:
        png_path = OUT / f"{name}.png"
        fig.savefig(png_path, dpi=300)
        print(f"Generated {png_path.relative_to(ROOT)}")
    plt.close(fig)


def fig1_means_and_contrasts(primary: dict, png: bool) -> None:
    fig = plt.figure(figsize=(WIDTH, 2.60))

    # (a) Mean verified solve rate of the three arms and two baselines.
    bars = [(ARM_LABEL[arm], arm, ARM_COLOR[arm]) for arm in ARMS]
    bars += [("Reference", "reference", SKY), ("Direct", "direct", YELLOW)]
    ax = add_axes_inches(fig, 1.12, 0.48, 2.00, 1.80)
    for row, (_, key, color) in enumerate(bars):
        value = primary["overall_means_pct"][key]
        ax.barh(row, value, height=0.62, color=color, edgecolor=BLACK, linewidth=0.6, zorder=2)
        ax.text(value + 1.5, row, f"{value:.2f}%", ha="left", va="center", zorder=3)
    ax.set_yticks(range(len(bars)))
    ax.set_yticklabels([label for label, _, _ in bars])
    ax.tick_params(axis="y", length=0)
    ax.set_ylim(len(bars) - 0.5, -0.5)
    ax.set_xlim(0, 100)
    ax.set_xticks([0, 25, 50, 75, 100])
    ax.set_xlabel("Verified solve rate (%)")
    ax.set_title("(a) Mean over six families")
    add_grid(ax, "x")

    # (b) Cross-family arm minus each co-primary control.
    contrasts = [
        ("Single-family blind", "co_primary_1a_tri_vs_samefam", ORANGE),
        ("Iterative revision", "co_primary_1b_tri_vs_iterative", GREEN),
        ("Neon single-family blind", "co_primary_2a_tri_vs_best_dev_samefam", ORANGE),
        ("Neon iterative revision", "co_primary_2b_tri_vs_best_dev_iterative", GREEN),
    ]
    ax = add_axes_inches(fig, 4.85, 0.48, 1.50, 1.80)
    labels = []
    for row, (label, key, color) in enumerate(contrasts):
        endpoint = primary["endpoints"][key]
        value = endpoint["mean_diff_pp"]
        p_text = endpoint["p_one_sided_exact"].removesuffix("/1")
        ax.barh(row, value, height=0.56, color=color, edgecolor=BLACK, linewidth=0.6, zorder=2)
        difference = f"{value:+.2f}".replace("-", "\u2212")
        labels.append(f"{label}\n{difference} pp, p = {p_text}")
    ax.axvline(0, color=BLACK, linewidth=0.6, zorder=3)
    ax.axvline(10, color=BLACK, linestyle="--", linewidth=0.9, zorder=3)
    ax.text(10.8, 2, "+10 pp", ha="left", va="center")
    ax.set_yticks(range(len(contrasts)))
    ax.set_yticklabels(labels)
    ax.tick_params(axis="y", length=0)
    ax.set_ylim(len(contrasts) - 0.5, -0.5)
    ax.set_xlim(-10, 20)
    ax.set_xticks([-10, 0, 10, 20])
    ax.set_xlabel("Mean difference (pp)")
    ax.set_title("(b) Co-primary contrasts")
    add_grid(ax, "x")
    save(fig, "fig1_means_and_contrasts", png)


def fig2_synthesizer_breakdown(counts: dict, png: bool) -> None:
    height = 2.75
    fig = plt.figure(figsize=(WIDTH, height))
    bar = 0.26
    css = FAMILIES.index("synth_css_dist")

    # (a) All 60 instances. An asterisk marks a total that contains a zero-scored encoder.
    ax = add_axes_inches(fig, 0.58, 0.36, 3.05, 1.75)
    handles = []
    for offset, arm in enumerate(ARMS):
        xs = [i + (offset - 1) * bar for i in range(len(PROVIDERS))]
        totals = [sum(counts[(arm, p)]) for p in PROVIDERS]
        handles.append(ax.bar(xs, totals, width=bar, color=ARM_COLOR[arm], edgecolor=BLACK,
                              linewidth=0.6, label=ARM_LABEL[arm], zorder=2))
        for x, total, provider in zip(xs, totals, PROVIDERS):
            mark = "*" if 0 in counts[(arm, provider)] else ""
            ax.text(x, total - 1.5, f"{total}{mark}", ha="center", va="top", zorder=3,
                    color=WHITE if ARM_COLOR[arm] == BLUE else BLACK)
    ax.axhline(49, color=BLACK, linestyle="--", linewidth=0.9, zorder=3)
    ax.text(-0.46, 50.2, "49 solved by at least one encoder", ha="left", va="bottom")
    ax.set_ylim(0, 60)
    ax.set_yticks(range(0, 61, 10))
    ax.set_ylabel("Instances solved (of 60)")
    ax.set_title("(a) All six families")

    # (b) The CSS distance family, where the synthesizers separate.
    ax_css = add_axes_inches(fig, 4.42, 0.36, 1.98, 1.75)
    for offset, arm in enumerate(ARMS):
        xs = [i + (offset - 1) * bar for i in range(len(PROVIDERS))]
        values = [counts[(arm, p)][css] for p in PROVIDERS]
        ax_css.bar(xs, values, width=bar, color=ARM_COLOR[arm], edgecolor=BLACK, linewidth=0.6, zorder=2)
        for x, value in zip(xs, values):
            ax_css.text(x, value + 0.2, str(value), ha="center", va="bottom", zorder=3)
    ax_css.set_ylim(0, 11.6)
    ax_css.set_yticks(range(0, 11, 2))
    ax_css.set_ylabel("Instances solved (of 10)")
    ax_css.set_title("(b) CSS distance family")

    for panel in (ax, ax_css):
        panel.set_xlim(-0.5, len(PROVIDERS) - 0.5)
        panel.set_xticks(range(len(PROVIDERS)))
        panel.set_xticklabels([PROVIDER_LABEL[p] for p in PROVIDERS])
        panel.tick_params(axis="x", length=0)
        add_grid(panel, "y")
    fig.legend(handles=handles, loc="center", bbox_to_anchor=(0.5, 2.58 / height), ncol=3, frameon=False,
               handlelength=1.0, handletextpad=0.4, columnspacing=1.6, borderpad=0)
    save(fig, "fig2_synthesizer_breakdown", png)


def main() -> None:
    parser = argparse.ArgumentParser(description="Generate the vector figures of paper/main.tex")
    parser.add_argument("--png", action="store_true", help="also write 300-DPI PNG previews")
    args = parser.parse_args()

    for family in ("Liberation Sans", "DejaVu Sans"):
        font_manager.findfont(family, fallback_to_default=False)  # raises ValueError if absent

    heldout = json.loads(HELDOUT_PATH.read_text(encoding="utf-8"))
    summary = json.loads(SUMMARY_PATH.read_text(encoding="utf-8"))
    require(heldout["heldout_seed"] == summary["heldout_seed"], "both receipts use one held-out seed")
    counts = check_heldout(heldout)
    primary = check_statistics(counts, summary)
    print("Receipt checks passed: 66 encoders, 640 evaluations, 49 of 60 instances solved")
    fig1_means_and_contrasts(primary, args.png)
    fig2_synthesizer_breakdown(counts, args.png)


if __name__ == "__main__":
    main()
