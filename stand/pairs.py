#!/usr/bin/env python3
"""Whether a sealed bench-ab run counts, and the paired ratio T / D of the table drive (T) and the direct-coded drive (D).

usage: pairs.py <record dir>

Per workload and sample i the ratio is T_i / D_i, two runs of one rotation of the arms; the figure is the median of
the ratios with their interquartile range. T / T-aa and D / D-aa, a program against its own twin, are the control: the
run counts when on every workload the median of each is within 1.00 +- 0.02, and at least 80 % of the ratios of both
together are within 1.00 +- 0.05. A ratio beyond 1.5 interquartile ranges from the quartiles is an outlier: it is
printed and stays in the figure. The record must be sealed, quiet, and hold every run valid. A record without those
four arms has no T / D: there every arm X with a twin X-aa is a control, under the same two bounds per workload. Exit
code: 0 the run counts, 3 it does not count, 2 the record cannot be read.
"""
import hashlib
import json
import os
import statistics
import sys

T, T_AA, D, D_AA = "stand-t", "stand-t-aa", "stand-d", "stand-d-aa"
TWIN = "-aa"
PAIRS = [("T / D", T, D, False), ("T / T-aa", T, T_AA, True), ("D / D-aa", D, D_AA, True)]
MEDIAN_WITHIN, RATIO_WITHIN, SHARE_PERCENT = 0.02, 0.05, 80
ROUNDING = 1e-9
SEALED = ("plan.json", "order.json", "report.md", "raw/samples.jsonl")


def read(rec, name):
    with open(os.path.join(rec, name), encoding="utf-8") as f:
        return f.read()


def seal_problems(rec):
    """The files this script reads, against the record's manifest."""
    sums = {name: digest for digest, name in (ln.split("  ", 1) for ln in read(rec, "MANIFEST.sha256").splitlines() if ln)}
    out = []
    for name in SEALED:
        with open(os.path.join(rec, name), "rb") as f:
            if hashlib.sha256(f.read()).hexdigest() != sums.get(name):
                out.append(f"{name} is not the sealed file")
    return out


def order_problems(runs, order):
    """The runs, by start time, are the recorded order."""
    ran = [(r["workload"], r["sample"], r["position"], r["arm"]) for r in sorted(runs, key=lambda r: r["start_ns"])]
    want = [(o["workload"], o["sample"], o["position"], o["arm"]) for o in order]
    return [] if ran == want else ["the runs did not start in the order of order.json"]


def ratios(by_sample, a, b):
    """(sample, a / b, how many runs apart) per sample."""
    return [(s, arms[a]["metric"] / arms[b]["metric"], abs(arms[a]["position"] - arms[b]["position"]))
            for s, arms in sorted(by_sample.items())]


def spread(values):
    """Median, quartiles (linear interpolation) and the bounds an outlier lies beyond."""
    q1, median, q3 = statistics.quantiles(values, n=4, method="inclusive")
    reach = 1.5 * (q3 - q1)
    return {"median": median, "q1": q1, "q3": q3}, q1 - reach, q3 + reach


def whole_samples(name, runs, samples, want, reasons):
    """sample -> arm -> run of one workload, None when a run of the wanted arms is missing or invalid."""
    by_sample = {}
    for r in runs:
        by_sample.setdefault(r["sample"], {})[r["arm"]] = r
    whole = sorted(by_sample) == list(range(1, samples + 1)) and all(set(arms) == want for arms in by_sample.values())
    if not whole or len(runs) != samples * len(want) or not all(r["valid"] for r in runs):
        reasons.append(f"{name}: a run is missing or invalid")
        return None
    return by_sample


def control_problems(name, medians, values):
    """(the share line, the reasons) of one workload: label -> median of each A/A pair, and the ratios of all of them."""
    reasons = [f"{name}: median of {label} {median:.4f} is not within 1.00 +- {MEDIAN_WITHIN}"
               for label, median in medians.items() if abs(median - 1) > MEDIAN_WITHIN + ROUNDING]
    inside = sum(1 for v in values if abs(v - 1) <= RATIO_WITHIN + ROUNDING)
    share = f"{inside} of {len(values)} A/A ratios within 1.00 +- {RATIO_WITHIN}"
    if inside * 100 < SHARE_PERCENT * len(values):
        reasons.append(f"{name}: {share}, fewer than {SHARE_PERCENT} %")
    return share, reasons


def read_workload(name, runs, samples, lines, reasons):
    """The workload's T / D figure, None when a run is missing or invalid."""
    by_sample = whole_samples(name, runs, samples, {T, T_AA, D, D_AA}, reasons)
    if by_sample is None:
        return None
    lines += ["", f"== {name}", "  rotation (order of the runs of each sample):"]
    for s, arms in sorted(by_sample.items()):
        lines.append(f"    sample {s}: " + ", ".join(sorted(arms, key=lambda a: arms[a]["position"])))
    controls, medians = [], {}
    figure = None
    for label, a, b, control in PAIRS:
        rows = ratios(by_sample, a, b)
        values = [v for _, v, _ in rows]
        stats, low, high = spread(values)
        outliers = [s for s, v, _ in rows if not low <= v <= high]
        lines.append(f"  {label:<9} median {stats['median']:.4f}  IQR {stats['q1']:.4f}..{stats['q3']:.4f}  outliers "
                     f"{len(outliers)}{' (sample ' + ', '.join(map(str, outliers)) + ')' if outliers else ''}  adjacent in "
                     f"{sum(1 for r in rows if r[2] == 1)} of {len(rows)} samples")
        lines.append("            " + "  ".join(f"{s}:{v:.4f}(+{gap})" for s, v, gap in rows))
        if not control:
            figure = dict({k: round(v, 4) for k, v in stats.items()}, outliers=len(outliers))
            continue
        controls += values
        medians[label] = stats["median"]
    share, found = control_problems(name, medians, controls)
    lines.append(f"  control   {share}")
    reasons += found
    return figure


def read_run(rec):
    """(plan, runs, the report's first line, the reasons the run does not count before any ratio is read)"""
    reasons = seal_problems(rec)
    plan = json.loads(read(rec, "plan.json"))
    runs = [json.loads(ln) for ln in read(rec, "raw/samples.jsonl").splitlines() if ln]
    quiet = read(rec, "report.md").split("\n", 1)[0]
    if not quiet.startswith("quiet:"):
        reasons.append(f"the run is not a quiet exclusive one: {quiet}")
    return plan, runs, quiet, reasons + order_problems(runs, json.loads(read(rec, "order.json")))


def judge(rec):
    """(the report's lines, the reasons the run does not count, workload -> the T / D figure)"""
    plan, runs, quiet, reasons = read_run(rec)
    lines = [f"plan {plan['id']}, {plan['samples']} samples; {quiet}",
             "sample:ratio(+how many runs apart the two are in the rotation)"]
    figures = {w["name"]: read_workload(w["name"], [r for r in runs if r["workload"] == w["name"]], plan["samples"],
                                        lines, reasons) for w in plan["workloads"]}
    return lines, reasons, figures


def paired(plan):
    """Whether the plan has the four arms of T / D."""
    return {T, T_AA, D, D_AA} <= {a["name"] for a in plan["arms"]}


def judge_twins(rec):
    """judge for a record without T / D: (lines, reasons, workload -> the control of its twins, None without a twin)"""
    plan, runs, quiet, reasons = read_run(rec)
    lines = [f"plan {plan['id']}, {plan['samples']} samples; {quiet}"]
    controls = {}
    for name in (w["name"] for w in plan["workloads"]):
        arms = {a["name"] for a in plan["arms"] if name in a.get("workloads", [name])}
        own = sorted(a for a in arms if a + TWIN in arms)
        controls[name] = None
        by_sample = whole_samples(name, [r for r in runs if r["workload"] == name], plan["samples"], arms, reasons)
        if by_sample is None:
            continue
        if not own:
            lines.append(f"{name}: no arm has a twin")
            continue
        values = {a: [v for _, v, _ in ratios(by_sample, a, a + TWIN)] for a in own}
        medians = {a: statistics.median(v) for a, v in values.items()}
        share, found = control_problems(name, {f"{a} / {a}{TWIN}": m for a, m in medians.items()}, sum(values.values(), []))
        lines += [f"{name}: {a} / {a}{TWIN} median {m:.4f}" for a, m in medians.items()] + [f"{name}: {share}"]
        reasons += found
        controls[name] = {"medians": {a: round(m, 4) for a, m in medians.items()}, "share": share}
    if not any(controls.values()):
        reasons.append("no workload has an A/A control")
    return lines, reasons, controls


def main():
    if len(sys.argv) != 2:
        print(__doc__)
        return 2
    try:
        rec = sys.argv[1]
        lines, reasons, _ = (judge if paired(json.loads(read(rec, "plan.json"))) else judge_twins)(rec)
    except (OSError, ValueError, KeyError, TypeError, ZeroDivisionError) as e:
        print(f"cannot read the record: {type(e).__name__}: {e}")
        return 2
    print("\n".join(lines))
    print("\nVALID: the A/A control holds on every workload that has one" if not reasons else
          "\n".join(["", "THE RUN DOES NOT COUNT:"] + ["  " + r for r in reasons]))
    return 3 if reasons else 0


if __name__ == "__main__":
    sys.exit(main())
