#!/usr/bin/env python3
"""A sealed bench-ab record as the repository keeps it: three files in stand/records/<id>/.

MANIFEST.sha256 is the record's own listing, the sha256 of each of its files. redacted.json is generated here from the
record: the figures, the commands, the commits and the tool versions, with every absolute path cut to its last part and
no host name. redacted.sha256 is the sha256 of redacted.json, so a figure edited in the kept summary is refused on a
machine that has no originals. A record whose metric is build_ms is a table build: its figures are the milliseconds of
the builder's call and the peak memory of each arm, and it has no tokens. `gate` or `control` says whether the run counts
(stand/pairs.py). <id> is the record's path under the folder of the originals, which --originals or STAND_ORIGINALS names.

usage: sealed.py --originals DIR <id>...      writes stand/records/<id>/ from DIR/<id>
"""
import argparse
import glob
import hashlib
import json
import os
import re
import shutil
import sys

import pairs

ABSOLUTE = re.compile(r"(?<![\w.}/])/(?:[^\s/'\"`;:,()]+/)+([^\s/'\"`;:,()]*)")
LEFT = re.compile(r"/(?:root|home|mnt|Users)\b")
NO_CONTROL = ("parser-refs", "kc-rerun", "stand-t3")  # plans whose kept summaries do not judge their twins
BUILD_METRIC = "^build_ms="
UNITS = re.compile(r"^units=([0-9]+) toks=([0-9]+) reps=([0-9]+)$", re.M)
KEPT = ("MANIFEST.sha256", "redacted.json", "redacted.sha256")


def sha256(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def read_json(path):
    with open(path, encoding="utf-8") as f:
        return json.load(f)


def read_sums(path):
    """name -> sha256 of a sha256sum listing."""
    with open(path, encoding="utf-8") as f:
        return {name: digest for digest, name in (line.rstrip("\n").split("  ", 1) for line in f if line.strip())}


def redact(text, host):
    return ABSOLUTE.sub(r"<path>/\1", re.sub(rf"\b{re.escape(host)}\b", "<host>", text))


def figure(seconds, tokens):
    """ns per token, four significant digits."""
    return f"{seconds / tokens * 1e9:#.4g}"


def corpus_of(rec, workload):
    """(tokens without the end token of each unit, passes) of a workload whose arms print them, else None."""
    for path in sorted(glob.glob(os.path.join(glob.escape(os.path.join(rec, "prep", "out")), f"{workload}__*.txt"))):
        with open(path, encoding="utf-8") as f:
            found = UNITS.search(f.read())
        if found:
            units, toks, reps = map(int, found.groups())
            return toks - units, reps
    return None


def figures(rec, cells):
    """corpus -> arm -> seconds and ns/token of one pass. `clang-net` is the wall time of the syntax-only processes less
    that of the empty ones, workload `<corpus>-clang`, one pass."""
    out = {}
    for workload, arms in cells.items():
        corpus = corpus_of(rec, workload)
        if corpus is None:
            continue
        tokens, passes = corpus
        own = {arm: {"median_s": c["median"], "min_s": c["min"], "max_s": c["max"], "runs": c["valid"], "passes": passes,
                     "ns_per_token": figure(c["median"] / passes, tokens)} for arm, c in arms.items()}
        clang = cells.get(workload + "-clang")
        if clang:
            prefix = "stand-" if "stand-clang-syntax" in clang else ""
            net = clang[prefix + "clang-syntax"]["median"] - clang[prefix + "clang-start"]["median"]
            own[prefix + "clang-net"] = {"median_s": net, "passes": 1, "ns_per_token": figure(net, tokens)}
        out[workload] = {"tokens": tokens, "arms": own}
    return out


def build_figures(rec, cells):
    """workload -> arm -> the median build_ms as the record's summary gives it, and the peak memory of the scope the arm's
    one prep run had to itself, in MB of 10^6 bytes. Neither is rounded."""
    def arm_figures(arm, c):
        peak = read_json(os.path.join(rec, "prep", f"arm-{arm}.json"))["scope_memory_peak"]
        return {"build_ms": str(c["median"]), "min_ms": c["min"], "max_ms": c["max"], "runs": c["valid"],
                "peak_mb": str(peak / 10**6)}
    return {workload: {"arms": {arm: arm_figures(arm, c) for arm, c in arms.items()}} for workload, arms in cells.items()}


def redacted(rec):
    """The text of redacted.json for the record at `rec`."""
    plan, env, summary = (read_json(os.path.join(rec, n)) for n in ("plan.json", "env.json", "summary.json"))
    prep, host = env["prep"], env["prep"]["host"]
    busy = re.search(r"busy=([0-9]+)%", summary["quiet"])
    figures_of = build_figures if plan["metric"].get("pattern", "").startswith(BUILD_METRIC) else figures
    out = {
        "manifest_sha256": sha256(os.path.join(rec, "MANIFEST.sha256")),
        "plan_id": plan["id"],
        "plan_sha256": summary["plan_sha256"],
        "measured": redact(plan["question"], host),
        "metric": plan["metric"],
        "samples": plan["samples"],
        "runs": summary["runs"],
        "quiet": summary["quiet"].startswith("quiet:"),
        "busy_percent": int(busy.group(1)) if busy else None,
        "run_dates": [env["run"]["start_date"], env["run"]["end_date"]],
        "commits": dict({arm_root.split(":", 1)[1]: r["commit"] for arm_root, r in sorted(prep["roots"].items())},
                        tree=prep["tree_commit"]),
        "tools": {"bench-ab sha256": prep["tool_sha256"], **{k: prep[k] for k in ("cc", "clang", "python", "kernel", "cpu")}},
        "arms": {a["name"]: {"cmd": [redact(c, host) for c in a["cmd"]],
                             "build": [redact(c, host) for c in a.get("build", [])],
                             "vars": a.get("vars", {})} for a in plan["arms"]},
        "figures": figures_of(rec, summary["cells"]),
    }
    if pairs.paired(plan):
        _, reasons, ratios = pairs.judge(rec)
        out["gate"] = {"counts": not reasons, "reasons": [redact(r, host) for r in reasons], "table / direct-coded": ratios}
    elif plan["id"] not in NO_CONTROL:
        _, reasons, twins = pairs.judge_twins(rec)
        out["control"] = {"counts": not reasons, "reasons": [redact(r, host) for r in reasons], "twins": twins}
    text = json.dumps(out, indent=1, sort_keys=True, ensure_ascii=False) + "\n"
    if LEFT.search(text) or host in text:
        raise ValueError(f"{plan['id']}: a path or the host name is left after the redaction")
    return text


def write_sum(folder):
    """Writes redacted.sha256 of a kept record."""
    with open(os.path.join(folder, "redacted.sha256"), "w", encoding="utf-8", newline="") as f:
        f.write(f"{sha256(os.path.join(folder, 'redacted.json'))}  redacted.json\n")


def keep(original, folder):
    """Writes the three kept files of the record at `original`; nothing is written when its summary cannot be made."""
    text = redacted(original)
    os.makedirs(folder, exist_ok=True)
    shutil.copyfile(os.path.join(original, "MANIFEST.sha256"), os.path.join(folder, "MANIFEST.sha256"))
    with open(os.path.join(folder, "redacted.json"), "w", encoding="utf-8", newline="") as f:
        f.write(text)
    write_sum(folder)


def original_problems(rec):
    """A sealed record against its own manifest."""
    sums = read_sums(os.path.join(rec, "MANIFEST.sha256"))
    return [f"{name} is not the sealed file" for name, digest in sorted(sums.items())
            if not os.path.isfile(os.path.join(rec, name)) or sha256(os.path.join(rec, name)) != digest]


def kept_records(records):
    """The ids under stand/records."""
    return sorted(os.path.relpath(d, records).replace(os.sep, "/") for d, _, files in os.walk(records) if files)


def problems(records, originals):
    """(findings, notes): the kept files on their own, and against the original where it is on this machine."""
    found, notes = [], []
    for rec in kept_records(records):
        folder = os.path.join(records, rec)
        if sorted(os.listdir(folder)) != sorted(KEPT):
            found.append(f"records/{rec}: holds {sorted(os.listdir(folder))}, want {sorted(KEPT)}")
            continue
        manifest = sha256(os.path.join(folder, "MANIFEST.sha256"))
        if read_json(os.path.join(folder, "redacted.json"))["manifest_sha256"] != manifest:
            found.append(f"records/{rec}: redacted.json is of another manifest")
        if read_sums(os.path.join(folder, "redacted.sha256")) != {"redacted.json": sha256(os.path.join(folder, "redacted.json"))}:
            found.append(f"records/{rec}: redacted.json is not the file redacted.sha256 names")
        original = os.path.join(originals, rec) if originals else None
        if original is None or not os.path.isdir(original):
            notes.append(f"records/{rec}: skipped: original not present")
            continue
        if sha256(os.path.join(original, "MANIFEST.sha256")) != manifest:
            found.append(f"records/{rec}: the original has another manifest")
            continue
        broken = original_problems(original)
        found += [f"records/{rec}: original: {p}" for p in broken]
        if not broken:
            with open(os.path.join(folder, "redacted.json"), encoding="utf-8", newline="") as f:
                if f.read() != redacted(original):
                    found.append(f"records/{rec}: redacted.json is not what the original gives")
    return found, notes


def originals_argument(parser):
    parser.add_argument("--originals", default=os.environ.get("STAND_ORIGINALS"),
                        help="the folder of the sealed records (default: STAND_ORIGINALS)")


def main():
    ap = argparse.ArgumentParser()
    originals_argument(ap)
    ap.add_argument("ids", nargs="+")
    args = ap.parse_args()
    if not args.originals:
        ap.error("--originals or STAND_ORIGINALS is needed")
    for rec in args.ids:
        original = os.path.join(args.originals, rec)
        broken = original_problems(original)
        if broken:
            print("\n".join(f"{rec}: {p}" for p in broken))
            return 1
        keep(original, os.path.join(os.path.dirname(os.path.abspath(__file__)), "records", rec))
    return 0


if __name__ == "__main__":
    sys.exit(main())
