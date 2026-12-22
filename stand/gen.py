#!/usr/bin/env python3
"""The stand's tables: stand/cells.tsv -> the section between the stand markers of README.md.

usage: gen.py [--check] [--root DIR] [--originals DIR]

Without --check README.md is rewritten; with it nothing is written and the exit code is 1 when README.md differs
from what would be written. Both refuse (exit 1, one line per finding) a cells.tsv that breaks a rule below, and a
kept record that is not what its sealed original gives, where the original is on this machine (stand/sealed.py).
"""
import argparse
import csv
import os
import re
import sys

import sealed

BEGIN = "<!-- stand:begin (written by stand/gen.py from stand/cells.tsv) -->"
END = "<!-- stand:end -->"
COLUMNS = ["table", "row", "column", "value", "unit", "measured", "source", "record", "record_sha256", "commits",
           "command", "session", "level", "missing", "note"]
FILLED = ["unit", "measured", "source", "record", "record_sha256", "commits", "command", "session", "level"]
FIGURES = {"ns/token": "ns_per_token", "ms": "build_ms", "MB": "peak_mb"}
TABLES = {
    "T1": {
        "title": "Full parse with tree",
        "columns": {"doom": "ns/token", "lua": "ns/token"},
        "kinds": ("full parse with tree:", "other scope:"),
        "is": "nanoseconds per preprocessed token of one pass over a corpus (PureDOOM, Lua): the parser reads the "
              "preprocessed tokens and builds its tree. Every daslang parser runs under `-jit`.",
        "is_not": "an automaton without its actions, the building of tables, preprocessing. "
                  "A row marked \"other scope\" does other work than the rest and is no like-for-like neighbour.",
    },
    "T2": {
        "title": "Automaton only",
        "columns": {"doom": "ns/token", "lua": "ns/token"},
        "kinds": ("automaton only:",),
        "is": "nanoseconds per preprocessed token of one pass over a recorded stream of token kinds, with empty "
              "actions: shifts, reductions and gotos of the C grammar.",
        "is_not": "a parse - there is no lexer and no tree. The replay drive moves no values and no positions and takes "
                  "another number of loop turns than the live parser, so its figure is neither an upper nor a lower "
                  "bound of the live engine's cost.",
    },
    "T3": {
        "title": "Table build",
        "columns": {"time, interpreter": "ms", "time, -jit": "ms", "peak memory, interpreter": "MB", "peak memory, -jit": "MB"},
        "corpus": "cgrammar",
        "kinds": ("table build:",),
        "is": "one builder call on the C grammar (812 states), the table build only, one call per process: the milliseconds "
              "of the call (median of the runs), and the peak memory (MB of 10^6 bytes) of the whole process, the heavy "
              "scope peak of the arm's one prep run. Shown to one decimal; `stand/cells.tsv` holds the record's figure.",
        "is_not": "the speed of a parser over those tables, or the memory of the builder alone: the scope also holds "
                  "daslang, the compiled program and the runner that starts it.",
    },
}


def read_cells(path):
    with open(path, encoding="utf-8", newline="") as f:
        reader = csv.DictReader(f, delimiter="\t", quoting=csv.QUOTE_NONE, strict=True)
        if reader.fieldnames != COLUMNS:
            raise ValueError(f"cells.tsv: columns are {reader.fieldnames}, want {COLUMNS}")
        return list(reader)


def recorded(records, rec):
    """The redacted.json of a kept record, None when there is none."""
    path = os.path.join(records, rec, "redacted.json")
    return sealed.read_json(path) if os.path.isfile(path) else None


def cell_problems(cell, records):
    where = f"{cell['table']} / {cell['row']} / {cell['column']}"
    table = TABLES.get(cell["table"])
    if table is None or cell["column"] not in table["columns"]:
        return [f"{where}: no such table or column"]
    if not cell["value"]:
        return [] if cell["missing"] else [f"{where}: empty and does not say what is missing"]
    lacking = [f for f in FILLED if not cell[f]]
    if lacking:
        return [f"{where}: a filled cell without {', '.join(lacking)}"]
    out = []
    if cell["missing"]:
        out.append(f"{where}: filled and says something is missing")
    if cell["unit"] != table["columns"][cell["column"]]:
        out.append(f"{where}: unit {cell['unit']} in a column of {table['columns'][cell['column']]}")
    if not cell["measured"].startswith(table["kinds"]):
        out.append(f"{where}: measured does not start with one of {table['kinds']}")
    if not re.match(r"E[1-4]( |$)", cell["level"]):
        out.append(f"{where}: evidence level {cell['level']}")
    record = recorded(records, cell["record"])
    if record is None or record["manifest_sha256"] != cell["record_sha256"]:
        return out + [f"{where}: record {cell['record']} with manifest {cell['record_sha256'][:12]} is not in records/"]
    if not record.get("gate", {"counts": True})["counts"]:
        out.append(f"{where}: the paired gate says the run of {cell['record']} does not count")
    corpus, _, arm = cell["source"].partition(":")
    figure = record["figures"].get(corpus, {"arms": {}})["arms"].get(arm, {}).get(FIGURES[table["columns"][cell["column"]]])
    if figure != cell["value"]:
        out.append(f"{where}: value {cell['value']}, the record says {figure}")
    if corpus != table.get("corpus", cell["column"]):
        out.append(f"{where}: source corpus {corpus}")
    if "corpus" in table and figure and ("-jit" in record["arms"][arm]["cmd"]) != cell["column"].endswith("-jit"):
        out.append(f"{where}: arm {arm} does not run in the column's mode")
    return out


def problems(cells, records):
    out = []
    seen = {}
    session_of = {}
    for cell in cells:
        out += cell_problems(cell, records)
        key = (cell["table"], cell["row"], cell["column"])
        if key in seen:
            out.append(f"{' / '.join(key)}: two cells")
        seen[key] = cell
        if cell["value"] and session_of.setdefault(cell["session"], cell["record_sha256"]) != cell["record_sha256"]:
            out.append(f"{' / '.join(key)}: session {cell['session']} names two records")
    for name, table in TABLES.items():
        rows = {c["row"] for c in cells if c["table"] == name}
        if not rows:
            out.append(f"{name}: no rows")
        out += [f"{name} / {r} / {c}: no cell" for r in sorted(rows) for c in table["columns"] if (name, r, c) not in seen]
    return out


def cell_text(cell):
    """The cell as README.md shows it: a table-build figure to one decimal, the others as cells.tsv has them."""
    if not cell["value"]:
        return f"not measured: {cell['missing']}"
    return f"{float(cell['value']):.1f}" if cell["table"] == "T3" else cell["value"]


def joined(values):
    """The distinct non-empty values, in order."""
    return "; ".join(dict.fromkeys(v for v in values if v)) or "-"


def gate_line(record):
    """The paired ratio of a session that has one."""
    ratios = record.get("gate", {}).get("table / direct-coded", {})
    return "; ".join(f"{corpus} {r['median']:.2f} (interquartile range {r['q1']:.2f}..{r['q3']:.2f}, {r['outliers']} outliers)"
                     for corpus, r in sorted(ratios.items()))


def render(cells, records):
    lines = []
    for name, table in TABLES.items():
        rows = {}
        for c in cells:
            if c["table"] == name:
                rows.setdefault(c["row"], {})[c["column"]] = c
        heads = [f"{c}, {u}" for c, u in table["columns"].items()]
        lines += [f"### {table['title']}", "", f"Measures: {table['is']}", "", f"Does not measure: {table['is_not']}", "",
                  "| | " + " | ".join(heads) + " | what ran | session | evidence |",
                  "|---" * (len(heads) + 4) + "|"]
        for row, by_col in rows.items():
            own = [by_col[c] for c in table["columns"]]
            texts = [cell_text(c) for c in own] + [joined(c[k] for c in own) for k in ("measured", "session", "level")]
            lines.append(f"| {row} | " + " | ".join(texts) + " |")
        lines.append("")
    sessions = {c["session"]: c for c in cells if c["value"]}
    lines += ["### Sessions", "",
              "A session is one run of one plan on one quiet machine. Two figures are compared only inside one session "
              "and one table.", ""]
    for session, c in sorted(sessions.items()):
        lines.append(f"- `{session}`: record `{c['record']}`, sha256 of its manifest `{c['record_sha256']}`; what it "
                     f"holds is in `stand/records/{c['record']}`.")
        ratio = gate_line(recorded(records, c["record"]))
        if ratio:
            lines.append(f"  Automaton only, seconds of the table drive over seconds of the direct-coded drive, median of the "
                         f"paired ratios: {ratio}.")
    lines += ["", "Each cell's commits, command, record and evidence level are its row of `stand/cells.tsv`."]
    return "\n".join(lines)


def with_section(readme, section):
    if readme.count(BEGIN) != 1 or readme.count(END) != 1 or readme.index(BEGIN) > readme.index(END):
        raise ValueError("README.md: want the two stand markers once each, in order")
    return readme[:readme.index(BEGIN) + len(BEGIN)] + "\n" + section + "\n" + readme[readme.index(END):]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--root", default=os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    sealed.originals_argument(ap)
    args = ap.parse_args()
    stand = os.path.join(args.root, "stand")
    path = os.path.join(args.root, "README.md")
    try:
        cells = read_cells(os.path.join(stand, "cells.tsv"))
        records = os.path.join(stand, "records")
        found, notes = sealed.problems(records, args.originals)
        found += problems(cells, records)
        with open(path, encoding="utf-8", newline="") as f:
            readme = f.read()
        want = with_section(readme, render(cells, records)) if not found else readme
    except (ValueError, csv.Error) as e:
        print(e)
        return 1
    if notes:
        print("\n".join(notes))
    if found:
        print("\n".join(found))
        return 1
    if args.check:
        if want != readme:
            print("README.md: the stand section is not what stand/cells.tsv gives; run python3 stand/gen.py")
            return 1
        print(f"stand: {sum(1 for c in cells if c['value'])} of {len(cells)} cells filled, README.md up to date")
        return 0
    with open(path, "w", encoding="utf-8", newline="") as f:
        f.write(want)
    return 0


if __name__ == "__main__":
    sys.exit(main())
