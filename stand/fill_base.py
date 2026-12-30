#!/usr/bin/env python3
"""Fills the present base of stand/cells.tsv from its three sealed bench-ab records, one per table.

usage: fill_base.py [--root DIR] <record dir of stand-base-t1> <... t2> <... t3>      then: python3 stand/gen.py

Every record is judged before anything is written: one that is refused leaves the repository as it was (exit 1, one line
per reason). Refused is a record that is not the sealed run of its plan (a file missing or changed, a rough run, a folder
of another name), a run whose report does not say it was exclusive and quiet, a missing, invalid or reordered run, an A/A
control outside the bounds of stand/pairs.py, a plan of other commits than HEADS, and an arm of ROWS without a figure.
Written are stand/records/<id>/ and the value and evidence of each cell of ROWS; the other cells stay as they are. A
second call with the same records changes nothing.
"""
import argparse
import csv
import json
import os
import sys

import gen
import pairs
import sealed

STREAMS_AT = "fce86e7d"
HEADS = {"dasBison": "ab1fab2", "c2das-re": "bcffd74e", "dasFlex": "a1cd8ca", "daslang": "d1a56bff29",
         "fork PR 121": "7f8aeea26b", "pinned core": "0273e7f7b5"}
ROOTS = {"bison_root": "dasBison", "c2das_root": "c2das-re", "flex_root": "dasFlex", "das_root": "daslang",
         "pr121_root": "fork PR 121"}
NAMED = {"T1": ("dasBison", "c2das-re", "dasFlex", "daslang"), "T2": ("dasBison", "c2das-re", "dasFlex", "daslang"),
         "T3": ("dasBison", "c2das-re", "daslang", "fork PR 121", "pinned core")}
PLANS = {"stand-base-t1": "T1", "stand-base-t2": "T2", "stand-base-t3": "T3"}
NEEDED = pairs.SEALED + ("summary.json", "env.json", "artifacts.json")

PARSERS = (f"dasBison {HEADS['dasBison']}; c2das-re {HEADS['c2das-re']}, the corpora read with frontend/include of {STREAMS_AT}; "
           f"dasFlex {HEADS['dasFlex']}; daslang {HEADS['daslang']}")
DRIVES = (f"dasBison {HEADS['dasBison']}; c2das-re {HEADS['c2das-re']}, the token kinds recorded at {STREAMS_AT}; "
          f"dasFlex {HEADS['dasFlex']}; daslang {HEADS['daslang']}; {{streams}}")
BISON = (f"GNU Bison 3.8.2; clang 22.1.8; the C grammar of c2das-re {STREAMS_AT}, unchanged at {HEADS['c2das-re']}; "
         f"the token kinds recorded at {STREAMS_AT}; {{streams}}")
BUILDERS = f"dasBison {HEADS['dasBison']}; c2das-re {HEADS['c2das-re']} (grammar); daslang {HEADS['daslang']}"
CORE_ROW = f"dasLR1 pinned core (fork commit {HEADS['pinned core']}, the copy dasBison carries)"
TREE = ("other scope: reference row - Bison 3.8.2's C parser of our C grammar, clang -O2, over the recorded token kinds; its "
        "tree is one generic node per reduction (production number, pointers to its children) and one leaf per token (kind, "
        "index in the stream), one separate tree per recorded parse. It is NOT our parsers' AST: no node kinds or types, no "
        "source positions, no symbols, no semantic checks, and no lexer or typedef-name lookup runs (the recording already "
        "holds their answers)")
EXECUTOR = ("automaton only: dasLR1's own acceptor over the resolved tables (dasBison's precedence and defaults applied, no conflict "
            f"left to fork at), from the pinned core (fork commit {HEADS['pinned core']}), recorded kinds, `-jit`")

# table -> row -> (arm, what ran, commits, note); a table-build arm is the stem before -interp / -jit
ROWS = {
    "T1": {
        "RD (hand-written recursive descent)":
            ("stand-rd-jit", "full parse with tree: the recursive-descent C parser, `-jit`; preprocessing before the clock", PARSERS, ""),
        "LR-table (dasBison)":
            ("stand-lr-live-jit", "full parse with tree: the `[bison]` C grammar with its lexer adapter and actions, `-jit`; "
             "preprocessing before the clock", PARSERS, ""),
        "GNU Bison with actions": ("stand-bison-tree", TREE, BISON, "the arena its nodes are cut from is allocated before the "
                                   "clock and freed after it"),
        "clang `-fsyntax-only`":
            ("stand-clang-net", "other scope: lexing + parsing + semantic analysis, net of process start; one process per unit",
             "clang 22.1.8; preprocessed units hashed in the record's artifacts.json",
             "wall time of stand-clang-syntax less wall time of stand-clang-start, medians; neither has a twin"),
    },
    "T2": {
        "LR-table (dasBison, replay drive)":
            ("stand-lr-replay-jit", "automaton only: the generated table drive, empty actions, recorded kinds, `-jit`", DRIVES,
             "the replay drive is no bound of the live engine: it moves no values and no positions and takes another number of turns"),
        "LR-code (direct-coded)":
            ("stand-d", "automaton only: the generated direct-coded drive of the same tables, empty actions, recorded kinds, `-jit`",
             DRIVES, "the arm has no twin in this run; the run's control is that of the table drive and of the dasLR1 executor"),
        "GNU Bison":
            ("stand-bison-c", "automaton only: Bison's C parser, `lr.default-reduction=consistent`, empty actions, recorded kinds, "
             "clang -O2", BISON, ""),
        "GNU Bison, `most`": ("stand-bison-c-most", "automaton only: the same with `lr.default-reduction=most`", BISON, ""),
        "dasLR1 executor":
            ("stand-daslr1-exec", EXECUTOR, DRIVES, "per token the acceptor hashes the states it pushes and copies an overlay "
             "back, per parse it allocates its stacks; it keeps no token stack and no values"),
    },
    "T3": {
        "dasBison": ("stand-dasbison", "dasBison's `build_lalr`", BUILDERS, ""),
        "dasLR1": ("stand-daslr1", "dasLR1's `build_grammar`", BUILDERS, ""),
        "dasLR1 + fork PR 121": ("stand-daslr1-pr121", "dasLR1's `build_grammar` with `lr1.das` of fork PR 121",
                                 f"{BUILDERS}; fork PR 121 head {HEADS['fork PR 121']}", ""),
        CORE_ROW: ("stand-daslr1-core", "`build_grammar` of the pinned core", f"{BUILDERS}; fork commit {HEADS['pinned core']}",
                   "terminal i is read as byte i, as in the other dasLR1 rows; not the declared-terminal path of dasBison's adapter"),
    },
}


def read_record(folder):
    """The parts of a record this script reads."""
    return {name: sealed.read_json(os.path.join(folder, f"{name}.json")) for name in ("plan", "env", "summary", "artifacts")}


def head_problems(table, plan, env):
    """The plan's own words and the commits bench-ab read from the roots, against HEADS."""
    text = json.dumps([plan["question"], plan.get("setup", []), [a.get("build", []) for a in plan["arms"]]])
    out = [f"the plan does not name {name} {HEADS[name]}" for name in NAMED[table] if HEADS[name] not in text]
    for root, found in sorted(env["prep"]["roots"].items()):
        name = ROOTS.get(root.split(":", 1)[1])
        if name and not found["commit"].startswith(HEADS[name]):
            out.append(f"{root} is at {found['commit'][:10]}, not at {name} {HEADS[name]}")
    return out


def arm_of(table, stem, column):
    """The arm a cell's figure comes from."""
    return stem if table != "T3" else stem + ("-jit" if column.endswith("-jit") else "-interp")


def record_problems(folder):
    """(table, reasons) of one record; the table is None when it cannot be told."""
    missing = [n for n in NEEDED + ("MANIFEST.sha256",) if not os.path.isfile(os.path.join(folder, n))]
    if missing:
        return None, [f"not a sealed run: no {', '.join(missing)}"]
    record = read_record(folder)
    plan, summary = record["plan"], record["summary"]
    table = PLANS.get(plan["id"])
    if table is None:
        return None, [f"plan {plan['id']} is none of {', '.join(PLANS)}"]
    named = f"{plan['id']}-{summary['plan_sha256'][:8]}"
    out = [] if os.path.basename(folder) == named else [f"the folder of this run is named {named}"]
    listed = sealed.read_sums(os.path.join(folder, "MANIFEST.sha256"))
    out += [f"{n} is not in the manifest" for n in NEEDED if n not in listed]
    out += sealed.original_problems(folder)
    if record["env"].get("run", {}).get("rough", True):
        out.append("a rough run")
    out += pairs.judge_twins(folder)[1] + head_problems(table, plan, record["env"])
    return table, list(dict.fromkeys(out))


def figure_problems(table, kept):
    """The arms of ROWS the kept summary has no figure of."""
    return [f"no {gen.FIGURES[unit]} of {arm_of(table, stem, column)} on {gen.TABLES[table].get('corpus', column)}"
            for stem, *_ in ROWS[table].values() for column, unit in gen.TABLES[table]["columns"].items()
            if figure_of(table, kept, stem, column, unit) is None]


def figure_of(table, kept, stem, column, unit):
    arms = kept["figures"].get(gen.TABLES[table].get("corpus", column), {"arms": {}})["arms"]
    return arms.get(arm_of(table, stem, column), {}).get(gen.FIGURES[unit])


def streams(artifacts):
    """The recorded token kinds by sha256, as the record hashed them."""
    of = {os.path.basename(path): a["sha256"][:12] for path, a in artifacts.items()}
    return f"token-kind streams sha256 doom {of['stream_doom.txt']}, lua {of['stream_lua.txt']}"


def build_words(column, unit, call, samples):
    """(measured, note) of a table-build cell."""
    if unit == "MB":
        return ("table build: whole-process heavy scope peak from prep of one builder call on the C grammar (812 states), not "
                "builder-only", "one prep run; MB of 10^6 bytes; the scope also holds the runner")
    return (f"table build: one call of {call} on the C grammar (812 states), table build only",
            f"median of {samples} runs, one call per process" + ("; warm JIT cache" if column.endswith("-jit") else ""))


def filled(cell, rec, kept, artifacts):
    """The cell with the figure and the evidence of its record."""
    table, column = cell["table"], cell["column"]
    stem, measured, commits, note = ROWS[table][cell["row"]]
    unit = gen.TABLES[table]["columns"][column]
    corpus = gen.TABLES[table].get("corpus", column)
    arm = arm_of(table, stem, column)
    ran = f"arm {arm}, workload {corpus}"
    if table == "T3":
        measured, how = build_words(column, unit, measured, kept["samples"])
        note = "; ".join(n for n in (how, note) if n)
    if arm == "stand-clang-net":
        ran = f"arm stand-clang-syntax less stand-clang-start, workload {corpus}-clang"
    if "{streams}" in commits:
        commits = commits.format(streams=streams(artifacts))
    return dict(cell, value=figure_of(table, kept, stem, column, unit), unit=unit, measured=measured, source=f"{corpus}:{arm}",
                record=rec, record_sha256=kept["manifest_sha256"], session=rec, level="E3 PROPERTY", missing="", note=note,
                commits=f"{commits}; bench-ab sha256 {kept['tools']['bench-ab sha256'][:12]}",
                command=f"bench-ab prep <plan> && heavy --exclusive -- bench-ab run <plan>, the plan of sha256 {kept['plan_sha256']}, "
                        f"then python3 stand/fill_base.py <the three records>; {ran}")


def write_cells(path, cells):
    with open(path, "w", encoding="utf-8", newline="") as f:
        w = csv.DictWriter(f, gen.COLUMNS, delimiter="\t", quoting=csv.QUOTE_NONE, quotechar=None, lineterminator="\n")
        w.writeheader()
        w.writerows(cells)


def judged(folders):
    """(table -> (folder, kept summary, artifacts), the reasons to refuse)"""
    of, refused = {}, []
    for folder in folders:
        table, reasons = record_problems(folder)
        if not reasons and table in of:
            reasons = [f"a second record of {table}"]
        if not reasons:
            kept = json.loads(sealed.redacted(folder))
            reasons = figure_problems(table, kept)
            of[table] = (folder, kept, sealed.read_json(os.path.join(folder, "artifacts.json")))
        refused += [f"{os.path.basename(folder)}: refused: {r}" for r in reasons]
    return of, refused


def fill(root, folders):
    """The reasons nothing was written, empty when the base is filled."""
    of, refused = judged(folders)
    if refused:
        return refused
    path = os.path.join(root, "stand", "cells.tsv")
    cells = gen.read_cells(path)
    want = {(t, r, c) for t, rows in ROWS.items() for r in rows for c in gen.TABLES[t]["columns"]}
    absent = want - {(c["table"], c["row"], c["column"]) for c in cells if c["base"] == gen.BASE}
    if absent:
        return [f"cells.tsv: no cell {' / '.join(key)} in the base {gen.BASE}" for key in sorted(absent)]
    for folder, _, _ in of.values():
        sealed.keep(folder, os.path.join(root, "stand", "records", os.path.basename(folder)))
    for i, cell in enumerate(cells):
        if cell["base"] == gen.BASE and (cell["table"], cell["row"], cell["column"]) in want:
            folder, kept, artifacts = of[cell["table"]]
            cells[i] = filled(cell, os.path.basename(folder), kept, artifacts)
    write_cells(path, cells)
    return []


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    ap.add_argument("records", nargs=3, metavar="record")
    args = ap.parse_args()
    try:
        refused = fill(args.root, [os.path.abspath(r) for r in args.records])
    except (OSError, ValueError, KeyError, TypeError, ZeroDivisionError) as e:
        refused = [f"cannot read the records: {type(e).__name__}: {e}"]
    if refused:
        print("\n".join(refused))
        return 1
    print("the base is filled; now run python3 stand/gen.py")
    return 0


if __name__ == "__main__":
    sys.exit(main())
