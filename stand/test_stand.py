#!/usr/bin/env python3
"""The stand's own tests: README.md against cells.tsv, the refusals of gen.py, and pairs.py and fill_base.py on synthetic
records."""
import csv
import hashlib
import json
import os
import re
import shutil
import socket
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import fill_base  # noqa: E402
import gen  # noqa: E402
import pairs  # noqa: E402
import sealed  # noqa: E402

RECORD = "parser-refs-86abb7f5"


def run(script, *args):
    p = subprocess.run([sys.executable, "-B", os.path.join(HERE, script), *args], stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, encoding="utf-8")
    return p.returncode, p.stdout


class Tables(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = tmp.name
        shutil.copy(os.path.join(ROOT, "README.md"), self.root)
        shutil.copytree(HERE, os.path.join(self.root, "stand"), ignore=shutil.ignore_patterns("__pycache__"))
        self.cells_path = os.path.join(self.root, "stand", "cells.tsv")
        self.cells = gen.read_cells(self.cells_path)

    def check(self, *args):
        return run("gen.py", "--root", self.root, *args)

    def write_cells(self):
        with open(self.cells_path, "w", encoding="utf-8", newline="") as f:
            w = csv.DictWriter(f, gen.COLUMNS, delimiter="\t", quoting=csv.QUOTE_NONE, quotechar=None, lineterminator="\n")
            w.writeheader()
            w.writerows(self.cells)

    def refused(self, text):
        self.write_cells()
        code, out = self.check("--check")
        self.assertEqual(code, 1, out)
        self.assertIn(text, out)

    def filled(self):
        return next(c for c in self.cells if c["value"] and c["base"] == gen.PREVIOUS)

    def empty(self):
        return next(c for c in self.cells if not c["value"])

    def edit(self, name, old, new):
        path = os.path.join(self.root, name)
        with open(path, encoding="utf-8", newline="") as f:
            text = f.read()
        self.assertIn(old, text)
        with open(path, "w", encoding="utf-8", newline="") as f:
            f.write(text.replace(old, new, 1))

    def test_repository_is_up_to_date(self):
        code, out = run("gen.py", "--check")
        self.assertEqual(code, 0, out)

    def test_edited_readme_is_refused_and_rewritten(self):
        self.edit("README.md", "| 14.94 |", "| 13.94 |")
        code, out = self.check("--check")
        self.assertEqual(code, 1, out)
        self.assertIn("README.md: the stand section", out)
        self.assertEqual(self.check()[0], 0)
        self.assertEqual(self.check("--check")[0], 0)

    def test_edited_note_of_an_empty_cell_is_refused(self):
        self.empty()["missing"] = "something else"
        self.refused("README.md: the stand section")

    def test_readme_without_markers(self):
        self.edit("README.md", gen.END, "")
        self.assertEqual(self.check("--check")[0], 1)

    def test_every_evidence_field_is_required(self):
        for field in gen.FILLED:
            with self.subTest(field=field):
                cell = self.filled()
                kept, cell[field] = cell[field], ""
                self.refused(f"a filled cell without {field}")
                cell[field] = kept

    def test_wrong_fields(self):
        for field, value, text in [("value", "14.95", "value 14.95, the record says 14.94"),
                                   ("unit", "s", "unit s in a column of ns/token"),
                                   ("measured", "automaton only: x", "measured does not start with"),
                                   ("level", "sure", "evidence level sure"),
                                   ("record", "other", "record other with manifest"),
                                   ("record_sha256", "0" * 64, "with manifest 000000000000 is not in records/"),
                                   ("source", "doom:no-such-arm", "the record says None"),
                                   ("source", "none:rd-jit", "the record says None"),
                                   ("source", "lua:rd-jit", "source corpus lua"),
                                   ("missing", "x", "filled and says something is missing"),
                                   ("column", "sqlite", "no such table or column")]:
            with self.subTest(field=field, value=value):
                cell = self.filled()
                kept, cell[field] = cell[field], value
                self.refused(text)
                cell[field] = kept

    def test_table_build_cells(self):
        cells = [c for c in self.cells if (c["base"], c["table"]) == (gen.PREVIOUS, "T3")]
        self.assertEqual(len(cells), 12)
        for cell in cells:
            with self.subTest(row=cell["row"], column=cell["column"]):
                kept, cell["value"] = cell["value"], cell["value"] + "1"
                self.refused(f"previous / T3 / {cell['row']} / {cell['column']}: value {kept}1, the record says {kept}")
                cell["value"] = kept

    def test_empty_cell_says_what_is_missing(self):
        self.empty()["missing"] = ""
        self.refused("empty and does not say what is missing")

    def test_grid(self):
        first = self.cells.pop(0)
        self.refused(f"{first['row']} / {first['column']}: no cell")
        self.cells += [first, first]
        self.refused("two cells")
        for base in (gen.BASE, gen.PREVIOUS):
            with self.subTest(base=base):
                self.cells = [c for c in self.cells if (c["base"], c["table"]) != (base, "T3")]
                self.refused(f"{base} / T3: no rows")

    def test_bases(self):
        cell = self.filled()
        cell["base"] = "2020"
        self.refused("2020 / T1 / RD (hand-written recursive descent) / doom: no such base")
        cell["base"] = gen.PREVIOUS
        present = next(c for c in self.cells if (c["base"], c["table"], c["column"]) == (gen.BASE, "T1", "doom"))
        kept = dict(present)
        present.update({k: v for k, v in cell.items() if k not in ("base", "row")})
        self.refused(f"record {RECORD} is in two bases")
        self.refused(f"the record {RECORD} has no A/A control")
        present.update(kept)
        cells = [dict.fromkeys(gen.COLUMNS, "") | {"base": gen.BASE, "table": "T1", "row": "r", "column": c, "value": "1",
                                                   "record": c} for c in ("doom", "lua")]
        self.assertIn(f"{gen.BASE} / T1: cells of 2 records: doom, lua", gen.grid_problems(cells, gen.BASE))
        self.assertNotIn("cells of", "".join(gen.grid_problems([dict(c, base=gen.PREVIOUS) for c in cells], gen.PREVIOUS)))

    def test_one_session_is_one_record(self):
        cell = {"base": gen.BASE, "table": "T1", "row": "r", "value": "1", "session": "s"}
        cells = [dict(cell, column="doom", record_sha256="a"), dict(cell, column="lua", record_sha256="b")]
        for c in cells:
            c.update((k, "") for k in gen.COLUMNS if k not in c)
        found = gen.problems(cells, os.path.join(HERE, "records"))
        self.assertIn(f"{gen.BASE} / T1 / r / lua: session s names two records", found)

    def test_columns(self):
        self.edit("stand/cells.tsv", "record_sha256", "record_sha")
        self.assertEqual(self.check("--check")[0], 1)

    def write_notes(self, *notes):
        with open(os.path.join(self.root, "stand", "notes.tsv"), "w", encoding="utf-8") as f:
            f.writelines("\t".join(n) + "\n" for n in (gen.NOTE_COLUMNS, *notes))

    def test_notes(self):
        self.write_notes((gen.PREVIOUS, "", "Of the old base."), (gen.BASE, "", "Of the base."),
                         (gen.PREVIOUS, "T1", "In `{record}`: {doom:lr-live-jit/rd-jit}, {lua:lr-live-jit/rd-jit}, "
                                              "{doom:clang-net/rd-jit}."))
        self.refused("README.md: the stand section")
        self.assertEqual(self.check()[0], 0)
        self.assertEqual(self.check("--check")[0], 0)
        with open(os.path.join(self.root, "README.md"), encoding="utf-8") as f:
            present, previous = f.read().split("### Previous base, older commits\n")
        self.assertIn("has tables of its own after them.\n\nOf the base.\n\n### Full parse with tree\n", present)
        self.assertIn("whose sessions are others.\n\nOf the old base.\n\n#### Full parse with tree\n", previous)
        self.assertIn(f" |\n\nIn `{RECORD}`: 5.75, 4.86, 27.89.\n\n#### Automaton only\n", previous)

    def test_wrong_notes(self):
        for note, text in [(("2020", "", "x"), "note 2020: no such base or table"),
                           ((gen.BASE, "T9", "x"), f"note {gen.BASE} / T9: no such base or table"),
                           ((gen.BASE, "T1", ""), f"note {gen.BASE} / T1: no text"),
                           ((gen.BASE, "", "{record}"), f"note {gen.BASE}: {{record}} names nothing"),
                           ((gen.PREVIOUS, "T2", "{record}"), "note previous / T2: {record} names nothing"),
                           ((gen.PREVIOUS, "T1", "{speed}"), "{speed} names nothing"),
                           ((gen.PREVIOUS, "T1", "{doom:none/rd-jit}"), "{doom:none/rd-jit} names nothing"),
                           ((gen.PREVIOUS, "T1", "{none:rd-jit/rd-jit}"), "{none:rd-jit/rd-jit} names nothing"),
                           ((gen.PREVIOUS, "T3", "{cgrammar:stand-dasbison-jit/stand-daslr1-jit}"), "names nothing")]:
            with self.subTest(note=note):
                self.write_notes(note)
                self.refused(text)
        self.write_notes((gen.BASE, "", "x"), (gen.BASE, "", "y"))
        self.refused(f"note {gen.BASE}: two notes")
        self.edit("stand/notes.tsv", "text", "words")
        self.refused("notes.tsv: columns are")

    def test_kept_files(self):
        folder = os.path.join(self.root, "stand", "records", RECORD)
        self.edit(f"stand/records/{RECORD}/MANIFEST.sha256", "report.md", "report.txt")
        self.refused("redacted.json is of another manifest")
        with open(os.path.join(folder, "report.md"), "w", encoding="utf-8"):
            pass
        self.refused("holds ['MANIFEST.sha256', 'redacted.json', 'redacted.sha256', 'report.md']")

    def test_no_machine_in_the_stand(self):
        host = re.compile(rf"\b{re.escape(socket.gethostname())}\b", re.I)
        paths = [os.path.join(ROOT, "README.md")]
        for folder, _, names in os.walk(HERE):
            paths += [os.path.join(folder, n) for n in names if not folder.endswith("__pycache__")]
        for path in paths:
            with open(path, encoding="utf-8") as f:
                text = f.read()
            for left in ("/" + "root/", "/" + "mnt/"):
                self.assertFalse(left in text, f"{path} holds {left}")
            self.assertIsNone(host.search(text), f"{path} holds the host name")


ARMS = [pairs.T_AA, pairs.T, pairs.D, pairs.D_AA]
D_SECONDS = [0.30, 0.31, 0.32, 0.33, 0.34, 0.35, 0.36]
RATIO = [2.0, 2.3, 2.1, 2.2, 2.4, 1.9, 2.5]
BOX = "/" + "root/box"
TWIN = [0.99, 1.01, 1.0, 0.98, 1.02, 1.0, 1.0]


class Synthetic(unittest.TestCase):
    """Records whose T / D ratios are RATIO: the drift of D_SECONDS is common to both and must not show."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.originals = tmp.name
        self.rec = os.path.join(tmp.name, "set", "synthetic")
        self.records = os.path.join(tmp.name, "kept")

    def write(self, name, text):
        os.makedirs(os.path.dirname(os.path.join(self.rec, name)), exist_ok=True)
        with open(os.path.join(self.rec, name), "w", encoding="utf-8", newline="") as f:
            f.write(text)

    def record(self, t_twin=TWIN, d_twin=TWIN, ratio=RATIO, quiet="quiet: test busy=1%", change=None, question="a question"):
        runs = []
        for w in ("doom", "lua"):
            for i, d in enumerate(D_SECONDS):
                seconds = {pairs.D: d, pairs.T: d * ratio[i], pairs.D_AA: d / d_twin[i], pairs.T_AA: d * ratio[i] / t_twin[i]}
                turn = (i + 2) // 2
                arms = [ARMS[(k + turn) % 4] for k in range(4)][::1 if i % 2 == 0 else -1]
                for pos, arm in enumerate(arms):
                    runs.append({"workload": w, "sample": i + 1, "position": pos, "arm": arm, "metric": seconds[arm],
                                 "valid": True, "start_ns": len(runs)})
        order = [{k: r[k] for k in ("workload", "sample", "position", "arm")} for r in runs]
        if change:
            change(runs)
        plan = {"id": "synthetic", "samples": 7, "workloads": [{"name": "doom"}, {"name": "lua"}], "question": question,
                "metric": {"kind": "wall"}, "arms": [{"name": a, "cmd": [BOX + "/bin/tool", "{args}"]} for a in ARMS]}
        self.write("plan.json", json.dumps(plan))
        self.write("order.json", json.dumps(order))
        self.write("report.md", quiet + "\n")
        cells = {w: {a: self.cell([r["metric"] for r in runs if (r["workload"], r["arm"]) == (w, a)]) for a in ARMS}
                 for w in ("doom", "lua")}
        cells["doom-clang"] = {"clang-syntax": self.cell([0.03]), "clang-start": self.cell([0.01])}
        self.write("summary.json", json.dumps({"cells": cells, "plan_sha256": "p", "quiet": quiet, "runs": {"total": 56}}))
        self.write("prep/out/doom__stand-t.txt", "units=2 toks=1000002 reps=30\n")
        self.write("prep/out/lua__stand-t.txt", "units=2 toks=1000002 reps=30\n")
        prep = {"host": "somebox", "roots": {"stand-t:das_root": {"commit": "c0", "path": BOX}}, "tree_commit": "c1",
                "tool_sha256": "t", "cc": "", "clang": "", "python": "", "kernel": "", "cpu": ""}
        self.write("env.json", json.dumps({"prep": prep, "run": {"start_date": "a", "end_date": "b"}}))
        self.write("raw/samples.jsonl", "".join(json.dumps(r) + "\n" for r in runs))
        sums = []
        for name in pairs.SEALED + ("summary.json", "env.json", "prep/out/doom__stand-t.txt", "prep/out/lua__stand-t.txt"):
            with open(os.path.join(self.rec, name), "rb") as f:
                sums.append(f"{hashlib.sha256(f.read()).hexdigest()}  {name}\n")
        self.write("MANIFEST.sha256", "".join(sums))

    def keep(self):
        self.write("../../kept/set/synthetic/redacted.json", sealed.redacted(self.rec))
        shutil.copy(os.path.join(self.rec, "MANIFEST.sha256"), os.path.join(self.records, "set", "synthetic"))
        sealed.write_sum(os.path.join(self.records, "set", "synthetic"))

    @staticmethod
    def cell(seconds):
        return {"median": sorted(seconds)[len(seconds) // 2], "min": min(seconds), "max": max(seconds), "valid": len(seconds)}

    def judged(self, code, *texts):
        got, out = run("pairs.py", self.rec)
        self.assertEqual(got, code, out)
        for text in texts:
            self.assertIn(text, out)
        return out


class Pairs(Synthetic):
    def test_known_ratios(self):
        self.record()
        out = self.judged(0, "VALID", "T / D     median 2.2000  IQR 2.0500..2.3500  outliers 0  adjacent in 5 of 7 samples",
                          "T / T-aa  median 1.0000  IQR 0.9950..1.0050", "14 of 14 A/A ratios within 1.00 +- 0.05",
                          "sample 1: stand-t, stand-d, stand-d-aa, stand-t-aa", "1:2.0000(+1)", "3:2.1000(+3)")
        self.assertEqual(out.count("== "), 2)

    def test_control_median(self):
        self.record(t_twin=[1.02] * 7, d_twin=[0.98] * 7)
        self.judged(0, "VALID")
        self.record(t_twin=[1.03] * 7)
        self.judged(3, "THE RUN DOES NOT COUNT", "doom: median of T / T-aa 1.0300 is not within 1.00 +- 0.02")
        self.record(d_twin=[0.97] * 7)
        self.judged(3, "THE RUN DOES NOT COUNT", "lua: median of D / D-aa 0.9700 is not within 1.00 +- 0.02")

    def test_control_share(self):
        self.record(t_twin=[1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.3], d_twin=[1.05, 0.95, 1.0, 1.0, 1.0, 1.0, 0.7])
        self.judged(0, "VALID", "12 of 14 A/A ratios")
        self.record(t_twin=[1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.3], d_twin=[1.0, 1.0, 1.0, 1.0, 1.0, 1.06, 0.7])
        out = self.judged(3, "doom: 11 of 14 A/A ratios within 1.00 +- 0.05, fewer than 80 %")
        self.assertNotIn("median of", out)

    def test_outlier_stays_in_the_figure(self):
        self.record(ratio=[2.0, 2.1, 2.2, 2.3, 2.4, 2.5, 9.0])
        self.judged(0, "VALID", "T / D     median 2.3000  IQR 2.1500..2.4500  outliers 1 (sample 7)", "7:9.0000(+1)")

    def test_noisy_run_does_not_count(self):
        self.record(quiet="NOT quiet: test")
        self.judged(3, "not a quiet exclusive one")

    def test_invalid_or_missing_run_does_not_count(self):
        self.record(change=lambda runs: runs[5].update(valid=False))
        self.judged(3, "doom: a run is missing or invalid")
        self.record(change=lambda runs: runs.pop())
        self.judged(3, "lua: a run is missing or invalid")

    def test_order_differs(self):
        self.record(change=lambda runs: runs[0].update(start_ns=1.5))
        self.judged(3, "did not start in the order")

    def test_changed_sample_is_not_sealed(self):
        self.record()
        with open(os.path.join(self.rec, "raw/samples.jsonl"), "a", encoding="utf-8") as f:
            f.write("\n")
        self.judged(3, "raw/samples.jsonl is not the sealed file")

    def test_no_record(self):
        self.judged(2, "cannot read the record")


class Sealed(Synthetic):
    """A kept record against its original, in a records folder of its own."""

    def setUp(self):
        super().setUp()
        self.record(question=f"does -I{'x'} read {BOX}/a.das:{BOX}/b.das on somebox, T/D of doom/lua?")
        self.keep()

    def found(self, originals=None):
        return sealed.problems(self.records, originals)

    def test_redacted(self):
        kept = sealed.read_json(os.path.join(self.records, "set/synthetic/redacted.json"))
        self.assertEqual(kept["measured"], "does -Ix read <path>/a.das:<path>/b.das on <host>, T/D of doom/lua?")
        self.assertEqual(kept["arms"]["stand-t"]["cmd"], ["<path>/tool", "{args}"])
        self.assertEqual(kept["commits"], {"das_root": "c0", "tree": "c1"})
        self.assertEqual(kept["busy_percent"], 1)
        self.assertEqual(kept["figures"]["doom"]["arms"]["stand-d"]["ns_per_token"], "11.00")
        self.assertEqual(kept["figures"]["doom"]["arms"]["clang-net"]["ns_per_token"], "20.00")
        self.assertEqual(kept["gate"]["counts"], True)
        self.assertEqual(kept["gate"]["table / direct-coded"]["doom"], {"median": 2.2, "q1": 2.05, "q3": 2.35, "outliers": 0})

    def test_a_path_the_redaction_misses(self):
        self.record(question="-I" + BOX + "/a.das")
        with self.assertRaises(ValueError):
            sealed.redacted(self.rec)

    def test_original_present_or_not(self):
        self.assertEqual(self.found(self.originals), ([], []))
        for originals in (None, self.records + "none"):
            self.assertEqual(self.found(originals), ([], ["records/set/synthetic: skipped: original not present"]))

    def test_kept_file_differs(self):
        path = os.path.join(self.records, "set/synthetic/redacted.json")
        with open(path, encoding="utf-8") as f:
            text = f.read()
        with open(path, "w", encoding="utf-8") as f:
            f.write(text.replace('"samples": 7', '"samples": 8'))
        named = "records/set/synthetic: redacted.json is not the file redacted.sha256 names"
        self.assertEqual(self.found()[0], [named])
        self.assertEqual(self.found(self.originals)[0], [named, "records/set/synthetic: redacted.json is not what the original gives"])
        sealed.write_sum(os.path.join(self.records, "set/synthetic"))
        self.assertEqual(self.found()[0], [])
        self.assertEqual(self.found(self.originals)[0], ["records/set/synthetic: redacted.json is not what the original gives"])

    def test_original_changed(self):
        self.write("report.md", "quiet: other\n")
        self.assertEqual(self.found(self.originals)[0], ["records/set/synthetic: original: report.md is not the sealed file"])
        self.record()
        self.assertEqual(self.found(self.originals)[0], ["records/set/synthetic: the original has another manifest"])

    def test_gate_and_the_cell(self):
        def cell():
            kept = sealed.read_json(os.path.join(self.records, "set/synthetic/redacted.json"))
            return dict(dict.fromkeys(gen.COLUMNS, "x"), base=gen.BASE, table="T2", row="r", column="doom", value="11.00", unit="ns/token",
                        measured="automaton only: x", source="doom:stand-d", record="set/synthetic", session="s", level="E3",
                        record_sha256=kept["manifest_sha256"], missing="")
        self.assertEqual(gen.cell_problems(cell(), self.records), [])
        self.assertIn("doom 2.20 (interquartile range 2.05..2.35, 0 outliers)", gen.render([dict(cell(), column=c) for c in
                      ("doom", "lua")] + [dict(cell(), table=t, column=c) for t in ("T1", "T3") for c in gen.TABLES[t]["columns"]],
                      self.records))
        self.record(t_twin=[1.5] * 7)
        self.keep()
        self.assertIn("does not count", "".join(gen.cell_problems(cell(), self.records)))


class Build(Synthetic):
    """A record of the table build: build_ms per arm, the scope peak in prep, no tokens and no paired gate."""

    ARMS = {"b-interp": ([], 549.433, 63127552), "b-jit": (["-jit"], 88.139, 130879488)}
    VALUES = {"time, interpreter": "549.433", "time, -jit": "88.139",
              "peak memory, interpreter": "63.127552", "peak memory, -jit": "130.879488"}

    def build_record(self, metric="build_ms", question="one builder call", variables=None):
        self.record()
        plan = {"id": sealed.NO_CONTROL[-1], "samples": 7, "question": question, "workloads": [{"name": "cgrammar"}],
                "metric": {"kind": "stdout_regex", "pattern": f"^{metric}=([0-9.]+)$"},
                "arms": [{"name": a, "cmd": [BOX + "/bin/daslang", *mode, "{args}"], "vars": variables or {}}
                         for a, (mode, _, _) in self.ARMS.items()]}
        self.write("plan.json", json.dumps(plan))
        cells = {a: {"median": ms, "min": ms - 1, "max": ms + 1, "valid": 7} for a, (_, ms, _) in self.ARMS.items()}
        self.write("summary.json", json.dumps({"cells": {"cgrammar": cells}, "plan_sha256": "p", "quiet": "quiet: busy=1%",
                                               "runs": {"total": 14}}))
        names = ["plan.json", "summary.json", "env.json"]
        for arm, (_, _, peak) in self.ARMS.items():
            names.append(f"prep/arm-{arm}.json")
            self.write(names[-1], json.dumps({"arm": arm, "scope_memory_peak": peak}))
        self.write("MANIFEST.sha256", "".join(f"{sealed.sha256(os.path.join(self.rec, n))}  {n}\n" for n in names))

    def build_cell(self, column, **changed):
        arm = "b-jit" if column.endswith("-jit") else "b-interp"
        return {**dict.fromkeys(gen.COLUMNS, "x"), "base": gen.PREVIOUS, "table": "T3", "row": "r", "column": column, "value": self.VALUES[column],
                "unit": gen.TABLES["T3"]["columns"][column], "measured": "table build: x", "source": f"cgrammar:{arm}",
                "record": "set/synthetic", "level": "E3", "missing": "",
                "record_sha256": sealed.sha256(os.path.join(self.rec, "MANIFEST.sha256")), **changed}

    def test_kept_summary(self):
        self.build_record()
        self.keep()
        kept = sealed.read_json(os.path.join(self.records, "set/synthetic/redacted.json"))
        self.assertEqual(kept["figures"], {"cgrammar": {"arms": {
            "b-interp": {"build_ms": "549.433", "min_ms": 548.433, "max_ms": 550.433, "runs": 7, "peak_mb": "63.127552"},
            "b-jit": {"build_ms": "88.139", "min_ms": 87.139, "max_ms": 89.139, "runs": 7, "peak_mb": "130.879488"}}}})
        self.assertFalse({"gate", "control"} & set(kept))
        self.assertEqual(kept["arms"]["b-jit"]["cmd"], ["<path>/daslang", "-jit", "{args}"])
        self.assertEqual(sealed.problems(self.records, self.originals), ([], []))
        self.write("prep/arm-b-jit.json", json.dumps({"arm": "b-jit", "scope_memory_peak": 1}))
        self.assertEqual(sealed.problems(self.records, self.originals)[0],
                         ["records/set/synthetic: original: prep/arm-b-jit.json is not the sealed file"])

    def test_kind_is_the_metric_of_the_record(self):
        self.build_record(metric="parse_s")
        self.assertEqual(sealed.redacted(self.rec).count('"figures": {}'), 1)

    def test_cells(self):
        self.build_record()
        self.keep()
        cells = [self.build_cell(column) for column in self.VALUES]
        for cell in cells:
            self.assertEqual(gen.cell_problems(cell, self.records), [])
        others = [dict(self.build_cell("time, -jit"), table=t, column=c) for t in ("T1", "T2") for c in gen.TABLES[t]["columns"]]
        text = gen.render(others + cells, self.records)
        self.assertIn("| | time, interpreter, ms | time, -jit, ms | peak memory, interpreter, MB | peak memory, -jit, MB |", text)
        self.assertIn("| r | 549.4 | 88.1 | 63.1 | 130.9 | table build: x |", text)

    def test_wrong_cells(self):
        self.build_record()
        self.keep()
        where = "previous / T3 / r / time, -jit: "
        for changed, finding in [({"value": "88.1"}, "value 88.1, the record says 88.139"),
                                 ({"value": "130.879488"}, "value 130.879488, the record says 88.139"),
                                 ({"value": "549.433", "source": "cgrammar:b-interp"}, "arm b-interp does not run in the column's mode"),
                                 ({"source": "cgrammar:none"}, "value 88.139, the record says None")]:
            with self.subTest(changed=changed):
                self.assertEqual(gen.cell_problems(self.build_cell("time, -jit", **changed), self.records), [where + finding])
        self.assertIn(where + "source corpus doom",
                      gen.cell_problems(self.build_cell("time, -jit", source="doom:b-jit"), self.records))

    def test_a_path_the_redaction_misses(self):
        for leak in ({"question": "-I" + BOX + "/a.das"}, {"variables": {"root": BOX}}):
            with self.subTest(leak=leak):
                self.build_record(**leak)
                with self.assertRaises(ValueError):
                    sealed.redacted(self.rec)


class Base(unittest.TestCase):
    """fill_base.py on three synthetic records of made-up seconds, in a copy of the stand."""

    PLAN_SHA = {"T1": "11aa" * 16, "T2": "22bb" * 16, "T3": "33cc" * 16}
    ARMS = {"T1": ["stand-rd-jit", "stand-rd-jit-aa", "stand-lr-live-jit", "stand-bison-tree", "stand-bison-tree-aa",
                   "stand-clang-start", "stand-clang-syntax"],
            "T2": ["stand-lr-replay-jit", "stand-lr-replay-jit-aa", "stand-t", "stand-d", "stand-bison-c", "stand-bison-c-most",
                   "stand-daslr1-exec", "stand-daslr1-exec-aa"],
            "T3": ["stand-dasbison-interp", "stand-dasbison-jit", "stand-daslr1-interp", "stand-daslr1-jit", "stand-daslr1-jit-aa",
                   "stand-daslr1-pr121-interp", "stand-daslr1-pr121-jit", "stand-daslr1-core-interp", "stand-daslr1-core-interp-aa",
                   "stand-daslr1-core-jit"]}
    QUESTION = "on " + ", ".join(f"{name} {commit}" for name, commit in fill_base.HEADS.items())

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = os.path.join(tmp.name, "repo")
        self.originals = os.path.join(tmp.name, "originals")
        shutil.copytree(HERE, os.path.join(self.root, "stand"), ignore=shutil.ignore_patterns("__pycache__"))
        shutil.copy(os.path.join(ROOT, "README.md"), self.root)
        self.folders = [self.record(t) for t in ("T1", "T2", "T3")]

    def record(self, table, quiet="quiet: test busy=1%", rough=False, change=None, twin=1.0, question=QUESTION, name=None,
               without=(), das_root=fill_base.HEADS["daslang"]):
        """Writes the record of one table; arm k takes k + 1 seconds, a twin 1 / twin of its arm."""
        plan_id = f"stand-base-{table.lower()}"
        folder = os.path.join(self.originals, name or f"{plan_id}-{self.PLAN_SHA[table][:8]}")
        arms = [a for a in self.ARMS[table] if a not in without]
        loads = {"T1": ["doom", "lua", "doom-clang", "lua-clang"], "T2": ["doom", "lua"], "T3": ["cgrammar"]}[table]
        plan_arms = []
        for a in arms:
            of = [w for w in loads if w.endswith("-clang") == ("-clang-" in a)]
            plan_arms.append({"name": a, "cmd": [BOX + "/bin/tool"] + ["-jit"] * a.replace("-aa", "").endswith("-jit"), "workloads": of})
        seconds = {a: float(self.ARMS[table].index(a) + 1) for a in arms}
        seconds.update({a: seconds[a[:-3]] / twin for a in arms if a.endswith("-aa")})
        runs = []
        for w in loads:
            own = [a["name"] for a in plan_arms if w in a["workloads"]]
            for s in range(1, 8):
                for pos, a in enumerate(own):
                    runs.append({"workload": w, "sample": s, "position": pos, "arm": a, "metric": seconds[a], "valid": True,
                                 "start_ns": len(runs)})
        order = [{k: r[k] for k in ("workload", "sample", "position", "arm")} for r in runs]
        if change:
            change(runs)
        cells = {w: {a["name"]: Synthetic.cell([seconds[a["name"]]] * 7) for a in plan_arms if w in a["workloads"]} for w in loads}
        metric = "build_ms" if table == "T3" else "parse_s"
        roots = {f"{arms[0]}:das_root": {"commit": das_root + "0" * 30, "path": BOX}}
        prep = {"host": "somebox", "roots": roots, "tree_commit": "c1", "tool_sha256": "t" * 64, "cc": "", "clang": "",
                "python": "", "kernel": "", "cpu": ""}
        files = {
            "plan.json": {"id": plan_id, "samples": 7, "question": question, "workloads": [{"name": w} for w in loads],
                          "metric": {"kind": "stdout_regex", "pattern": f"^{metric}=([0-9.]+)$"}, "arms": plan_arms},
            "order.json": order, "artifacts.json": {f"{BOX}/stream_{c}.txt": {"sha256": c * 16} for c in ("doom", "lua")},
            "summary.json": {"cells": cells, "plan_sha256": self.PLAN_SHA[table], "quiet": quiet, "runs": {"total": len(runs)}},
            "env.json": {"prep": prep, "run": {"rough": rough, "start_date": "a", "end_date": "b"}},
            **{f"prep/arm-{a}.json": {"arm": a, "scope_memory_peak": 1000000 * (i + 50)} for i, a in enumerate(arms)}}
        texts = {n: json.dumps(v) for n, v in files.items()}
        texts["report.md"] = quiet + "\n"
        texts["raw/samples.jsonl"] = "".join(json.dumps(r) + "\n" for r in runs)
        if table != "T3":
            texts.update({f"prep/out/{w}__{arms[0]}.txt": "units=2 toks=1000002 reps=30\n" for w in ("doom", "lua")})
        for n, text in texts.items():
            os.makedirs(os.path.dirname(os.path.join(folder, n)), exist_ok=True)
            with open(os.path.join(folder, n), "w", encoding="utf-8", newline="") as f:
                f.write(text)
        with open(os.path.join(folder, "MANIFEST.sha256"), "w", encoding="utf-8", newline="") as f:
            f.writelines(f"{sealed.sha256(os.path.join(folder, n))}  {n}\n" for n in sorted(texts))
        return folder

    def fill(self, *folders):
        return run("fill_base.py", "--root", self.root, *(folders or self.folders))

    def tree(self):
        """Every file of the copy with its sha256."""
        return {os.path.join(d, n): sealed.sha256(os.path.join(d, n)) for d, _, names in os.walk(self.root) for n in names}

    def refused(self, *texts):
        before = self.tree()
        code, out = self.fill()
        self.assertEqual(code, 1, out)
        for text in texts:
            self.assertIn(text, out)
        self.assertEqual(self.tree(), before)

    def test_filled(self):
        before = gen.read_cells(os.path.join(self.root, "stand", "cells.tsv"))
        self.assertEqual(self.fill(), (0, "the base is filled; now run python3 stand/gen.py\n"))
        code, out = run("gen.py", "--root", self.root, "--originals", self.originals)
        self.assertEqual(code, 0, out)
        cells = gen.read_cells(os.path.join(self.root, "stand", "cells.tsv"))
        self.assertEqual([c for c in cells if c["base"] == gen.PREVIOUS], [c for c in before if c["base"] == gen.PREVIOUS])
        own = {(c["table"], c["row"], c["column"]): c for c in cells if c["base"] == gen.BASE}
        self.assertEqual([k for k, c in own.items() if not c["value"]],
                         [("T1", "LR-code (direct-coded)", "doom"), ("T1", "LR-code (direct-coded)", "lua")])
        for key, value in {("T1", "RD (hand-written recursive descent)", "doom"): "33.33",
                           ("T1", "GNU Bison with actions", "lua"): "133.3",
                           ("T1", "clang `-fsyntax-only`", "doom"): "1000.",
                           ("T2", "dasLR1 executor", "doom"): "233.3",
                           ("T3", fill_base.CORE_ROW, "time, interpreter"): "8.0",
                           ("T3", fill_base.CORE_ROW, "peak memory, -jit"): "59.0"}.items():
            self.assertEqual(own[key]["value"], value, key)
        executor = own["T2", "dasLR1 executor", "doom"]
        rec = os.path.basename(self.folders[1])
        self.assertEqual((executor["record"], executor["session"], executor["source"], executor["unit"], executor["level"]),
                         (rec, rec, "doom:stand-daslr1-exec", "ns/token", "E3 PROPERTY"))
        self.assertEqual(executor["record_sha256"], sealed.sha256(os.path.join(self.folders[1], "MANIFEST.sha256")))
        self.assertIn("over the resolved tables", executor["measured"])
        self.assertIn("token-kind streams sha256 doom doomdoomdoom, lua lualualualua", executor["commits"])
        self.assertIn(f"the plan of sha256 {self.PLAN_SHA['T2']}", executor["command"])
        with open(os.path.join(self.root, "README.md"), encoding="utf-8") as f:
            readme = f.read()
        self.assertIn("A/A control, median ratio of an arm to its own twin: doom `stand-daslr1-exec` 1.000, `stand-lr-replay-jit` "
                      "1.000 (14 of 14 A/A ratios within 1.00 +- 0.05)", readme)
        self.assertIn("doom-clang has no twin", readme)
        after = self.tree()
        self.assertEqual(self.fill()[0], 0)
        self.assertEqual(self.tree(), after)

    def test_not_quiet_or_not_exclusive(self):
        for quiet in ("NOT quiet: heavy exclusive log: busy=9%", "quiet state unknown: run was given no --heavy-label",
                      "ROUGH - not exclusive or reduced; these numbers are not a result"):
            with self.subTest(quiet=quiet):
                self.record("T2", quiet=quiet)
                self.refused(f"stand-base-t2-22bb22bb: refused: the run is not a quiet exclusive one: {quiet}")
        self.record("T2", rough=True)
        self.refused("refused: a rough run")

    def test_control_fails(self):
        self.record("T1", twin=1.03)
        self.refused("stand-base-t1-11aa11aa: refused: doom: median of stand-rd-jit / stand-rd-jit-aa 1.0300 is not within",
                     "lua: median of stand-bison-tree / stand-bison-tree-aa 1.0300")
        self.record("T1", twin=1.02)
        self.record("T3", change=lambda runs: [r.update(metric=r["metric"] * 2) for r in runs
                                               if r["arm"].endswith("-aa") and r["sample"] < 3])
        self.refused("stand-base-t3-33cc33cc: refused: cgrammar: 10 of 14 A/A ratios within 1.00 +- 0.05, fewer than 80 %")
        self.record("T3", without=("stand-daslr1-jit-aa", "stand-daslr1-core-interp-aa"))
        self.refused("no workload has an A/A control")

    def test_runs(self):
        for change, text in [(lambda runs: runs[-1].update(valid=False), "lua-clang: a run is missing or invalid"),
                             (lambda runs: runs.pop(), "lua-clang: a run is missing or invalid"),
                             (lambda runs: runs[0].update(start_ns=1.5), "did not start in the order")]:
            with self.subTest(text=text):
                self.record("T1", change=change)
                self.refused(text)

    def test_seal(self):
        with open(os.path.join(self.folders[2], "summary.json"), "a", encoding="utf-8") as f:
            f.write("\n")
        self.refused("stand-base-t3-33cc33cc: refused: summary.json is not the sealed file")
        os.remove(os.path.join(self.folders[2], "report.md"))
        self.refused("not a sealed run: no report.md")

    def test_another_plan(self):
        self.record("T1", question=self.QUESTION.replace(fill_base.HEADS["c2das-re"], "00000000"))
        self.refused("the plan does not name c2das-re " + fill_base.HEADS["c2das-re"])
        self.record("T1", das_root="0123456789")
        self.refused("stand-rd-jit:das_root is at 0123456789, not at daslang")
        self.record("T1", without=("stand-lr-live-jit",))
        self.refused("no ns_per_token of stand-lr-live-jit on doom")
        self.folders[0] = self.record("T1", name="stand-base-t1-11aa11aa-rough-1")
        self.refused("the folder of this run is named stand-base-t1-11aa11aa")
        self.folders[0] = self.folders[1]
        self.refused("a second record of T2")

    def test_pairs_reads_the_twins(self):
        code, out = run("pairs.py", self.folders[0])
        self.assertEqual(code, 0, out)
        self.assertIn("doom: stand-rd-jit / stand-rd-jit-aa median 1.0000", out)
        self.assertIn("lua-clang: no arm has a twin", out)
        code, out = run("pairs.py", self.record("T1", twin=1.03))
        self.assertEqual(code, 3, out)

    def test_control_and_the_cell(self):
        self.fill()
        self.record("T2", twin=1.5)
        folder = os.path.join(self.root, "stand", "records", os.path.basename(self.folders[1]))
        sealed.keep(self.folders[1], folder)
        cell = next(c for c in gen.read_cells(os.path.join(self.root, "stand", "cells.tsv")) if c["table"] == "T2")
        cell["record_sha256"] = sealed.sha256(os.path.join(folder, "MANIFEST.sha256"))
        self.assertIn("the A/A control says the run of", "".join(gen.cell_problems(cell, os.path.dirname(folder))))


if __name__ == "__main__":
    unittest.main()
