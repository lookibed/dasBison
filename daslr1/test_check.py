#!/usr/bin/env python3
"""check.py on this repository's snapshot and on damaged copies of it; --repo on a small git repository made here."""
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
SOURCE = "modules/dasLR1/lr1/lr1.das"


def check(*args):
    p = subprocess.run([sys.executable, "-I", "-B", os.path.join(HERE, "check.py"), *args], stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, encoding="utf-8")
    return p.returncode, p.stdout


class Snapshot(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = os.path.join(tmp.name, "daslr1")
        self.core = os.path.join(self.root, "_pinned", "lr1", "lr1_core.das")
        self.repo = os.path.join(tmp.name, "repo")
        shutil.copytree(HERE, self.root, ignore=shutil.ignore_patterns("*.py", "__pycache__"))
        with open(os.path.join(self.root, "pin.json"), encoding="utf-8") as f:
            self.pin = json.load(f)
        self.entry = self.pin["files"]["lr1/lr1_core.das"]

    def write_pin(self):
        with open(os.path.join(self.root, "pin.json"), "w", encoding="utf-8") as f:
            json.dump(self.pin, f)

    def append(self, text):
        with open(self.core, "ab") as f:
            f.write(text)

    def green(self, *args):
        self.assertEqual(check("--root", self.root, *args)[0], 0)

    def red(self, finding, *args):
        code, out = check("--root", self.root, *args)
        self.assertEqual((code, out.count("\n")), (1, 1), out)
        self.assertTrue(out.startswith(finding), out)

    def test_repository(self):
        code, out = check()
        self.assertEqual(code, 0, out)

    def test_changed_bytes(self):
        for name in self.pin["files"]:
            with self.subTest(name=name):
                path = os.path.join(self.root, "_pinned", name)
                with open(path, "rb") as f:
                    kept = f.read()
                with open(path, "ab") as f:
                    f.write(b"\n")
                self.red(f"_pinned/{name}: blob ")
                with open(path, "wb") as f:
                    f.write(kept)
        self.green()

    def test_missing_file(self):
        os.unlink(self.core)
        self.red("_pinned/lr1/lr1_core.das: in the record, not in the snapshot")

    def test_extra_file(self):
        os.mkdir(os.path.join(self.root, "_pinned", "sub"))
        shutil.copy(self.core, os.path.join(self.root, "_pinned", "sub"))
        self.red("_pinned/sub/lr1_core.das: in the snapshot, not in the record")

    @unittest.skipIf(os.name == "nt", "a link needs a privilege there")
    def test_links(self):
        up = os.path.join(self.root, "_pinned", "up")
        os.symlink("..", up)
        self.red("_pinned/up: not a regular file")
        os.unlink(up)
        os.rename(self.core, os.path.join(self.root, "elsewhere"))
        os.symlink("../../elsewhere", self.core)
        self.red("_pinned/lr1/lr1_core.das: not a regular file")

    def test_broken_records(self):
        commit = self.pin["commit"]
        for changed, finding in [({"commit": commit[:12]}, "pin.json: commit "), ({"commit": commit + "\n"}, "pin.json: commit "),
                                 ({"commit": 1}, "pin.json: commit "), ({"files": {}}, "pin.json: names no file"),
                                 ({"files": {"lr1_core.das": "x"}}, "pin.json: not a pin record")]:
            with self.subTest(changed=changed):
                kept = dict(self.pin)
                self.pin.update(changed)
                self.write_pin()
                self.red(finding)
                self.pin = kept
        os.unlink(os.path.join(self.root, "pin.json"))
        self.red("pin.json: not a pin record")

    def git(self, *args):
        return subprocess.run(["git", "-C", self.repo, "-c", "user.name=t", "-c", "user.email=t@localhost", "-c", "core.autocrlf=false",
                               "-c", "commit.gpgsign=false", *args], stdout=subprocess.PIPE, encoding="utf-8", check=True).stdout.strip()

    @unittest.skipUnless(shutil.which("git"), "--repo needs git")
    def test_against_a_repository(self):
        self.red(f"pin.json: commit {self.pin['commit']} is not in ", "--repo", self.repo)
        for name, entry in self.pin["files"].items():
            at = os.path.join(self.repo, entry["source"])
            os.makedirs(os.path.dirname(at), exist_ok=True)
            shutil.copy(os.path.join(self.root, "_pinned", name), at)
        self.git("init", "-q")
        self.git("add", ".")
        self.git("commit", "-q", "-m", "x")
        self.pin["commit"] = self.git("rev-parse", "HEAD")
        self.write_pin()
        self.green("--repo", self.repo)
        self.green("--repo", os.path.join(self.repo, "modules"))
        self.entry["source"] = os.path.dirname(SOURCE)
        self.write_pin()
        self.red(f"pin.json: {os.path.dirname(SOURCE)}: no such file in commit ", "--repo", self.repo)
        self.append(b"\n")
        self.entry.update(source=SOURCE, blob=self.git("hash-object", "--no-filters", self.core))
        self.write_pin()
        self.green()
        self.red(f"pin.json: {SOURCE}: blob ", "--repo", self.repo)
        self.pin["commit"] = self.git("rev-parse", "HEAD^{tree}")
        self.write_pin()
        self.red("pin.json: commit ", "--repo", self.repo)


if __name__ == "__main__":
    unittest.main()
