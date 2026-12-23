#!/usr/bin/env python3
"""The core's snapshot against its pin record: daslr1/_pinned/ holds the files daslr1/pin.json names, byte for byte.

usage: check.py [--root DIR] [--repo GIT_DIR]

Prints one line per finding and exits 1, or exits 0. Without --repo the copy is compared with the record alone; with it
the record is also compared with the commit it names in that git repository.
"""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys

SNAPSHOT = "_pinned"


def read_pin(path):
    """(commit, {file: (source path, blob id)}); ValueError when the record is not one"""
    try:
        with open(path, encoding="utf-8") as f:
            pin = json.load(f)
        commit, files = pin["commit"], {name: (e["source"], e["blob"]) for name, e in pin["files"].items()}
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as e:
        raise ValueError(f"pin.json: not a pin record: {e!r}") from e
    if not isinstance(commit, str) or not re.fullmatch("[0-9a-f]{40}", commit):
        raise ValueError(f"pin.json: commit {commit!r} is not a full commit id")
    if not files:
        raise ValueError("pin.json: names no file")
    return commit, files


def blob_id(path):
    with open(path, "rb") as f:
        data = f.read()
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def snapshot_files(folder):
    """{path in the snapshot: its blob id, None for anything but a regular file}"""
    found = {}
    for at, dirs, names in os.walk(folder):
        for name in names + [d for d in dirs if os.path.islink(os.path.join(at, d))]:
            path = os.path.join(at, name)
            regular = os.path.isfile(path) and not os.path.islink(path)
            found[os.path.relpath(path, folder).replace(os.sep, "/")] = blob_id(path) if regular else None
    return found


def copy_problems(files, found):
    out = []
    for name in sorted(files.keys() | found.keys()):
        where = f"{SNAPSHOT}/{name}: "
        if name not in found:
            out.append(where + "in the record, not in the snapshot")
        elif found[name] is None:
            out.append(where + "not a regular file")
        elif name not in files:
            out.append(where + "in the snapshot, not in the record")
        elif found[name] != files[name][1]:
            out.append(where + f"blob {found[name]}, the record says {files[name][1]}")
    return out


def git(repo, *args):
    return subprocess.run(["git", "-C", repo, *args], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, encoding="utf-8")


def record_problems(commit, files, repo):
    if git(repo, "cat-file", "-e", commit + "^{commit}").returncode != 0:
        return [f"pin.json: commit {commit} is not in {repo}"]
    out = []
    for source, blob in sorted(files.values()):
        entry = git(repo, "ls-tree", "--full-tree", commit, "--", source).stdout.split()
        if entry[1:2] != ["blob"]:
            out.append(f"pin.json: {source}: no such file in commit {commit}")
        elif entry[2] != blob:
            out.append(f"pin.json: {source}: blob {entry[2]} in commit {commit}, the record says {blob}")
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=os.path.dirname(os.path.abspath(__file__)))
    ap.add_argument("--repo", help="a git repository that holds the pinned commit")
    args = ap.parse_args()
    try:
        commit, files = read_pin(os.path.join(args.root, "pin.json"))
    except ValueError as e:
        print(e)
        return 1
    found = copy_problems(files, snapshot_files(os.path.join(args.root, SNAPSHOT)))
    if args.repo:
        found += record_problems(commit, files, args.repo)
    if found:
        print("\n".join(found))
        return 1
    print(f"core snapshot: {len(files)} file(s) as recorded for commit {commit}"
          + (f", and the record is that commit's in {args.repo}" if args.repo else "; the commit itself not consulted"))
    return 0


if __name__ == "__main__":
    sys.exit(main())
