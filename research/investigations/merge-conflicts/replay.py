#!/usr/bin/env python3
"""Count the merges of main into work branches that conflicted, by replaying
each with `git merge-tree`, and what some other layouts would have left.

    python3 -I replay.py SINCE UNTIL        (dates as git log reads them)

Run it anywhere in the repository. It reads every ref, so the same window can
count differently once branches are deleted. See README.md here.
"""
import collections
import os
import re
import subprocess
import sys
import tempfile

THEOREMS = "proof/Whitefoot/theorems.txt"
SOUNDNESS = "design/decisions/language/soundness-proof.md"
# A decision whose name says it records how proof work was divided.
DIVISION = re.compile(r"-(parts|pieces|items|blocks)\b|-in-[a-z-]+-(parts|items|pieces)|piece|-part\b|blocks-joined")
ENTRY = re.compile(r"^\w+ L\d+ (open|proved)")


def git(*args):
    return subprocess.run(["git", *args], capture_output=True, text=True, errors="replace").stdout


def conflicts(ours, base, theirs, directory):
    for name, text in zip("obt", (ours, base, theirs)):
        with open(os.path.join(directory, name), "w") as out:
            out.write(text)
    paths = [os.path.join(directory, name) for name in "obt"]
    return subprocess.run(["git", "merge-file", "-p", *paths], capture_output=True).returncode != 0


def only_additions(ours, base, theirs, directory):
    """Whether the merge conflicts textually, and whether every conflicting
    hunk is text both sides added where the base has none."""
    for name, text in zip("obt", (ours, base, theirs)):
        with open(os.path.join(directory, name), "w") as out:
            out.write(text)
    paths = [os.path.join(directory, name) for name in "obt"]
    run = subprocess.run(["git", "merge-file", "-p", "--diff3", *paths],
                         capture_output=True, text=True, errors="replace")
    if run.returncode <= 0:
        return False, False
    hunks = re.findall(r"(?ms)^\|\|\|\|\|\|\|[^\n]*\n(.*?)^=======$", run.stdout)
    return True, all(not hunk.strip() for hunk in hunks)


def entries(text):
    return [line for line in text.split("\n") if ENTRY.match(line)]


def sorted_apart(text):
    return "".join(line + "\n\n" for line in sorted(entries(text)))


def by_part(text):
    parts = collections.defaultdict(str)
    for line in entries(text):
        parts[line.split()[1]] += line + "\n"
    return parts


def without_divisions(text):
    head, *rest = re.split(r"(?m)^(?=### decision )", text)
    return head + "".join(d.rstrip("\n") + "\n\n" for d in rest if not DIVISION.search(d.split("\n")[0]))


def main():
    since, until = sys.argv[1], sys.argv[2]
    merges, total, per_file = [], 0, collections.Counter()
    log = git("log", "--all", "--merges", f"--since={since}", f"--until={until}", "--format=%H|%P|%s")
    for line in log.splitlines():
        commit, parents, subject = line.split("|", 2)
        parents = parents.split()
        if len(parents) != 2 or "work" not in subject:
            continue
        total += 1
        run = subprocess.run(["git", "merge-tree", "--write-tree", "--name-only", "--no-messages", *parents],
                             capture_output=True, text=True, errors="replace")
        if run.returncode != 1:
            continue
        files = sorted(set(filter(None, run.stdout.split("\n")[1:])))
        merges.append((parents, files))
        per_file.update(files)
    print(f"merges replayed: {total}, conflicting: {len(merges)}")
    for name, count in per_file.most_common(20):
        print(f"{count:5} {name}")

    layouts = collections.Counter()
    with tempfile.TemporaryDirectory() as directory:
        for parents, files in merges:
            base = git("merge-base", *parents).strip()
            for name, rewrites in (
                (THEOREMS, {"one blank line between entries": lambda t: "".join(l + "\n\n" for l in t.split("\n") if l),
                            "sorted by name, one blank line between": sorted_apart}),
                (SOUNDNESS, {"no decisions on the division of proof work": without_divisions}),
            ):
                if name not in files:
                    continue
                texts = [git("show", f"{c}:{name}") for c in (parents[0], base, parents[1])]
                layouts[name, "as it was"] += 1
                for label, rewrite in rewrites.items():
                    layouts[name, label] += conflicts(*map(rewrite, texts), directory)
                if name == THEOREMS:
                    split = [by_part(t) for t in texts]
                    keys = set().union(*split)
                    layouts[name, "one file for each part"] += any(
                        conflicts(*(s[k] for s in split), directory) for k in keys)
        # A prediction for the chosen layouts: the merges that would still
        # conflict, the frozen design log's aside. It takes every conflict in
        # a part's research record as gone, which is its upper bound.
        union = ("proof/Whitefoot.lean", "proof/Fixtures.lean")
        # The theorem table goes away: no shared file is left to conflict.
        rewrites = {SOUNDNESS: without_divisions}
        remaining = counted = 0
        left, textual, added = (collections.Counter() for _ in range(3))
        for parents, files in merges:
            files = [f for f in files if f != "design/log.md"]
            if not files:
                continue
            counted += 1
            base = git("merge-base", *parents).strip()

            def stays(name):
                if name in union or name == THEOREMS or name.startswith("tests/conformance/next/ledger/"):
                    return False
                if name.startswith("research/investigations/spec-redesign/LEAN-"):
                    return False
                if name not in rewrites:
                    return True
                texts = [git("show", f"{c}:{name}") for c in (parents[0], base, parents[1])]
                return conflicts(*map(rewrites[name], texts), directory)

            kept = [f for f in files if stays(f)]
            remaining += bool(kept)
            left.update(kept)
            for name in kept:
                texts = [git("show", f"{c}:{name}") for c in (parents[0], base, parents[1])]
                conflicting, additions = only_additions(*texts, directory)
                textual[name] += conflicting
                added[name] += additions
        print(f"under the chosen layouts {remaining} of {counted} conflicting merges would remain")
        print("files still conflicting under them (conflicting, textually, only additions):")
        for name, count in left.most_common(25):
            print(f"{count:5} {textual[name]:5} {added[name]:5} {name}")
        print(f"of {sum(textual.values())} textual file conflicts left, {sum(added.values())} only add text")
        kinds = collections.Counter(name.split("/")[0] for name in left.elements())
        print("file conflicts still there, by top directory:", dict(kinds))
    for (name, label), count in sorted(layouts.items()):
        print(f"{count:5} {name}: {label}")


if __name__ == "__main__":
    main()
