"""Validate the engine's batch input against the commit a workflow checks."""

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys


def unique_fields(pairs):
    fields = {}
    for key, value in pairs:
        if key in fields:
            raise ValueError(f"duplicate field {key}")
        fields[key] = value
    return fields


def parse(text):
    return json.loads(text, object_pairs_hook=unique_fields)


def compact(value):
    return json.dumps(value, separators=(",", ":"), ensure_ascii=False)


def fields(value, *keys):
    if not isinstance(value, dict) or value.keys() != set(keys):
        raise ValueError(f"expected fields {', '.join(keys)}")
    return {key: value[key] for key in keys}


def sha(value):
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{40}", value)


def number(value):
    return type(value) is int and value > 0


def manifest_with_digest(value, digest):
    manifest = fields(value, "version", "base", "works", "tail")
    if type(manifest["version"]) is not int or manifest["version"] != 1:
        raise ValueError("unsupported batch manifest version")
    if not sha(manifest["base"]) or not sha(manifest["tail"]):
        raise ValueError("the base and tail must be full Git commit IDs")
    works = manifest["works"]
    if not isinstance(works, list) or not works:
        raise ValueError("the batch must contain at least one work")
    manifest["works"] = [fields(work, "work", "item", "head", "commit") for work in works]
    for work in manifest["works"]:
        if not number(work["work"]) or not number(work["item"]):
            raise ValueError("work and item must be positive integers")
        if not sha(work["head"]) or not sha(work["commit"]):
            raise ValueError("each original head and landing must be full Git commit IDs")
    if manifest["works"][-1]["commit"] != manifest["tail"]:
        raise ValueError("the last landing differs from the batch tail")
    if hashlib.sha256(compact(manifest).encode()).hexdigest() != digest:
        raise ValueError("the batch manifest SHA-256 does not match")
    return manifest


def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()


def merges_main(work):
    """Whether a commit takes in a main that moved. The engine gives such a merge this subject and no other."""
    said = git("show", "-s", "--format=%B", work["commit"])
    return said.split("\n", 1)[0] == f"Merge main at {work['head']}"


def boundaries(manifest):
    previous = manifest["base"]
    for work in manifest["works"]:
        yield previous, work
        previous = work["commit"]


def checked_batch():
    envelope = fields(parse(os.environ["WHITEFOOT_LOT_MANIFEST"]), "manifest", "sha256")
    manifest = manifest_with_digest(envelope["manifest"], envelope["sha256"])
    if manifest["tail"] != git("rev-parse", "HEAD"):
        raise ValueError("the batch tail differs from the checkout")
    # The merges of the works come first. After them come repairs, each an
    # ordinary commit whose recorded head is the commit it stands on, and merges
    # of a main that moved.
    works_end = False
    for index, (previous, work) in enumerate(boundaries(manifest)):
        parents = git("show", "-s", "--format=%P", work["commit"]).split()
        repair = index > 0 and work["head"] == previous
        works_end = works_end or repair or (index > 0 and merges_main(work))
        if parents != ([previous] if repair else [previous, work["head"]]):
            raise ValueError(f"work {work['work']} has incorrect landing parents")
        if works_end and not repair and not merges_main(work):
            raise ValueError(f"work {work['work']} is merged after a repair")
    return manifest, envelope["sha256"]


def check_dispatch(tail):
    event = parse(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    inputs = event["inputs"]
    if inputs.get("commit") != tail:
        raise ValueError("the dispatch commit must be the full batch tail SHA")
    if not inputs.get("call"):
        raise ValueError("a batch dispatch requires a call")


def main():
    manifest, digest = checked_batch()
    command, *args = sys.argv[1:]
    if command in ("dispatch-base", "receipt"):
        check_dispatch(manifest["tail"])
    if command in ("base", "dispatch-base", "receipt"):
        works = ", ".join(str(work["work"]) for work in manifest["works"])
        print(
            f"batch manifest {digest}: works {works}, base {manifest['base']}, checkout {manifest['tail']}",
            file=sys.stderr,
        )
    if command in ("base", "dispatch-base") and not args:
        print(manifest["base"])
    elif command == "boundaries" and not args:
        for previous, work in boundaries(manifest):
            print(previous, work["commit"], work["head"] if merges_main(work) else "")
    elif command == "receipt" and len(args) == 1:
        print(compact({
            "commit": manifest["tail"], "sha256": digest, "workflow": args[0],
            "run": int(os.environ["GITHUB_RUN_ID"]),
        }))
    else:
        raise ValueError("expected base, dispatch-base, boundaries, or receipt WORKFLOW")


if __name__ == "__main__":
    try:
        main()
    except (KeyError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"batch manifest: {error}")
