"""Keep Cargo's build script fresh across checkouts on hosted runners.

Cargo checks rerun-if-changed by time even with content fingerprints. Save
the times before building. Restore them only if the whole set, including
names in the watched directory, still matches. An unlisted input keeps its
checkout time, so adding another watch to build.rs can only cost a rebuild.
"""

import hashlib
import json
import os
from pathlib import Path


def inputs():
    yield Path("compiler/build.rs")
    for root in (Path("spec"), Path("spec/next")):
        yield root / "kernel-spec.md"
        yield root / "kernel-appendix.md"
    rules = Path("spec/next/rules")
    yield rules
    yield from rules.rglob("*")
    src = Path("compiler/src")
    yield src / "semantic/kernel/property/source.rs"
    yield src / "spec/sha256.rs"
    yield src / "syntax/grammar/generator.rs"
    yield from (src / "syntax/grammar/generator").glob("*.rs")


def match_inputs(paths, record):
    digests = {}
    for path in paths:
        if path.is_symlink() or not (path.is_dir() or path.is_file()):
            raise SystemExit(f"unexpected build input {path}")
        digests[str(path)] = None if path.is_dir() else hashlib.sha256(path.read_bytes()).hexdigest()

    if record.exists():
        saved = json.loads(record.read_text())
        if saved["digests"] == digests:
            for path in paths:
                os.utime(path, ns=(path.stat().st_atime_ns, saved["times"][str(path)]))
            print("Restored build script input times")
            return

    record.parent.mkdir(parents=True, exist_ok=True)
    times = {str(path): path.stat().st_mtime_ns for path in paths}
    record.write_text(json.dumps({"digests": digests, "times": times}))
    print("Recorded new build script inputs")


if __name__ == "__main__":
    match_inputs(list(inputs()), Path("compiler/target/build-inputs.json"))
