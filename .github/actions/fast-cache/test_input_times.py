"""A fresh checkout can reuse times only for the same set of inputs."""

import os
import tempfile
from pathlib import Path

from input_times import match_inputs


with tempfile.TemporaryDirectory() as root:
    record = Path(root, "cache", "inputs.json")
    source = Path(root, "source")
    source.write_bytes(b"one")
    rules = Path(root, "rules")
    rules.mkdir()

    def checkout(stamp, expected):
        paths = [source, rules, *rules.iterdir()]
        for path in paths:
            os.utime(path, (stamp, stamp))
        match_inputs(paths, record)
        for path in paths:
            if path.stat().st_mtime != expected:
                raise AssertionError(f"{path} should have time {expected} after checkout {stamp}")

    checkout(100, 100)
    checkout(200, 100)
    source.write_bytes(b"two")
    checkout(300, 300)
    (rules / "first.tsv").write_bytes(b"row")
    checkout(400, 400)
    (rules / "first.tsv").rename(rules / "second.tsv")
    checkout(500, 500)
    (rules / "second.tsv").unlink()
    checkout(600, 600)
    checkout(700, 600)
