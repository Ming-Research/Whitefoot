"""Rewrite `shared_map_new` for the redesigned rules (#480).

Reads every .wf file of tests/programs and the Whitefoot text inside the Rust
files of compiler/src and compiler/tests, and writes each statement that makes
a shared map as the two that make a map and share it. A file without such a
statement is left alone, so it can run again after main is merged. The
conformance cases are not touched: the ledger's overlay replaces them.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
# Texts whose subject is the retired function; they are edited by hand.
BY_HAND = {"compiler/src/prelude.rs", "compiler/src/driver/draft_rules/tests.rs"}
MADE = re.compile(r"(?P<open>[\"]?)(?P<indent> *)let (?P<name>\w+) = shared_map_new::<(?P<type>.+?)>\((?P<size>capacity: [^)]*)\);")


def rewrite(text):
    def two(match):
        name, value = match["name"], match["type"]
        made = f"{name}_map"
        while re.search(rf"\b{made}\b", text):
            made += "_value"
        line = "\\n" if text.startswith("\\n", match.end()) else "\n"
        return (
            f"{match['open']}{match['indent']}let {made} = map_new::<{value}>({match['size']});{line}"
            f"{match['indent']}let {name} = shared_new::<ConcurrentHashMap<{value}>>(value: move {made});"
        )

    return MADE.sub(two, text)


for base in ("tests/programs", "compiler/src", "compiler/tests"):
    for path in sorted((ROOT / base).rglob("*")):
        if path.suffix not in (".wf", ".rs") or str(path.relative_to(ROOT)) in BY_HAND:
            continue
        old = path.read_text()
        new = rewrite(old)
        if new != old:
            path.write_text(new)
            print(path.relative_to(ROOT), file=sys.stderr)
