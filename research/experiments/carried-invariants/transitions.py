"""Generate boundary witnesses and compare their independently extracted rows.

Each digit names the invariant-bearing type of one field. Splitting a root
keeps the fields in order. Use K=1 for the two-field cases and K=2 for
larger ones. Singleton wrappers keep every path nonempty.
"""

import collections
import hashlib
import json
from pathlib import Path
import sys


CASES = ("0", "00", "01", "012", "000", "000-extra", "0001", "0100", "0011", "00001")


def split_width(fields):
    return 1 if len(fields) == 2 else 2


def source(spec, split, minimal):
    fields = spec.split("-")[0]
    declarations = set(fields)
    if spec.endswith("-extra"):
        declarations.add("1")
    parts = []
    for name in sorted(declarations, reverse=spec == "0100"):
        parts.append(f"struct Leaf{name} {{\n  v: u64;\n  invariant small{name}(leaf): leaf.v <= 9_u64;\n}}")
    size = split_width(fields) if split else len(fields)
    roots = []
    for start in range(0, len(fields), size):
        group = len(roots)
        roots.append(f"x{group}")
        body = "\n".join(f"  f{i}: Leaf{fields[i]};" for i in range(start, min(start + size, len(fields))))
        parts.append(f"struct Group{group} {{\n{body}\n}}")
    args = ", ".join(f"{x}: &Group{i}" for i, x in enumerate(roots))
    parts.append(f"fn need({args}) -> r: unit pure {{\n  return unit;\n}}")
    if not minimal:
        own = args.replace("&", "")
        call = ", ".join(f"{x}: &{x}" for x in roots)
        for function, write in [("good", ""), ("last_bad", f"  set {roots[-1]}.f{len(fields) - 1}.v = 31_u64;\n")]:
            parts.append(f"fn {function}({own}) -> r: unit pure {{\n{write}  need({call});\n  return unit;\n}}")
    parts.append("fn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}")
    return "\n\n".join(parts) + "\n"


def cases():
    for spec in CASES:
        for variant in ("minimal", "whole", "split"):
            if variant == "split" and len(spec.split("-")[0]) == 1:
                continue
            yield spec, variant, f"boundary-{spec}-{variant}"


def generate(directory):
    directory.mkdir(parents=True, exist_ok=True)
    for spec, variant, name in cases():
        path = directory / (name + ".wf")
        path.write_text(source(spec, variant == "split", variant == "minimal"))
        print(f"{name}\tfiles\t{path}")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def compare(directory):
    whole = {}
    for spec, variant, name in cases():
        path = directory / (name + ".jsonl")
        rows = [json.loads(line) for line in path.read_text().splitlines()]
        meta, = [r for r in rows if r["kind"] == "input"]
        require(meta["refusal"] is None and not meta["failures"], f"{name} refused {meta['refusal']}")
        data = Path(meta["paths"]).read_bytes()
        require(data == source(spec, variant == "split", variant == "minimal").encode(), f"{name} changed source")
        by_type = {r["id"]: r for r in rows if r["kind"] == "type"}
        forms = {r["function"]: r for r in rows if r["kind"] == "form"}
        fields = spec.split("-")[0]
        limit = split_width(fields)
        size = limit if variant == "split" else len(fields)
        groups = [fields[i:i + size] for i in range(0, len(fields), size)]
        thresholds = []
        for group in groups:
            counts = collections.Counter(group)
            thresholds.append((len(group), max(counts.values()), (len(group) + len(counts) - 1) // len(counts)))
        minimum = tuple(map(max, zip(*thresholds)))
        if variant == "split":
            require(max(minimum) <= limit, f"{name} split still exceeds K={limit}")
        print(f"{name} groups={groups} minK={minimum} bytes={len(data)} sha256={hashlib.sha256(data).hexdigest()}")
        for function in (["need"] if variant == "minimal" else ["need", "good", "last_bad"]):
            form = forms[function]
            calls = [r for r in rows if r["kind"] == "call" and r["form"] == form["form"]]
            # One set per parameter at entry, then again at the call.
            productive = [c for c in calls if c["items"]]
            repeated = 1 if function == "need" else 2
            require(len(productive) == repeated * len(groups), f"{name} {function} omitted roots")
            for place, call in enumerate(productive):
                i = place % len(groups)
                root = by_type[call["root"]]
                require(root["key"].split("#")[0] == f"Group{i}", f"{name} root {root}")
                trace = [(root["steps"][item["path"][0]]["label"], item["path"],
                          by_type[item["declaring"]]["key"].split("#")[0], item["rank"])
                         for item in call["items"]]
                expected = [(f"field f{i * size + j}", [j], f"Leaf{leaf}", 0) for j, leaf in enumerate(groups[i])]
                require(trace == expected, f"{name} {function} {trace} expected {expected}")
            answers = form["answers"]
            questions = [q for c in productive[len(groups):] for q in c["questions"]]
            require([(q["point"], q["goal"]) for q in questions if q["answered"]] ==
                    [(a["point"], a["claim"]) for a in answers], f"{name} {function} changed answered claim")
            mapped = [(q["sequence"], q["mapped"], q["answered"]) for q in questions]
            require(all(goal and answered for _, goal, answered in mapped), f"{name} unmapped or declined")
            if variant == "whole":
                whole[spec, function] = mapped
            if variant == "split":
                require(mapped == whole[spec, function], f"{name} {function} changed bound problems")
            outcomes = ["proved"] * (len(fields) if function != "need" else 0)
            if function == "last_bad":
                outcomes[-1] = "refuted"
            require([a["outcome"] for a in answers] == outcomes, f"{name} {function} wrong path answers {answers}")
            require([a["order"] for a in answers] == list(range(1, len(answers) + 1)), f"{name} changed order")
            if function == "last_bad":
                payload = answers[-1]["payload"]
                require("REL-6" in payload and "31_u64 <= 9_u64" in payload, f"{name} wrong failure {payload}")
            visits = sum(c["prefixes"] for c in calls)
            print(f"{name} {function} prefixes={visits} answers={outcomes} {form['work']}")


if __name__ == "__main__":
    {"generate": generate, "compare": compare}[sys.argv[1]](Path(sys.argv[2]))
