"""Ask a built whitefootc which effect paths below a window part it accepts.

Usage: probe.py WHITEFOOTC SCRATCH_DIR
"""
import pathlib
import subprocess
import sys

DECLS = """struct P {
  x: u64;
  y: u64;
}

enum E {
  A(h: u64);
  B();
}

"""
MAIN = """
fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"""


def declared(element, path):
    """A row naming `path`, exhibited only by the function's call to itself."""
    entries = sorted([path, "s.len"])
    row = ", ".join(f"reads({e})" for e in entries)
    return (
        f"fn probe(s: &Slots<{element}, 4>, at: u64, to: u64) -> result: unit {row} {{\n"
        "  probe(s: s, at: at, to: to);\n"
        "  return unit;\n"
        "}\n"
    )


def run(compiler, scratch, name, body, *flags):
    file = scratch / f"{name}.wf"
    file.write_text(DECLS + body + MAIN)
    done = subprocess.run(
        [compiler, *flags, str(file)], capture_output=True, text=True, timeout=120
    )
    return done.returncode, (done.stdout + done.stderr).strip()


def main():
    compiler, scratch = sys.argv[1], pathlib.Path(sys.argv[2])
    scratch.mkdir(parents=True, exist_ok=True)
    cases = [
        ("", "u64"), (".x", "P"), (".A.h", "E"), ("[at]", "u64"),
        ("[at]", "Slots<u64, 2>"), ("[at..to]", "u64"), (".len", "u64"),
        (".len", "Slots<u64, 2>"),
    ]
    print("== declarations")
    for part in ("filled", "free", "last", "next"):
        for number, (suffix, element) in enumerate(cases):
            path = f"s.{part}{suffix}"
            code, text = run(
                compiler, scratch, f"{part}{number}", declared(element, path), "--check"
            )
            verdict = "accept" if code == 0 else "reject"
            lines = [l for l in text.splitlines() if l.strip()]
            print(f"{path:18} {element:14} {verdict}  {'' if code == 0 else ' | '.join(lines[:4])}")

    print("== a body's own access, row naming a path below filled")
    for name, index in (("literal", "0_u64"), ("parameter", "at")):
        body = (
            "fn probe(s: &Slots<P, 4>, at: u64) -> result: u64 reads(s.filled.x), reads(s.len) {\n"
            "  let n = s^.len;\n"
            f"  if {index} < n {{\n"
            f"    let v = s^[{index}].x;\n"
            "    return v;\n"
            "  }\n"
            "  return 0_u64;\n"
            "}\n"
        )
        code, text = run(compiler, scratch, f"body-{name}", body, "--check")
        print(name, code)
        print(text)

    print("== overlap of two callees that name different fields below filled")
    body = (
        "fn wx(s: &Slots<P, 4>) -> result: unit writes(s.filled.x), reads(s.len) {\n"
        "  wx(s: s);\n  return unit;\n}\n\n"
        "fn ry(s: &Slots<P, 4>) -> result: unit reads(s.filled.y), reads(s.len) {\n"
        "  ry(s: s);\n  return unit;\n}\n\n"
        "fn both(s: &Slots<P, 4>) -> result: unit reads(s.filled.y), reads(s.len), writes(s.filled.x) {\n"
        "  wx(s: s);\n  ry(s: s);\n  return unit;\n}\n"
    ).replace("writes(s.filled.x), reads(s.len)", "reads(s.len), writes(s.filled.x)")
    code, text = run(compiler, scratch, "overlap", body, "--check", "--par", "--par-ledger")
    print(code)
    print(text)

    callers(compiler, scratch)


def recursive(name, element, mode, path):
    entries = ["reads(s.len)", f"{mode}({path})"]
    if mode == "reads":
        entries = [f"reads({e})" for e in sorted([path, "s.len"])]
    return (
        f"fn {name}(s: &Slots<{element}, 4>, at: u64) -> result: unit {', '.join(entries)} {{\n"
        f"  {name}(s: s, at: at);\n"
        "  return unit;\n"
        "}\n\n"
    )


def callers(compiler, scratch):
    print("== one caller of one callee")
    window = "Slots<u64, 2>"
    for number, (path, element) in enumerate(
        [
            ("s.filled", "P"), ("s.filled.x", "P"), ("s.free.x", "P"),
            ("s.filled[at]", window), ("s.filled.len", window), ("s.filled[at]", "u64"),
            ("s.last.x", "P"), ("s.next.x", "P"),
        ]
    ):
        for mode in ("reads", "writes"):
            if path == "s.filled.len" and mode == "writes":
                continue
            row = ["reads(s.len)", f"{mode}({path})"]
            if mode == "reads":
                row = [f"reads({e})" for e in sorted([path, "s.len"])]
            body = recursive("callee", element, mode, path) + (
                f"fn caller(s: &Slots<{element}, 4>, at: u64) -> result: unit {', '.join(row)} {{\n"
                "  callee(s: s, at: at);\n"
                "  return unit;\n"
                "}\n"
            )
            code, text = run(compiler, scratch, f"call{number}{mode}", body, "--check")
            lines = [l for l in text.splitlines() if l.strip()]
            print(f"{mode}({path}) {element}: {code} {' | '.join(lines[:7])}")

    print("== two callees in turn, no --par")
    for label, left, right in (("fields", "s.filled.x", "s.filled.y"), ("whole", "s.filled", "s.filled")):
        body = (
            recursive("wx", "P", "writes", left)
            + recursive("ry", "P", "reads", right)
            + f"fn both(s: &Slots<P, 4>, at: u64) -> result: unit reads(s.len), writes({left}) {{\n"
            "  wx(s: s, at: at);\n"
            "  ry(s: s, at: at);\n"
            "  return unit;\n"
            "}\n"
        )
        code, text = run(compiler, scratch, f"both-{label}", body, "--check")
        print(label, code, text)

    print("== an index on a scalar referent")
    body = (
        "fn scalar(v: &u64, at: u64) -> result: unit reads(v[at]) {\n"
        "  scalar(v: v, at: at);\n"
        "  return unit;\n"
        "}\n"
    )
    code, text = run(compiler, scratch, "scalar", body, "--check")
    print(code, text)


main()
