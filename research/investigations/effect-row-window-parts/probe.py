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


main()
