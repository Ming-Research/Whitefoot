"""Trial of #1775, removed before the merge: programs of growing size."""
import glob, os, pathlib, re, subprocess, sys, time

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = pathlib.Path(os.environ.get("RUNNER_TEMP", "/tmp")) / "growth"
MAIN = "\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n"
LIMIT = 20


def types(levels, leaf="u64"):
    text, below = "", leaf
    for level in range(1, levels + 1):
        text += f"struct T{level} {{\n  a: {below};\n  b: {below};\n}}\n\n"
        below = f"T{level}"
    return text


def descent(levels, arm=""):
    text = ""
    for below in reversed(range(levels)):
        text += f"  let q{below} = &q{below+1}^.a;\n  if n > {below}_u64 {{\n    set q{below} = &q{below+1}^.b;\n{arm}  }}\n"
    return text


def padded(levels, arm="    set root^.pad = 1_u64;\n", after="", write="", row="writes(root)"):
    return (types(levels) + f"struct Root {{\n  x: T{levels};\n  pad: u64;\n}}\n\nfn probe(root: &Root, n: u64) -> result: unit {row} {{\n  let q{levels} = &root^.x;\n"
            + descent(levels, arm) + after + write + "  return unit;\n}\n" + MAIN)


SHAPES = {
    "arm-pad-read": lambda n: padded(n, write="  let x = q0^;\n"),
    "arm-pad-only": lambda n: padded(n),
    "after-pad": lambda n: padded(n, arm="", after="  set root^.pad = 1_u64;\n", write="  let x = q0^;\n"),
    "write-below": lambda n: padded(n, arm="", write="  set q0^ = 1_u64;\n", row="writes(root.x)"),
    "row": lambda n: padded(n, arm="", write="  set q0^ = 1_u64;\n", row="pure"),
    "row-partial": lambda n: padded(n, arm="", write="  set q0^ = 1_u64;\n", row="writes(root.x" + ".a" * n + ")"),
    "copies": lambda n: types(n) + f"fn probe(s: T{n}, n: u64) -> result: unit pure {{\n  let v{n} = s;\n"
        + "".join(f"  let v{b} = v{b+1}.a;\n  if n > {b}_u64 {{\n    set v{b} = v{b+1}.b;\n  }}\n" for b in reversed(range(n)))
        + "  let x = v0;\n  return unit;\n}\n" + MAIN,
}


def chunk(n):
    arrays = types(n, "Array<u64, 4096>")
    return (arrays + "fn put(cell: &u64, value: u64) -> result: unit writes(cell) {\n  set cell^ = value;\n  return unit;\n}\n\n"
            + f"fn probe(root: &T{n}, n: u64) -> result: unit writes(root) {{\n  let q{n} = root;\n" + descent(n)
            + "  for (i in 0_u64..4096_u64) {\n    put(cell: &q0^[i], value: i);\n  }\n  return unit;\n}\n" + MAIN)


def chunk_set(n):
    return chunk(n).replace("put(cell: &q0^[i], value: i);", "set q0^[i] = i;")


def chunk_read(n):
    return (chunk(n).replace("fn put(", "fn get(cell: &u64) -> result: u64 reads(cell) {\n  return cell^;\n}\n\nfn put(")
            .replace("n: u64) -> result: unit writes(root)", "out: &Array<u64, 4096>, n: u64) -> result: unit reads(root), writes(out)")
            .replace("put(cell: &q0^[i], value: i);", "let seen = get(cell: &q0^[i]);\n    set out^[i] = seen;"))


def modules(n):
    where = OUT / f"modules{n}"
    (where / "data").mkdir(parents=True, exist_ok=True)
    names = [f"d{k}" for k in range(n)]
    lines, last = "", "i"
    for name in names:
        lines += f"  define {name} = m^[{last}][{last}];\n"
        last = name
    head = f"fn at(m: &Array<Array<u64, 4>, 4>, i: u64) -> result: u64 pure contract {{\n{lines}  requires i < 4_u64;\n  requires {last} < 4_u64;\n}}"
    (where / "modules.wfg").write_text("pkg::data: [];\npkg: [pkg::data, std::process];\n\nentry main = pkg::main;\n")
    (where / "module.wfm").write_text('alias ExitStatus = std::process::ExitStatus;\n\npublic fn main() -> status: ExitStatus pure doc "Runs the program.";\n')
    (where / "main.wf").write_text("alias ExitStatus = std::process::ExitStatus;\nalias exit_status = std::process::exit_status;\n\nfn main() -> status: ExitStatus pure {\n  return exit_status(code: 0_u8);\n}\n")
    (where / "data" / "module.wfm").write_text("public " + head + ' doc "Reads.";\n')
    (where / "data" / "at.wf").write_text(head + " {\n  doc \"Reads.\";\n  return i;\n}\n")
    return where / "modules.wfg"


def perf():
    found = glob.glob("/usr/lib/linux-tools/*/perf") + glob.glob("/usr/lib/linux-tools-*/perf")
    return found[0] if found else None


def run(command, label):
    start = time.monotonic()
    try:
        done = subprocess.run(["timeout", "-k", "1", str(LIMIT), "/usr/bin/time", "-f", "maxrss_kb=%M", *map(str, command)], capture_output=True, text=True, timeout=LIMIT + 10)
    except subprocess.TimeoutExpired:
        done = None
    if done is None or done.returncode in (124, 137):
        print(f"{label}: over {LIMIT} s", flush=True)
        return None, float("inf")
    took = time.monotonic() - start
    text = done.stdout + done.stderr
    rss = re.findall(r"maxrss_kb=\d+", text)
    first = " | ".join(line for line in text.splitlines() if "maxrss" not in line)[:260]
    listed = sum(int(x) for x in re.findall(r"NARROW (\d+)", text))
    print(f"{label}: {took:.3f} s exit {done.returncode} bytes {len(text)} {rss[-1:]} narrow {listed} :: {first}", flush=True)
    return text, took


def profile(command, label):
    tool = perf()
    if not tool:
        print("no perf")
        return
    data = OUT / "perf.data"
    subprocess.run(["timeout", "-k", "1", "60", tool, "record", "-q", "-F", "499", "-g", "-o", data, *map(str, command)], capture_output=True, timeout=300)
    report = subprocess.run([tool, "report", "-i", data, "--children", "--demangle", "-g", "none", "--percent-limit", "3", "--stdio"], capture_output=True, text=True, timeout=300).stdout
    lines = [line[:210] for line in report.splitlines() if line.strip() and not line.startswith("#") and "whitefoot" in line[60:]]
    print(f"== profile {label}\n" + "\n".join(lines[:70]), flush=True)


def original(levels):
    text = "struct T1 {\n  a: u64;\n  b: u64;\n}\n\n"
    body = "  let v1 = T1(a: 1_u64, b: 2_u64);\n"
    for level in range(2, levels + 1):
        text += f"struct T{level} {{\n  a: T{level-1};\n  b: T{level-1};\n}}\n\n"
        body += f"  let v{level} = T{level}(a: v{level-1}, b: v{level-1});\n"
    text += f"struct Root {{\n  x: T{levels};\n  y: T{levels};\n  pad: u64;\n}}\n\n"
    body += f"  let q{levels} = &root^.x;\n  if n > {levels}_u64 {{\n    set q{levels} = &root^.y;\n  }}\n  set q{levels}^ = v{levels};\n"
    body += descent(levels, "    set root^.pad = 1_u64;\n")
    return text + f"fn probe(root: &Root, n: u64) -> result: unit writes(root) {{\n{body}  let x = q0^;\n  invariant same: x <= 2_u64;\n  return unit;\n}}\n" + MAIN


READS = lambda row: (lambda n: padded(n, arm="", write="  let x = q0^;\n", row=row))


def cli():
    tool = ROOT / "compiler/target/gate/whitefootc"
    for name, shape in (("original", original), ("original-no-goal", lambda n: original(n).replace("  invariant same: x <= 2_u64;\n", "")),
                        ("row-reads", READS("pure")), ("row-reads-extra", READS("reads(root), writes(root.pad)"))):
        for n in (4, 5, 6, 7, 8, 9, 10, 11):
            path = OUT / f"{name}{n}.wf"
            path.write_text(shape(n))
            if run([tool, "--check", path], f"{name} n={n}")[1] > 6:
                break
    for n in (4, 5, 6, 7):
        path = OUT / f"chunk{n}.wf"
        path.write_text(chunk(n))
        run([tool, "--check", path], f"chunk check n={n}")
        run([tool, "--emit-llvm", "-o", OUT / "o.ll", path], f"chunk emit n={n}")
        run([tool, "--emit-llvm", "--par", "-o", OUT / "o.ll", path], f"chunk emit par n={n}")
    profile([tool, "--emit-llvm", "--par", "-o", OUT / "o.ll", OUT / "chunk6.wf"], "chunk6 emit par")
    profile([tool, "--check", OUT / "original6.wf"], "original6")
    profile([tool, "--check", OUT / "row-reads10.wf"], "row-reads10")


PROBE = '''
#[test]
fn trial_value_copies() {
    let shape = |levels: usize| {
        let mut types = "struct T1 {\\n  a: u64;\\n  b: u64;\\n}\\n\\n".to_owned();
        for level in 2..=levels {
            let below = level - 1;
            let _ = write!(types, "struct T{level} {{\\n  a: T{below};\\n  b: T{below};\\n}}\\n\\n");
        }
        let mut body = format!("  let v{levels} = s;\\n");
        for below in (0..levels).rev() {
            let level = below + 1;
            let _ = write!(body, "  let v{below} = v{level}.a;\\n  if n > {below}_u64 {{\\n    set v{below} = v{level}.b;\\n  }}\\n");
        }
        format!("{types}fn probe(s: T{levels}, n: u64) -> result: unit pure {{\\n{body}  let x = v0;\\n  invariant same: x <= 2_u64;\\n  return unit;\\n}}\\n")
    };
    for levels in [4, 6, 8, 10, 12] {
        let start = std::time::Instant::now();
        let posed = Posed::of(&shape(levels), "probe");
        let formed = start.elapsed();
        let mut state = posed.kept.state().expect("the state forms");
        let (work, point, goal) = formed_with_work(&posed, &mut state, "same");
        let read = start.elapsed();
        let outcome = if levels < 7 { format!("{:?}", judge(&mut state, point, &goal).map(|j| j.outcome).ok()) } else { String::new() };
        eprintln!("TRIAL copies {levels}: work {work} compile {formed:?} read {:?} judged {:?} {}", read - formed, start.elapsed() - read, &outcome[..outcome.len().min(80)]);
    }
}

#[test]
fn trial_padded_time() {
    for levels in [3, 4, 5, 6, 7] {
        let start = std::time::Instant::now();
        let _ = Posed::of(&padded(levels), "probe");
        eprintln!("TRIAL padded {levels}: {:?}", start.elapsed());
    }
}
'''


def instrument():
    path = ROOT / "compiler/src/semantic/tests/kernel_derive/read_values.rs"
    path.write_text(path.read_text() + PROBE)
    path = ROOT / "compiler/src/lowering/rewrite/expand/chunks.rs"
    text = path.read_text()
    old = "            && write_places.roots().iter().any(|root| in_scope(*root))\n"
    assert text.count(old) == 1
    path.write_text(text.replace(old, old + "            && { eprintln!(\"NARROW {}\", write_places.list(CheckedPlaceListing::HandOver).len()); true }\n"))


def tests():
    found = subprocess.run(["find", ROOT / "compiler/target/gate", "-type", "f", "-name", "whitefoot-*", "-perm", "-u+x", "!", "-name", "*.so"], capture_output=True, text=True).stdout.split()
    binary = max(found, key=os.path.getmtime)
    for name in ("trial_value_copies", "trial_padded_time"):
        full = f"semantic::tests::kernel_derive::read_values::{name}"
        try:
            done = subprocess.run(["timeout", "-k", "1", "150", binary, "--exact", full, "--nocapture"], capture_output=True, text=True, timeout=200, cwd=ROOT / "compiler")
            text = done.stdout + done.stderr
        except subprocess.TimeoutExpired as late:
            text = f"over 400 s\n{late.stderr}"
        print("\n".join(line[:400] for line in text.splitlines() if "TRIAL" in line or "panicked" in line or "over" in line or "test result" in line), flush=True)
    profile([binary, "--exact", "semantic::tests::kernel_derive::read_values::trial_padded_time"], "padded in the test")


if __name__ == "__main__":
    OUT.mkdir(parents=True, exist_ok=True)
    globals()[sys.argv[1]]()
