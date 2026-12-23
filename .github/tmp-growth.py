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


def clause(n, form):
    lines, last = "", "i"
    for k in range(n):
        lines += "  define d%d = %s;\n" % (k, form.format(last))
        last = f"d{k}"
    return f"fn at(m: &Array<Array<u64, 4>, 4>, i: u64) -> result: u64 pure contract {{\n{lines}  requires {last} < 4_u64;\n}} {{\n  return i;\n}}\n" + MAIN


def cli():
    tool = ROOT / "compiler/target/gate/whitefootc"
    for name, form in (("wrap", "{0} +wrap {0}"), ("or", "{0} | {0}"), ("place", "m^[{0}][{0}]")):
        for n in (4, 8, 12, 16, 18, 20, 22):
            path = OUT / f"{name}{n}.wf"
            path.write_text(clause(n, form))
            if run([tool, "--check", path], f"clause {name} n={n}")[1] > 6:
                break


PROBE = '''
#[test]
fn trial_value_copies() {
    let shape = |levels: usize, merged: bool| {
        let mut types = "struct T1 {\\n  a: u64;\\n  b: u64;\\n}\\n\\n".to_owned();
        let mut built = "  let s1 = T1(a: 1_u64, b: 1_u64);\\n".to_owned();
        for level in 2..=levels {
            let below = level - 1;
            let _ = write!(types, "struct T{level} {{\\n  a: T{below};\\n  b: T{below};\\n}}\\n\\n");
            let _ = write!(built, "  let s{level} = T{level}(a: s{below}, b: s{below});\\n");
        }
        let mut body = if merged { format!("{built}  let v{levels} = s{levels};\\n") } else { format!("  let v{levels} = s;\\n") };
        for below in (0..levels).rev() {
            let level = below + 1;
            let _ = write!(body, "  let v{below} = v{level}.a;\\n  if n > {below}_u64 {{\\n    set v{below} = v{level}.b;\\n  }}\\n");
        }
        format!("{types}fn probe(s: T{levels}, n: u64) -> result: unit pure {{\\n{body}  let x = v0;\\n  invariant same: x <= 2_u64;\\n  return unit;\\n}}\\n")
    };
    for merged in [false, true] {
        for levels in [4, 6, 8, 10, 12, 14, 16, 20] {
            let start = std::time::Instant::now();
            let posed = Posed::of(&shape(levels, merged), "probe");
            let compiled = start.elapsed();
            let mut state = posed.kept.state().expect("the state forms");
            let (work, point, goal) = formed_with_work(&posed, &mut state, "same");
            let read = start.elapsed() - compiled;
            let outcome = if merged || levels < 6 || levels > 12 && is_over(&state, only_value(&goal)) { format!("{:?}", judge(&mut state, point, &goal).map(|j| j.outcome).ok()) } else { String::new() };
            eprintln!("TRIAL copies merged {merged} {levels}: work {work} compile {compiled:?} read {read:?} valid {:?} {}", state.validate().is_ok(), &outcome[..outcome.len().min(80)]);
            if work > 200_000 { break; }
        }
    }
}
'''


PATCH = [
 ("compiler/src/semantic/kernel/state.rs", "    looking: HashSet<", "    pub(super) named_by: HashMap<ValueId, Option<Rc<HashSet<ValueId>>>>,\n    looking: HashSet<"),
 ("compiler/src/semantic/kernel/state.rs", "            looking: HashSet::new(),\n", "            named_by: HashMap::new(),\n            looking: HashSet::new(),\n"),
 ("compiler/src/semantic/kernel/state/table.rs", "                    let mut arms = Vec::new();\n                    for edge in self.graph.arms(block) {\n", """                    if !path.is_empty() && !self.lists() && matches!(self.root_named(root)?, Some(Named::Value(_))) {
                        let whole = self.leaf(content, Vec::new())?;
                        if matches!(self.node(whole), Node::Select { .. } | Node::Cond { .. }) {
                            let mut below = whole;
                            for step in path {
                                below = self.sub(below, vec![*step])?;
                            }
                            return Ok(if self.names(below).is_none() { Looked::Over } else { Looked::Value(below) });
                        }
                    }
                    let mut arms = Vec::new();
                    for edge in self.graph.arms(block) {
                        if self.over() {
                            return Ok(Looked::Over);
                        }
"""),
 ("compiler/src/semantic/kernel/state/table.rs", "                    Ok(Looked::Value(self.select(block, arms)?))\n", """                    let value = self.select(block, arms)?;
                    if !self.lists() && self.names(value).is_none() {
                        return Ok(Looked::Over);
                    }
                    Ok(Looked::Value(value))
"""),
 ("compiler/src/semantic/kernel/state/table.rs", "        // Joins share their inputs, so the paths", """        if path.len() > 1 && !self.lists() && matches!(self.values.node(value), Node::Select { .. } | Node::Cond { .. }) {
            let mut below = value;
            for step in path {
                below = self.sub(below, vec![step])?;
            }
            return Ok(below);
        }
        // Joins share their inputs, so the paths"""),
 ("compiler/src/semantic/kernel/state/table.rs", "    fn sub_of(&mut self,", """    fn names(&mut self, value: ValueId) -> Option<std::rc::Rc<std::collections::HashSet<ValueId>>> {
        if let Some(known) = self.named_by.get(&value) {
            return known.clone();
        }
        let below = match self.values.node(value).clone() {
            Node::Select { arms, .. } => arms,
            Node::Cond { then, otherwise, .. } => vec![then, otherwise],
            Node::OverCeiling(_) => return None,
            Node::Constant(_) => return Some(std::rc::Rc::default()),
            Node::Operation { operands, .. } if operands.is_empty() => return Some(std::rc::Rc::default()),
            _ => return Some(std::rc::Rc::new(std::collections::HashSet::from([value]))),
        };
        let mut all = Some(std::collections::HashSet::from([value]));
        for arm in below {
            let more = self.names(arm);
            all = match (all, more) {
                (Some(mut all), Some(more)) => {
                    all.extend(more.iter().copied());
                    (all.len() <= self.ceiling).then_some(all)
                }
                _ => None,
            };
        }
        let all = all.map(std::rc::Rc::new);
        self.named_by.insert(value, all.clone());
        all
    }

    fn sub_of(&mut self,"""),
]


def patch():
    for name, old, new in PATCH:
        path = ROOT / name
        text = path.read_text()
        assert text.count(old) == 1, (name, old, text.count(old))
        path.write_text(text.replace(old, new))


def instrument():
    path = ROOT / "compiler/src/semantic/tests/kernel_derive/read_values.rs"
    path.write_text(path.read_text() + PROBE)


def tests():
    found = subprocess.run(["find", ROOT / "compiler/target/gate", "-type", "f", "-name", "whitefoot-*", "-perm", "-u+x", "!", "-name", "*.so"], capture_output=True, text=True).stdout.split()
    binary = max(found, key=os.path.getmtime)
    for words in (["--exact", "semantic::tests::kernel_derive::read_values::trial_value_copies", "--nocapture"], ["semantic::tests::kernel_derive"], ["semantic::kernel::"]):
        done = subprocess.run(["timeout", "-k", "1", "240", binary, *words], capture_output=True, text=True, cwd=ROOT / "compiler")
        text = done.stdout + done.stderr
        print("\n".join(line[:600] for line in text.splitlines() if "TRIAL" in line or "panicked" in line or "FAILED" in line or "test result" in line or "over 60" in line), "exit", done.returncode, flush=True)


proto = tests

if __name__ == "__main__":
    OUT.mkdir(parents=True, exist_ok=True)
    globals()[sys.argv[1]]()
