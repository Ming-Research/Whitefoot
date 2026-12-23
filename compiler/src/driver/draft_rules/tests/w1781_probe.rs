//! Temporary probe of item #1781; removed before hand-in.
use super::judge;
use crate::{CompilerLimits, RuleSet, SourceInput};

const TAIL: &str = "  return std::process::exit_status(code: 0_u8);\n}\n";

#[test]
fn w1781_probe() {
    let main = |items: &str, body: &str| {
        let gap = if items.is_empty() { "" } else { "\n" };
        format!("{items}{gap}fn main() -> status: std::process::ExitStatus pure {{\n{body}{TAIL}")
    };
    let make = |name: &str, count: u32| {
        format!("  let {name} = box_array_filled::<u8>(count: {count}_u64, value: {count}_u8);\n")
    };
    let cases = [
        ("1 direct", main("struct Node {\n  next: Node;\n}\n", "")),
        ("1 mutual", main("struct A {\n  b: B;\n}\n\nstruct B {\n  a: A;\n}\n", "")),
        ("1 generic", main("struct P<T> {\n  x: T;\n}\n\nstruct S {\n  p: P<S>;\n}\n", "")),
        ("1 enum", main("enum E {\n  Stop();\n  More(next: E);\n}\n", "")),
        ("1 boxed", main("enum E {\n  Stop();\n  More(next: Box<E>);\n}\n", "")),
        ("5 let copy inner", main("", &format!("{}  let copied = b.inner;\n", make("b", 4)))),
        ("5 let move inner", main("", &format!("{}  let moved = move b.inner;\n", make("b", 4)))),
        ("5 let copy deref", main("fn f(cell: &Array<u8>) -> result: u8 reads(cell) {\n  let copied = cell^;\n  return 0_u8;\n}\n", "")),
        ("5 set equal len", main("", &format!("{}{}  set b.inner = c.inner;\n", make("b", 4), make("c", 4)))),
        ("5 set other len", main("", &format!("{}{}  set b.inner = c.inner;\n", make("b", 4), make("c", 9)))),
        ("5 set deref", main("fn f(b: &Array<u8>, c: &Array<u8>) -> result: u8 writes(b), reads(c) {\n  set b^ = c^;\n  return 0_u8;\n}\n", "")),
        ("5 generic copies", main("fn witness<T: copy>(cell: &T) -> result: u8 reads(cell) {\n  let copied = cell^;\n  return 0_u8;\n}\n", &format!("{}  let r = witness::<Array<u8>>(cell: &b.inner);\n", make("b", 4)))),
        ("5 generic no copy", main("fn witness<T>(cell: &T) -> result: u8 pure {\n  return 0_u8;\n}\n", &format!("{}  let r = witness::<Array<u8>>(cell: &b.inner);\n", make("b", 4)))),
        ("5 set scalar cell", main("", "  let b = box_new::<u8>(value: 1_u8);\n  let c = box_new::<u8>(value: 2_u8);\n  set b.inner = c.inner;\n")),
    ];
    let mut out = String::new();
    for (name, source) in cases.iter().filter(|(name, _)| name.starts_with('5')) {
        for rules in [RuleSet::Active, RuleSet::Draft] {
            let line = match judge(source, rules) {
                Ok(()) => "ACCEPT".to_owned(),
                Err(f) => {
                    let at = f.source_coordinate().and_then(|c| {
                        let s = usize::try_from(c.start().value()).ok()?;
                        let e = usize::try_from(c.end().value()).ok()?;
                        source.get(s..e).map(str::to_owned)
                    });
                    format!("{:?} {:?} at {at:?}: {f}", f.rule_id(), f.kind_name())
                }
            };
            out.push_str(&format!("{name} | {rules:?} | {}\n", line.replace('\n', " / ").chars().take(420).collect::<String>()));
        }
    }
    for marker in ["", "nocopy "] {
        let root = std::env::temp_dir().join(format!("w1781-{}-{}", std::process::id(), marker.len()));
        let interface = format!("public {marker}struct Point {{\n  public x: u8;\n}}\n\npublic fn origin() -> point: Point pure doc \"o\";\n");
        let files: [(&str, &str); 7] = [
            ("modules.wfg", "pkg::a: [];\npkg::b: [pkg::a];\npkg: [pkg::b, std::process];\n\nentry main = pkg::main;\n"),
            ("a/module.wfm", &interface),
            ("a/point.wf", "fn origin() -> point: Point pure {\n  return Point(x: 0_u8);\n}\n"),
            ("b/module.wfm", "public fn corner() -> point: pkg::a::Point pure doc \"c\";\n"),
            ("b/corner.wf", "fn corner() -> point: pkg::a::Point pure {\n  return pkg::a::origin();\n}\n"),
            ("module.wfm", "public fn main() -> status: std::process::ExitStatus pure doc \"m\";\n"),
            ("main.wf", "fn main() -> status: std::process::ExitStatus pure {\n  let point = pkg::b::corner();\n  let one = point;\n  let two = point;\n  return std::process::exit_status(code: 0_u8);\n}\n"),
        ];
        for (name, text) in &files {
            let path = root.join(name);
            std::fs::create_dir_all(path.parent().expect("parent")).expect("directory");
            std::fs::write(path, text).expect("file");
        }
        let limits = CompilerLimits::default();
        let graph = crate::form_module_program_graph(&root.join("modules.wfg"), limits).expect("graph");
        let sources = crate::discover_module_sources(&root, &graph).expect("sources");
        let inputs = sources
            .iter()
            .map(|s| SourceInput::new(&s.logical_path, &s.bytes).in_module(s.module, s.role))
            .collect::<Vec<_>>();
        for rules in [RuleSet::Active, RuleSet::Draft] {
            let verdict = crate::check_module_program_under(&graph, &inputs, limits, rules).map_err(|f| f.to_string());
            out.push_str(&format!("7 {marker:?} | {rules:?} | {verdict:?}\n"));
        }
        std::fs::remove_dir_all(&root).expect("removed");
    }
    panic!("PROBE\n{out}");
}
