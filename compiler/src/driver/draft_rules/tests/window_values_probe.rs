//! Temporary probe of #1886: which checker decides each window case.
use super::judge;
use crate::RuleSet;
use crate::draft_decisions::decisions;

const MAIN: &str = "\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";

#[test]
fn window_values_probe() {
    let mut said = String::new();
    let append = |after: &str| format!("fn join(destination: &Slots<Slots<u64, 4>, 8>, source: &Slots<Slots<u64, 4>, 8>) -> result: unit writes(destination.free), writes(destination.len), writes(source.filled), writes(source.len) contract {{\n  requires destination^.len == 3_u64;\n  requires source^.len == 2_u64;\n  requires destination^[1_u64].len == 2_u64;\n  requires source^[1_u64].len == 1_u64;\n}} {{\n  append(destination: destination, source: source);\n  {after}\n  return unit;\n}}\n{MAIN}");
    let clear = |after: &str| format!("fn refill(window: &Slots<Slots<u64, 4>, 8>, row: Slots<u64, 4>) -> result: unit writes(window.filled), writes(window.next), writes(window.len) contract {{\n  requires window^.len == 2_u64;\n  requires row.len == 1_u64;\n}} {{\n  clear(window: window);\n  place_back(window: window, value: move row);\n  {after}\n  return unit;\n}}\n{MAIN}");
    let place = |after: &str| format!("fn refill(window: &Slots<Slots<u64, 4>, 8>, row: Slots<u64, 4>) -> result: unit writes(window.next), writes(window.len) contract {{\n  requires window^.len == 0_u64;\n  requires row.len == 1_u64;\n}} {{\n  place_back(window: window, value: move row);\n  {after}\n  return unit;\n}}\n{MAIN}");
    let front = |after: &str| format!("fn turn(ring: &Ring<u64, 4>) -> result: unit writes(ring) contract {{\n  requires ring^.len == 1_u64;\n  requires ring^.head == 2_u64;\n}} {{\n  place_front(window: ring, value: 7_u64);\n  {after}\n  return unit;\n}}\n{MAIN}");
    let cases = [
        ("append row 4", append("invariant moved: destination^[4_u64].len == 1_u64;")),
        ("append row 3", append("invariant moved: destination^[3_u64].len == 1_u64;")),
        ("append old row 1", append("invariant kept: destination^[1_u64].len == 2_u64;")),
        ("append source empty", append("invariant none: source^.len == 0_u64;")),
        ("append total", append("invariant total: destination^.len == 5_u64;")),
        ("clear placed", clear("invariant placed: window^[0_u64].len == 1_u64;")),
        ("clear length", clear("invariant one: window^.len == 1_u64;")),
        ("place placed", place("invariant placed: window^[0_u64].len == 1_u64;")),
        ("front head", front("invariant turned: ring^.head == 1_u64;")),
        ("front head bound", front("invariant bound: ring^.head <= 4_u64;")),
    ];
    for (name, source) in &cases {
        eprintln!("## {name}");
        let (verdict, mut made) = decisions(|| judge(source, RuleSet::Draft));
        made.retain(|(_, decision)| !format!("{decision:?}").contains("NoRun"));
        said.push_str(&format!("== {name}: {}\n   {made:?}\n", verdict.map_or_else(|failure| failure.to_string(), |()| "accepted".to_owned())));
    }
    panic!("{said}");
}
