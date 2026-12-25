//! Temporary (#1853): the programs whose check was reported to grow too fast,
//! at the size the environment names, with the seconds and the counted work of
//! each checker on them.

use std::fmt::Write as _;
use std::path::Path;
use std::sync::atomic::Ordering;
use std::time::Instant;

use super::shortcut_study::check_program;
use crate::ir::IrFunction;
use crate::semantic::AnalysisInputs;
use crate::semantic::kernel::derive::{Shortcuts, phases, theory};
use crate::semantic::kernel::permission::alone::counted;
use crate::semantic::kernel::permission::recording::Recording as Permissions;
use crate::semantic::kernel::relation::recording::Recording as Relations;
use crate::semantic::kernel::sources::{self, Context, Names, Vacuity};
use crate::semantic::kernel::state::recording::Recording as States;
use crate::semantic::kernel::state::{State, Types};
use crate::semantic::model::CheckedFunction;
use crate::{CompilerLimits, RuleSet, SourceInput};

const MAIN: &str = "\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";

/// Place 1: `arms` arms, the k-th of which appends k elements.
fn window(arms: usize) -> String {
    let mut body = String::new();
    for more in 0..arms {
        let start = if more == 0 { "  " } else { " else " };
        let appends = "    place_back(window: v, value: k);\n".repeat(more);
        let _ = write!(body, "{start}if n == {more}_u64 {{\n{appends}  }}");
    }
    format!("fn probe(v: &Slots<u64, 16>, n: u64, k: u64) -> result: unit writes(v) contract {{\n  requires v^.len >= 1_u64;\n  requires v^.len <= 8_u64;\n}} {{\n  let before = v^.len;\n{body}\n  let x = take_back(window: v);\n  invariant same: x == k;\n  return unit;\n}}\n")
}

/// Place 2: `depth` nested structs of shared fields, joined with a parameter.
fn shared_fields(depth: usize) -> String {
    let letter = |level: usize| char::from(b'a' + u8::try_from(level).expect("a letter"));
    let mut items = "struct Levela {\n  left: u64;\n  right: u64;\n}\n\n".to_owned();
    for level in 1..depth {
        let (below, this) = (letter(level - 1), letter(level));
        let _ = write!(items, "struct Level{this} {{\n  left: Level{below};\n  right: Level{below};\n}}\n\n");
    }
    let top = depth - 1;
    let kind = letter(top);
    let _ = write!(items, "fn probe(flag: Bool, first: Level{kind}) -> r: Level{kind} pure {{\n  let s0 = Levela(left: 7_u64, right: 7_u64);\n");
    for level in 1..depth {
        let below = level - 1;
        let _ = write!(items, "  let s{level} = Level{}(left: s{below}, right: s{below});\n", letter(level));
    }
    let _ = write!(items, "  let kept = if flag {{\n    give s{top};\n  }} else {{\n    give first;\n  }}\n  return kept;\n}}\n");
    items
}

/// Place 2, the second program.
fn mixed_constants(depth: usize) -> String {
    use std::fmt::Write as _;
    let ty = |level: usize| format!("Level{}", char::from(b'a' + u8::try_from(level).expect("a letter")));
    let mut items = format!("struct {} {{\n  left: u64;\n  right: u64;\n}}\n\n", ty(0));
    for level in 1..depth {
        let below = ty(level - 1);
        let _ = write!(items, "struct {} {{\n  left: {below};\n  right: {below};\n}}\n\n", ty(level));
    }
    let top = depth - 1;
    let flags = (1..depth).map(|input| format!("flag{input}: Bool")).collect::<Vec<_>>().join(", ");
    let _ = write!(items, "fn probe({flags}) -> r: {} pure {{\n", ty(top));
    for (name, value) in [("one", 1), ("two", 2)] {
        let _ = write!(items, "  let {name}0 = {}(left: {value}_u64, right: {value}_u64);\n", ty(0));
        for level in 1..depth.saturating_sub(1) {
            let below = level - 1;
            let _ = write!(items, "  let {name}{level} = {}(left: {name}{below}, right: {name}{below});\n", ty(level));
        }
    }
    for input in 0..depth {
        let (left, right) = match input {
            0 => ("1_u64".to_owned(), "2_u64".to_owned()),
            _ => (format!("one{}", input - 1), format!("two{}", input - 1)),
        };
        let _ = write!(items, "  let split{input}at{input} = {}(left: {left}, right: {right});\n", ty(input));
        for level in input + 1..depth {
            let below = level - 1;
            let _ = write!(
                items,
                "  let split{input}at{level} = {}(left: split{input}at{below}, right: split{input}at{below});\n",
                ty(level)
            );
        }
    }
    let _ = write!(items, "  let kept0 = split0at{top};\n");
    for input in 1..depth {
        let _ = write!(
            items,
            "  let kept{input} = if flag{input} {{\n    give split{input}at{top};\n  }} else {{\n    give kept{};\n  }}\n",
            input - 1
        );
    }
    let _ = write!(items, "  return kept{top};\n}}\n");
    items
}

/// Structs `S0` to `S{depth}`, each with two fields of the one below.
fn structs(depth: usize) -> String {
    let mut out = "struct S0 {\n  a: u64;\n  b: u64;\n}\n\n".to_owned();
    for level in 1..=depth {
        let below = level - 1;
        let _ = write!(out, "struct S{level} {{\n  a: S{below};\n  b: S{below};\n}}\n\n");
    }
    out
}

/// References `p1` to `p{depth}`, each one of two fields of the one before.
fn descent(depth: usize) -> String {
    let mut out = String::new();
    for level in 1..=depth {
        let from = if level == 1 { "s".to_owned() } else { format!("p{}", level - 1) };
        let _ = write!(out, "  let p{level} = &{from}^.a;\n  if n > {level}_u64 {{\n    set p{level} = &{from}^.b;\n  }}\n");
    }
    out
}

/// Place 3: a subscript with no proof, under a fact about a value read
/// through `depth` two-way references where `fact`.
fn read_fact(depth: usize, fact: bool) -> String {
    let condition = if fact { format!("p{depth}^.a < 5_u64") } else { "n < 5_u64".to_owned() };
    format!(
        "{}fn probe(s: &S{depth}, cells: &[u64], k: u64, n: u64) -> result: unit reads(s), writes(cells) {{\n{}  if {condition} {{\n    set cells^[k] = 1_u64;\n  }}\n  return unit;\n}}\n",
        structs(depth),
        descent(depth),
    )
}

/// Place 4.
fn plain_read(depth: usize) -> String {
    format!(
        "{}fn probe(s: &S{depth}, n: u64) -> result: u64 reads(s) {{\n{}  let v = p{depth}^.a;\n  let w = v + 1_u64;\n  return w;\n}}\n",
        structs(depth),
        descent(depth),
    )
}

/// Place 9: `depth` nested loops, each filling an array of its own.
fn nested_loops(depth: usize) -> String {
    let mut body = String::new();
    let mut close = String::new();
    for level in 0..depth {
        let pad = "  ".repeat(level + 1);
        let _ = write!(
            body,
            "{pad}let own{level} = box_array_filled::<u64>(count: 16_u64, value: 0_u64);\n{pad}for (k{level} in 0_u64..16_u64) {{\n{pad}  set own{level}.inner[k{level}] = limit;\n"
        );
        close.insert_str(0, &format!("{pad}}}\n"));
    }
    format!("fn probe(limit: u64) -> result: unit pure {{\n{body}{close}  return unit;\n}}\n")
}

/// Place 11: two writes under a fact about a value below `depth` two-way
/// references that differ in a subscript.
fn pair_reads(depth: usize, fact: bool) -> String {
    let mut out = "struct L0 {\n  n: u64;\n}\n\n".to_owned();
    for level in 1..=depth {
        let _ = write!(out, "struct L{level} {{\n  items: Array<L{}, 4>;\n}}\n\n", level - 1);
    }
    let _ = write!(
        out,
        "fn probe(root: &L{depth}, cells: &[u64], n: u64, x: u64, y: u64, x1: u64, z: u64) -> result: unit reads(root), writes(cells) contract {{\n  requires x < 4_u64;\n  requires y < 4_u64;\n  requires cells^.len == 8_u64;\n  requires x1 < 8_u64;\n  requires z < 8_u64;\n}} {{\n  let q{depth} = root;\n"
    );
    for level in (0..depth).rev() {
        let above = level + 1;
        let _ = write!(out, "  let q{level} = &q{above}^.items[x];\n  if n > {level}_u64 {{\n    set q{level} = &q{above}^.items[y];\n  }}\n");
    }
    let condition = if fact { "q0^.n < 5_u64" } else { "n < 5_u64" };
    let _ = write!(out, "  if {condition} {{\n    set cells^[x1] = 1_u64;\n    set cells^[z] = 2_u64;\n  }}\n  return unit;\n}}\n");
    out
}

/// Place 6: `depth` bindings, each naming the one before twice.
fn bindings(depth: usize) -> String {
    let mut out = "interface Work<T: copy> {\n  fn run(value: T) -> result: T pure;\n}\n\nfn same(value: u8) -> result: u8 pure {\n  return value;\n}\n\nfn mix<interface Work<A>, interface Work<B>>(value: u8) -> result: u8 pure {\n  return value;\n}\n\nbinding B0 : Work<u8> {\n  run = same;\n}\n\n".to_owned();
    for level in 1..=depth {
        let below = level - 1;
        let _ = write!(out, "binding B{level} : Work<u8> {{\n  run = mix::<B{below}, B{below}>;\n}}\n\n");
    }
    let _ = write!(out, "fn probe() -> result: u8 pure {{\n  let given = mix::<B{depth}, B{depth}>(value: 1_u8);\n  return given;\n}}\n");
    out
}

/// A fact that holds where `depth` nested loops are left, each from every
/// loop inside it.
fn exits(depth: usize) -> String {
    let pad = |level: usize| "  ".repeat(depth - level + 1);
    let mut body = format!("{0}if m >= 5_u64 {{\n{0}  return unit;\n{0}}}\n", pad(0));
    let mut condition = 0;
    for level in 1..=depth {
        let inner = pad(level - 1);
        for outer in level..=depth {
            condition += 1;
            let _ = write!(body, "{inner}if n == {condition}_u64 {{\n{inner}  break @e{outer};\n{inner}}}\n");
        }
        body = format!("{0}loop @e{level} {{\n{body}{inner}break @e{level};\n{0}}}\n", pad(level));
    }
    format!("fn probe(n: u64, m: u64) -> result: unit pure {{\n{body}  invariant small: m <= 4_u64;\n  return unit;\n}}\n")
}

/// Place 5.
fn draft_case(id: &str) -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/conformance/next/cases").join(format!("{id}.wf"));
    std::fs::read_to_string(path).expect("the case reads")
}

/// Prints what judging the fact sources of `function` takes.
fn judge(label: &str, function: &CheckedFunction, form: &IrFunction, inputs: &AnalysisInputs<'_>, vacuity: Vacuity) {
    let types = Types {
        nominals: inputs.nominals,
        elements: inputs.elements,
        derived_consts: inputs.derived_consts,
        constants: inputs.constants,
    };
    let names = Names::of(function, form, inputs);
    let began = Instant::now();
    let mut state = State::new(form, function.id, inputs.callees, types).expect("the state forms");
    let formed = began.elapsed();
    let context = Context { function, contracts: inputs.contracts, names: &names, taken: None, vacuity, alone: None };
    theory::counted::take();
    phases::start();
    let began = Instant::now();
    let judged = sources::judge_state(&mut state, &context, Shortcuts::On);
    let took = began.elapsed();
    println!("GROWTH {label} reads compared {}", phases::COMPARED.swap(0, Ordering::Relaxed));
    let (phases, theory) = (phases::take(), theory::counted::take());
    println!("GROWTH {label} {} {}", function.name, state.fact_shape());
    if let Ok((sources, _)) = &judged {
        use std::hash::{Hash, Hasher};
        let mut hasher = std::hash::DefaultHasher::new();
        format!("{sources:?}").hash(&mut hasher);
        println!("GROWTH {label} {} sources {:x}", function.name, hasher.finish());
    }
    match judged {
        Ok((sources, work)) => println!(
            "GROWTH {label} {} sources {took:?} state {formed:?} records {} probes {} trials {} shortcut {} calls {} literals {} values {} {phases:?}",
            function.name,
            sources.answers.len(),
            work.probes,
            work.trials,
            work.shortcut,
            theory.calls,
            theory.literals,
            state.value_count(),
        ),
        Err(failure) => println!("GROWTH {label} {} sources fail after {took:?}: {}", function.name, failure.0),
    }
}

fn wanted(name: &str, only: &[String]) -> bool {
    only.iter().any(|one| one == "all" || name == one || name.ends_with(&format!("::{one}")))
}

/// Runs the stages `WF_GROWTH_STAGES` names, a letter each, over `check`.
fn stages(label: &str, only: &[String], check: impl Fn(RuleSet) -> Result<(), String>) {
    let chosen = std::env::var("WF_GROWTH_STAGES").unwrap_or_else(|_| "asp".to_owned());
    for stage in chosen.chars() {
        let began = Instant::now();
        match stage {
            'a' | 'd' => {
                let rules = if stage == 'a' { RuleSet::Active } else { RuleSet::Draft };
                phases::EXPANSIONS.store(0, Ordering::Relaxed);
                let outcome = check(rules).err().map(|text| text.chars().take(240).collect::<String>());
                println!(
                    "GROWTH {label} check {stage} {:?} expansions {} outcome {outcome:?}",
                    began.elapsed(),
                    phases::EXPANSIONS.load(Ordering::Relaxed)
                );
            }
            's' | 'v' => {
                let vacuity = move || if stage == 's' { Vacuity::Unasked } else { Vacuity::Asked };
                let (only, label) = (only.to_vec(), format!("{label} {stage}"));
                let recording = States::visiting(move |function, form, inputs| {
                    if wanted(&function.name, &only) {
                        judge(&label, function, form, inputs, vacuity());
                    }
                });
                let relations = Relations::contracts_only();
                let _ = check(RuleSet::Active);
                drop(recording);
                drop(relations.finish());
            }
            'p' => {
                let _contracts = Relations::contracts_only();
                let recording = Permissions::start();
                let _ = check(RuleSet::Active);
                counted::take();
                theory::counted::take();
                // Prints a line of its own for each function judged.
                let _ = recording.finish();
            }
            other => panic!("no stage {other}"),
        }
    }
}

#[test]
#[ignore = "temporary (#1853): run by name with a program and a size"]
fn growth_probe() {
    let program = std::env::var("WF_GROWTH_PROGRAM").expect("a program");
    let size = std::env::var("WF_GROWTH_SIZE").map_or(0, |size| size.parse::<usize>().expect("a size"));
    let only = std::env::var("WF_GROWTH_ONLY").unwrap_or_else(|_| "probe".to_owned());
    let only = only.split(',').map(str::to_owned).collect::<Vec<_>>();
    let label = format!("{program} {size}");
    if let Ok(graph) = std::env::var("WF_GROWTH_GRAPH") {
        stages(&label, &only, |_| check_program(Path::new(&graph)));
        return;
    }
    let items = match program.as_str() {
        "window" => window(size),
        "shared" => shared_fields(size),
        "mixed" => mixed_constants(size),
        "readfact" => read_fact(size, true),
        "readplain" => read_fact(size, false),
        "plain" => plain_read(size),
        "loops" => nested_loops(size),
        "pair" => pair_reads(size, true),
        "pairplain" => pair_reads(size, false),
        "bindings" => bindings(size),
        "exits" => exits(size),
        "at" => draft_case("rel6-pos-instances-of-two-rounds-at-the-ceiling"),
        "past" => draft_case("rel6-neg-instances-of-two-rounds-past-the-ceiling"),
        other => panic!("no program {other}"),
    };
    let source = if items.contains("fn main(") { items } else { format!("{items}{MAIN}") };
    stages(&label, &only, |rules| {
        crate::check_under(&[SourceInput::new("probe.wf", source.as_bytes())], CompilerLimits::default(), rules)
            .map_err(|failure| failure.to_string())
    });
}
