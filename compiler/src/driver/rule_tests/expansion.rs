//! [FN-12] The limit on generic expansion: which declarations it rejects and with what counts,
//! which records each module's verdict reads, and the work it does.

mod corners;

use super::{assert_accepted, judge, rejected};
use crate::semantic::take_expansion_work;
use crate::{CompilationFailure, CompilerLimits, DiagnosticFormat, SourceInput};

/// How often one check judges the limit: before the preflight of the
/// postcondition selectors, which forms nominals and signatures and runs in
/// every unit since the prelude has postconditions, and before the unit's own.
const JUDGMENTS: usize = 2;

const MAIN: &str = "
fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";

/// `level<at>`, applying the level after it at each of `arguments`.
fn level(at: usize, arguments: &[&str]) -> String {
    let calls = arguments
        .iter()
        .enumerate()
        .map(|(part, argument)| format!("  let part{part} = level{}::<{argument}>();\n", at + 1))
        .collect::<String>();
    format!("fn level{at}<T: drop>() -> result: u8 pure {{\n{calls}  return 0_u8;\n}}\n")
}

/// `levels` levels that each apply the next at two wrappers of `T`.
fn levels(levels: usize) -> Vec<String> {
    (0..=levels)
        .map(|at| {
            level(
                at,
                if at == levels {
                    &[]
                } else {
                    &["Option<T>", "Box<T>"]
                },
            )
        })
        .collect()
}

fn program(items: &[String]) -> String {
    format!("{}{MAIN}", items.join("\n"))
}

/// The routes of a rejection, read from its JSON form.
fn routes(failure: &CompilationFailure) -> Vec<Vec<usize>> {
    let json = failure.render(DiagnosticFormat::Json);
    let routes = json
        .split_once("\"routes\":[[")
        .expect("the routes are printed")
        .1;
    let routes = routes.split_once("]]").expect("the routes end").0;
    routes
        .split("],[")
        .map(|route| {
            route
                .split(',')
                .map(|number| number.parse().expect("a number"))
                .collect()
        })
        .collect()
}

/// Whether `failure` is the limit's, with this allowance and this number of
/// applications on the way.
fn beyond(failure: &CompilationFailure, declaration: &str, allowance: usize, applications: usize) {
    assert_eq!(failure.rule_id(), Some("FN-12"), "{failure}");
    let text = failure.to_string();
    assert!(
        text.contains(&format!("\n  declaration: {declaration}\n")),
        "{text}"
    );
    assert!(
        text.contains(&format!("\n  allowance: {allowance}\n")),
        "{text}"
    );
    assert!(
        text.contains(&format!("{{number: {applications},")),
        "{text}"
    );
    assert!(
        !text.contains(&format!("{{number: {},", applications + 1)),
        "{text}"
    );
    assert_eq!(routes(failure).len(), allowance + 1, "{text}");
}

#[test]
fn eight_levels_reach_the_limit_and_nine_pass_it() {
    assert_accepted(&program(&levels(8)));
    let nine = program(&levels(9));
    let (failure, cited) = rejected(&nine);
    assert!(cited.starts_with("fn level0<"), "{cited}");
    beyond(&failure, "level9", 288, 18);
    // Level `i` writes applications 2i + 1 and 2i + 2, so a list that
    // arrives at level9 is one of the two at each level in order.
    let mut routes = routes(&failure);
    for route in &routes {
        assert_eq!(route.len(), 9, "{route:?}");
        for (at, number) in route.iter().enumerate() {
            assert!(*number == 2 * at + 1 || *number == 2 * at + 2, "{route:?}");
        }
    }
    routes.sort();
    routes.dedup();
    assert_eq!(routes.len(), 289, "each route is another list");
    let text = failure.to_string();
    assert!(text.contains(" and 285 more\n"), "{text}");
}

#[test]
fn order_repeats_and_other_declarations_change_no_count() {
    let other = "fn other<T: drop>() -> result: u8 pure {\n  let part0 = other::<T>();\n  return level0::<Array<T, 3>>();\n}\n";
    let repeated = |count: usize| {
        (0..=count)
            .map(|at| {
                let arguments: &[&str] = if at == count {
                    &[]
                } else {
                    &["Box<T>", "Option<T>", "Box<T>", "Option<T>"]
                };
                level(at, arguments)
            })
            .rev()
            .chain([other.replace("level0::<Array<T, 3>>()", "0_u8")])
            .collect::<Vec<_>>()
    };
    assert_accepted(&program(&repeated(8)));
    let source = program(&repeated(9));
    let (failure, cited) = rejected(&source);
    assert!(cited.starts_with("fn level0<"), "{cited}");
    beyond(&failure, "level9", 288, 18);
}

#[test]
fn constructions_and_group_members_are_applications_of_their_writer() {
    for (source, writer, target) in [
        (
            include_str!(
                "../../../../tests/conformance/cases/fn12-neg-last-level-constructs-at-two-types.wf"
            ),
            "fn level0<",
            "Cell",
        ),
        (
            include_str!(
                "../../../../tests/conformance/cases/fn12-neg-group-member-signature-applies-a-doubling-struct.wf"
            ),
            "fn build<interface Reader<R>>",
            "S8",
        ),
    ] {
        let (failure, cited) = rejected(source);
        assert!(cited.starts_with(writer), "{cited}");
        beyond(&failure, target, 288, 18);
    }
}

/// Ninety-six levels that each write their parameter twice in the next one's
/// argument, then nine levels that double the lists. Written out, the last
/// of the first terms holds 2^96 parameters.
fn doubled(parameter: &str, twice: &str, wrap: [&str; 2]) -> String {
    const LEVELS: usize = 96;
    let body = |at: usize, arguments: &[&str]| {
        level(at, arguments).replacen("<T: drop>", &format!("<{parameter}>"), 1)
    };
    let items = (0..=LEVELS + 9)
        .map(|at| match at {
            at if at < LEVELS => body(at, &[twice]),
            at if at < LEVELS + 9 => body(at, &wrap),
            at => body(at, &[]),
        })
        .collect::<Vec<_>>();
    format!(
        "struct Both<L: drop, R: drop> {{\n  left: L;\n  right: R;\n}}\n\nfn both<fn left() -> result: u8 pure, fn right() -> result: u8 pure>() -> result: u8 pure {{\n  return 0_u8;\n}}\n\nfn one<fn only() -> result: u8 pure>() -> result: u8 pure {{\n  return 0_u8;\n}}\n\n{}",
        program(&items)
    )
}

#[test]
fn work_does_not_grow_with_a_terms_written_size() {
    for (parameter, twice, wrap) in [
        ("T: drop", "Both<T, T>", ["Option<T>", "Box<T>"]),
        ("const T: u64", "T + T", ["T * 2", "T * 3"]),
        (
            "fn T() -> result: u8 pure",
            "fn both::<fn T, fn T>",
            ["fn one::<fn T>", "fn both::<fn T, fn one::<fn T>>"],
        ),
    ] {
        let (parameter, twice) = (
            parameter.replace(" T()", " t()"),
            twice.replace("fn T", "fn t"),
        );
        let wrap = wrap.map(|argument| argument.replace("fn T", "fn t"));
        let (parameter, twice, wrap) = if parameter.starts_with("const") {
            let lower = |text: &str| text.replace('T', "n");
            (
                lower(&parameter),
                lower(&twice),
                wrap.map(|text| lower(&text)),
            )
        } else {
            (parameter, twice, wrap)
        };
        let source = doubled(&parameter, &twice, [&wrap[0], &wrap[1]]);
        take_expansion_work();
        let failure = judge(&source).expect_err("the last nine levels pass the limit");
        assert_eq!(failure.rule_id(), Some("FN-12"), "{failure}");
        // The first 97 declarations each meet one list at each doubling
        // level and under 1,024 below them, over arguments of at most five
        // nodes.
        let work = take_expansion_work();
        assert_eq!(work.judged, JUDGMENTS);
        assert!(work.nodes < JUDGMENTS * 97 * (96 + 1024) * 5, "{work:?}");
    }
}

/// Sixteen bindings that each name the one before twice in their member's
/// arguments, used by `main` beside a chain that passes the limit, so that no
/// instance is formed. Written out, the last binding holds 2^16 functions.
#[test]
fn work_does_not_grow_with_a_nested_bindings_written_size() {
    const DEPTH: usize = 16;
    let mut items = vec![
        "interface Work<A: drop> {\n  fn run() -> result: u8 pure;\n}\n".to_owned(),
        "fn zero() -> result: u8 pure {\n  return 0_u8;\n}\n".to_owned(),
        "fn mix<interface Work<P>, interface Work<Q>>() -> result: u8 pure {\n  return 0_u8;\n}\n"
            .to_owned(),
        "binding B0 : Work<u8> {\n  run = zero;\n}\n".to_owned(),
    ];
    items.extend((1..=DEPTH).map(|at| {
        let before = at - 1;
        format!("binding B{at} : Work<u8> {{\n  run = mix::<B{before}, B{before}>;\n}}\n")
    }));
    items.extend(levels(9));
    let source = program(&items).replace(
        "  return std::process",
        &format!("  let mixed = mix::<B{DEPTH}, B{DEPTH}>();\n  return std::process"),
    );
    take_expansion_work();
    let (failure, cited) = rejected(&source);
    assert!(cited.starts_with("fn level0<"), "{cited}");
    beyond(&failure, "level9", 288, 18);
    // `main` applies `mix` at each depth, with four arguments each time, and
    // each of those applications is turned into rows once more where the
    // binding above names it. The chain writes 18 arguments of two nodes.
    let work = take_expansion_work();
    assert_eq!(work.judged, JUDGMENTS);
    assert!(
        work.arguments <= JUDGMENTS * (2 * 4 * (DEPTH + 1) + 2 * 18),
        "{work:?}"
    );
}

/// A module program's records by path, whose graph is `graph`.
pub(super) struct Modules {
    graph: String,
    records: Vec<(String, String)>,
}

impl Modules {
    pub(super) fn new(graph: &str, records: &[(&str, &str)]) -> Self {
        let mut records = records
            .iter()
            .map(|(path, text)| ((*path).to_owned(), (*text).to_owned()))
            .collect::<Vec<_>>();
        records.push((
            "module.wfm".to_owned(),
            "public fn main() -> status: std::process::ExitStatus pure doc \"Runs the case.\";\n"
                .to_owned(),
        ));
        Self {
            graph: graph.to_owned(),
            records,
        }
    }

    pub(super) fn with<Verdict>(
        &self,
        judge: impl FnOnce(&crate::ModuleGraph, &[SourceInput<'_>]) -> Verdict,
    ) -> Verdict {
        let graph = crate::form_module_graph(
            SourceInput::new("modules.wfg", self.graph.as_bytes()),
            CompilerLimits::default(),
        )
        .expect("the graph forms");
        let records = self
            .records
            .iter()
            .map(|(path, text)| (path.as_str(), text.as_bytes()))
            .collect::<Vec<_>>();
        let inputs = crate::driver::tests::module_inputs(&graph, &records);
        judge(&graph, &inputs)
    }

    /// One module's own verdict, or its interface's.
    fn module(&self, module: &str, interface_only: bool) -> Result<(), CompilationFailure> {
        self.with(|graph, inputs| {
            crate::check_module(
                graph,
                inputs,
                module,
                interface_only,
                CompilerLimits::default(),
            )
        })
    }
}

/// `S0` to `S<levels>`, each naming the next at two wrappers.
fn structs(levels: usize) -> String {
    (0..=levels)
        .map(|at| {
            let fields = if at == levels {
                "  public item: T;\n".to_owned()
            } else {
                let next = at + 1;
                format!("  public left: Option<Box<S{next}<Option<T>>>>;\n  public right: Option<Box<S{next}<Box<T>>>>;\n")
            };
            format!("public struct S{at}<T: drop> {{\n{fields}}}\n\n")
        })
        .collect()
}

const GRAPH: &str = "pkg::data: [];\npkg: [pkg::data, std::process];\n\nentry main = pkg::main;\n";

/// The rejection a source writer reads, apart from the names each module
/// gives the declarations.
fn place(failure: &CompilationFailure) -> (Option<&str>, String, Vec<Vec<usize>>) {
    let location = failure.location().expect("a source rejection has a place");
    (
        failure.rule_id(),
        format!("{}:{}:{}", location.path, location.line, location.column),
        routes(failure),
    )
}

#[test]
fn an_interface_beyond_the_limit_is_one_verdict_for_every_reader() {
    // The second program's root record has a postcondition of its own.
    let checked = "fn same(value: u8) -> result: u8 pure contract {\n  ensures result == value;\n} {\n  return value;\n}\n";
    for extra in ["", checked] {
        let interface = structs(9).trim_end().to_owned() + "\n";
        let main = format!("{extra}{MAIN}").trim_start().to_owned();
        let modules = Modules::new(
            GRAPH,
            &[("data/module.wfm", &interface), ("main.wf", &main)],
        );
        let owner = modules
            .module("pkg::data", false)
            .expect_err("the interface is refused");
        beyond(&owner, "S9", 288, 18);
        let alone = modules
            .module("pkg::data", true)
            .expect_err("the interface alone is refused");
        take_expansion_work();
        let reader = modules
            .module("pkg", false)
            .expect_err("a reader refuses the interface");
        let work = take_expansion_work();
        assert_eq!((work.judged, work.instances), (JUDGMENTS, 0));
        assert_eq!(place(&reader), place(&owner));
        assert_eq!(place(&alone), place(&owner));
        beyond(&reader, "pkg::data::S9", 288, 18);
    }
    let within = structs(3).trim_end().to_owned() + "\n";
    let modules = Modules::new(
        GRAPH,
        &[("data/module.wfm", &within), ("main.wf", MAIN.trim_start())],
    );
    take_expansion_work();
    modules
        .module("pkg", false)
        .expect("three levels are within the limit");
    assert!(
        take_expansion_work().instances > 0,
        "a check forms instances"
    );
}

/// A unit can hold the implementation records of the modules its target
/// reads. Here a library body applies `S8` fifteen more times, and over it
/// the reader's 527 lists would be within an allowance of 544.
#[test]
fn library_bodies_in_the_unit_change_no_verdict() {
    let interface = format!(
        "{}public fn pad<T: drop>() -> result: u8 pure doc \"Applies the last struct.\";\n",
        structs(8)
    );
    let parts = (1..=15)
        .map(|length| format!("  let part{length} = hold::<S8<Array<T, {length}>>>();\n"))
        .collect::<String>();
    let body = format!(
        "fn hold<H: drop>() -> result: u8 pure {{\n  return 0_u8;\n}}\n\nfn pad<T: drop>() -> result: u8 pure {{\n  doc \"Applies the last struct.\";\n{parts}  return 0_u8;\n}}\n"
    );
    let main = format!(
        "fn reader<T: drop>(left: pkg::data::S0<Option<T>>, right: pkg::data::S0<Box<T>>) -> result: u8 pure {{\n  return pkg::data::pad::<T>();\n}}\n{MAIN}"
    );
    let modules = Modules::new(
        GRAPH,
        &[
            ("data/module.wfm", &interface),
            ("data/data.wf", &body),
            ("main.wf", &main),
        ],
    );
    let restricted = modules
        .module("pkg", false)
        .expect_err("the reader is refused on the interface");
    beyond(&restricted, "pkg::data::S8", 288, 18);
    take_expansion_work();
    let full = modules.with(|graph, inputs| {
        crate::driver::with_checked_program_using(
            &crate::driver::with_library_records(graph, inputs),
            Some(graph.modules()),
            CompilerLimits::default(),
            None,
            crate::VerdictScope::Module(graph.module_named("pkg").expect("the root module")),
            |_, _| Ok(()),
        )
        .expect_err("the reader is refused beside every body")
    });
    assert_eq!(full.to_string(), restricted.to_string());
    assert_eq!(take_expansion_work().foreign_bodies, 0);
}

#[test]
fn a_body_change_leaves_every_other_modules_verdict() {
    let interface = "public fn level<T: drop>() -> result: u8 pure doc \"Runs a chain.\";\n";
    let user = format!(
        "fn use_it<T: drop>() -> result: u8 pure {{\n  let part = pkg::data::level::<Option<T>>();\n  return part;\n}}\n{MAIN}"
    );
    let body = |count: usize| {
        let chain = levels(count);
        format!(
            "fn level<T: drop>() -> result: u8 pure {{\n  doc \"Runs the chain.\";\n  return level0::<T>();\n}}\n\n{}",
            chain.join("\n")
        )
    };
    for (count, accepted) in [(8, true), (9, false)] {
        let body = body(count);
        let modules = Modules::new(
            GRAPH,
            &[
                ("data/module.wfm", interface),
                ("data/data.wf", &body),
                ("main.wf", &user),
            ],
        );
        assert_eq!(modules.module("pkg::data", false).is_ok(), accepted);
        modules
            .module("pkg", false)
            .expect("the reader's verdict reads no body");
    }
}

/// The counter tells a judgment at composition from none in a program of any
/// size, so the bodies here double once.
#[test]
fn a_composition_judges_no_limit() {
    let interface = "public fn level<T: drop>() -> result: u8 pure doc \"Doubles once.\";\n";
    let data = levels(1).join("\n").replacen(
        "fn level0<T: drop>() -> result: u8 pure {\n",
        "fn level<T: drop>() -> result: u8 pure {\n  doc \"Doubles once.\";\n",
        1,
    );
    let main = "fn main() -> status: std::process::ExitStatus pure {\n  let code = pkg::data::level::<u8>();\n  return std::process::exit_status(code: code);\n}\n";
    let modules = Modules::new(
        GRAPH,
        &[
            ("data/module.wfm", interface),
            ("data/data.wf", &data),
            ("main.wf", main),
        ],
    );
    modules.with(|graph, inputs| {
        take_expansion_work();
        crate::check_module_entry(
            graph,
            inputs,
            crate::ModuleEntry::Named("main"),
            CompilerLimits::default(),
        )
        .expect("the program composes");
        // The entry selects the program's two modules and the library's,
        // whose verdicts make all the judgments: composing adds none.
        let root = graph.module_named("pkg").expect("the root module");
        let records = crate::driver::with_library_records(graph, inputs);
        let (selected, _) = crate::driver::composition_inputs(graph, &records, root);
        assert!(selected.len() > 2);
        assert_eq!(take_expansion_work().judged, JUDGMENTS * selected.len());
    });
}

#[test]
fn a_bundle_reads_no_library_body() {
    // A bundle's unit holds the bodies of the library modules it names, and
    // its verdict reads those modules' interfaces alone, as a module's does.
    let items = format!(
        "alias Map = std::collections::hash_map::HashMap;\n\n{}",
        levels(9).join("\n")
    );
    let bundle = format!("{items}{MAIN}");
    take_expansion_work();
    let failure = judge(&bundle).expect_err("nine levels pass the limit");
    beyond(&failure, "level9", 288, 18);
    let work = take_expansion_work();
    assert_eq!((work.judged, work.foreign_bodies), (JUDGMENTS, 0));
    let modules = Modules::new(
        "pkg: [std::collections::hash_map, std::process];\n\nentry main = pkg::main;\n",
        &[("main.wf", &bundle)],
    );
    let module = modules
        .module("pkg", false)
        .expect_err("nine levels pass the limit");
    let place = |failure: &CompilationFailure| {
        let location = failure.location().expect("a place");
        (location.line, location.column, routes(failure))
    };
    assert_eq!(place(&failure), place(&module));
}

#[test]
fn a_cycle_is_reported_before_the_limit() {
    let source = include_str!(
        "../../../../tests/conformance/cases/fn6-neg-reported-before-the-expansion-limit.wf"
    );
    let (failure, _) = rejected(source);
    assert_eq!(failure.rule_id(), Some("FN-6"), "{failure}");
    let within = source.replace("deepen::<Option<G>>()", "deepen::<G>()");
    let (failure, cited) = rejected(&within);
    assert!(cited.starts_with("fn reset<"), "{cited}");
    beyond(&failure, "reset", 112, 7);
}

/// [REL-3] A postcondition's names are resolved after the checks of the
/// written applications, so both rules report before such an issue.
#[test]
fn the_limit_keeps_the_cycles_order_beside_a_delayed_name() {
    let delayed = "\nfn one() -> result: u8 pure contract {\n  ensures result == missing;\n} {\n  return 0_u8;\n}\n";
    let deepen = "fn deepen<G: drop>() -> result: u8 pure {\n  return deepen::<Option<G>>();\n}\n"
        .to_owned();
    let nine = levels(9).join("\n");
    for (items, rule) in [(deepen, "FN-6"), (nine, "FN-12")] {
        let failure =
            judge(&format!("{items}{delayed}{MAIN}")).expect_err("each program has two faults");
        assert_eq!(failure.rule_id(), Some(rule), "{failure}");
    }
}

/// [MOD-8] A module's record lists every declaration of another module that
/// the judgment of its own declarations reached, so an edit to one of them
/// asks for the verdict again.
#[test]
fn every_foreign_declaration_a_judgment_reaches_is_read() {
    let graph = "pkg::leaf: [];\npkg::base: [pkg::leaf];\npkg: [pkg::base, std::process];\n\nentry main = pkg::main;\n";
    let leaf = "public struct Inner<T: drop> {\n  public item: T;\n}\n\npublic struct Outer<T: drop> {\n  public inner: Inner<Option<T>>;\n}\n";
    let base = "public interface Reader<A: drop> {\n  fn read(value: pkg::leaf::Outer<A>) -> result: u8 pure;\n}\n\npublic struct Pair<T: drop> {\n  public left: T;\n  public right: T;\n}\n";
    let main = format!(
        "fn build<interface pkg::base::Reader<R>>(pair: pkg::base::Pair<Option<R>>) -> result: u8 pure {{\n  return 0_u8;\n}}\n{MAIN}"
    );
    let modules = Modules::new(
        graph,
        &[
            ("leaf/module.wfm", leaf),
            ("base/module.wfm", base),
            ("main.wf", &main),
        ],
    );
    take_expansion_work();
    modules
        .module("pkg", false)
        .expect("the module is within the limit");
    let foreign = take_expansion_work().foreign;
    let names = foreign
        .iter()
        .map(|(_, name)| name.as_str())
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(names, ["Inner", "Outer", "Pair"].into());
    modules.with(|graph, inputs| {
        let limits = CompilerLimits::default();
        let inputs = crate::driver::with_library_records(graph, inputs);
        let target = graph.module_named("pkg").expect("the root module");
        let selected = crate::driver::module_check_inputs(graph, &inputs, target, false);
        let bundle = crate::SourceBundle::with_prelude_and_modules(
            &selected,
            graph.modules().to_vec(),
            limits.source,
        )
        .expect("the records form a bundle");
        let canonical =
            crate::driver::canonical_syntax(&bundle, limits, false).expect("the records parse");
        let crate::ResolutionOutcome::Complete(resolved) = crate::resolve(canonical) else {
            panic!("the records resolve");
        };
        let read = crate::driver::reads::DeclarationReads::new(&resolved)
            .and_then(|reads| reads.read_declarations(target))
            .expect("the check's reads")
            .into_iter()
            .map(|(module, (_, name))| (module.index(), name))
            .collect::<std::collections::BTreeSet<_>>();
        assert!(foreign.is_subset(&read), "{foreign:?} {read:?}");
    });
}

#[test]
fn nominal_work_within_the_limit() {
    let counts = [6, 7, 8].map(|depth| {
        let interface = structs(depth).trim_end().to_owned() + "\n";
        let modules = Modules::new(
            GRAPH,
            &[
                ("data/module.wfm", &interface),
                ("main.wf", MAIN.trim_start()),
            ],
        );
        take_expansion_work();
        crate::semantic::instance_work::take();
        modules.module("pkg", false).expect("within FN-12");
        let work = take_expansion_work();
        let counts = crate::semantic::instance_work::take();
        assert!(work.instances > 0);
        counts
    });
    for pair in counts.windows(2) {
        let (small, large) = (pair[0], pair[1]);
        assert!(
            small.buckets > 0
                && large.buckets <= 3 * small.buckets
                && large.shapes <= 3 * small.shapes
                && large.pairs <= 3 * small.pairs
                && large.probes <= 3 * small.probes
                && large.objects <= 3 * small.objects
                && large.layout_slots <= 3 * small.layout_slots
                && large.layout_roots <= 3 * small.layout_roots
                && large.layout_nodes <= 3 * small.layout_nodes
                && large.layout_edges <= 3 * small.layout_edges,
            "{counts:?}"
        );
    }
}

/// The concrete leaf checks frozen content or takes a lock over the same
/// repeated type. No repeated type is written out in the generated input.
fn repeated_leaf(depth: usize, seed: &str, body: &str) -> String {
    let mut source = "struct Pair<A: drop, B: drop> {\n  left: A;\n  right: B;\n}\n\nstruct State<T: drop> {\n  byte: u8;\n}\n\n".to_owned();
    for level in 0..depth {
        source.push_str(&format!(
            "fn level{level}<T: drop>() -> result: u8 pure waits {{\n  return level{}::<Pair<T, T>>();\n}}\n\n",
            level + 1
        ));
    }
    source.push_str(&format!(
        "fn level{depth}<T: drop>() -> result: u8 pure waits {{\n{body}  return 7_u8;\n}}\n\nfn main() -> status: std::process::ExitStatus pure waits {{\n  let value = level0::<{seed}>();\n  return std::process::exit_status(code: value);\n}}\n"
    ));
    source
}

#[test]
fn repeated_state_order_ledger_and_receipts_stay_shared() {
    use crate::semantic::instance_work;
    let body = "  let initial = State<T>(byte: 0_u8);\n  let cell = shared_new::<State<T>>(value: initial);\n  atomic s = &cell {\n    set s^.byte = 1_u8;\n  }\n";
    let [small, large] = [5, 10].map(|depth| {
        let source = repeated_leaf(depth, "u8", body);
        let kept = super::nested_subscripts::Kept::default();
        instance_work::take();
        kept.check(&source).0.expect("the state checks");
        let work = instance_work::take();
        let (again, reused) = kept.check(&source);
        again.expect("the repeated check accepts");
        assert!(reused > 0 && kept.missed.lock().unwrap().is_empty());
        let changed = repeated_leaf(depth, "u16", body);
        kept.check(&changed).0.expect("the changed state checks");
        assert!(
            !kept.missed.lock().unwrap().is_empty(),
            "the changed instance needs a new analysis"
        );
        work
    });
    for (before, after) in [
        (small.atomic_nodes, large.atomic_nodes),
        (small.atomic_bytes, large.atomic_bytes),
        (small.ledger_nodes, large.ledger_nodes),
        (small.ledger_intermediate, large.ledger_intermediate),
        (small.ledger_bytes, large.ledger_bytes),
        (small.receipt_nodes, large.receipt_nodes),
        (small.receipt_bytes, large.receipt_bytes),
    ] {
        assert!(
            before > 0 && after > 0 && after <= 3 * before,
            "{small:?} {large:?}"
        );
    }
}

#[test]
fn repeated_frozen_content_reports_only_the_first_forbidden_path() {
    use crate::semantic::instance_work;
    let body = "  let empty = None<Frozen<T>>();\n";
    let [small, large] = [5, 10].map(|depth| {
        instance_work::take();
        judge(&repeated_leaf(depth, "u8", body)).expect("immutable content");
        let accepted = instance_work::take();
        assert!(accepted.frozen_visits > 0 && accepted.path_bytes == 0);
        let source = repeated_leaf(depth, "Shared<u8>", body);
        let (failure, cited) = rejected(&source);
        let refused = instance_work::take();
        assert_eq!(failure.rule_id(), Some("SHARE-1"), "{failure}");
        assert_eq!(cited, "T");
        let text = failure.to_string();
        assert!(
            text.contains("Pair<") && text.contains(&".left".repeat(depth)),
            "{text}"
        );
        assert_eq!(accepted.path_intermediate, 0);
        [
            accepted.frozen_visits,
            refused.frozen_visits,
            refused.path_bytes,
            refused.path_nodes,
            refused.path_intermediate,
            text.len(),
        ]
    });
    for (before, after) in small.into_iter().zip(large) {
        assert!(
            before > 0 && after > 0 && after <= 3 * before,
            "{small:?} {large:?}"
        );
    }
}
