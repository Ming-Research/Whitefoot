//! [REL-6, DIAG-1] the offer to restate a callee's requirement whose
//! definitions are too long to write out.
//!
//! The oracle of a repair is the decision
//! `repairs-pinned-with-applied-sources`: a repair carried out as written
//! gives an accepted source. Here the declarations are read out of the
//! printed repair and put into the caller's contract unchanged.

use super::{CompilerLimits, SourceInput};
use crate::check;

const MAIN: &str = "fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";

const RESTATE: &str = "in the function's `contract`, so that each caller establishes it: add ";

fn said(source: &str) -> String {
    check(
        &[SourceInput::new("restated.wf", source.as_bytes())],
        CompilerLimits::default(),
    )
    .map_or_else(|failure| failure.to_string(), |()| "accepted".to_owned())
}

/// `d0 = first`, then each later `dN = dN-1 <operator> dN-1`, `size` in all.
fn doubled(size: usize, first: &str, operator: &str) -> String {
    let mut defines = format!("  define d0 = {first};\n");
    for index in 1..size {
        let before = index - 1;
        defines.push_str(&format!(
            "  define d{index} = d{before} {operator} d{before};\n"
        ));
    }
    defines
}

/// `need`, which requires every element below the last of `defines`.
fn need(element: &str, defines: &str, last: &str) -> String {
    format!(
        "fn need(v: &[{element}], n: {element}) -> out: unit pure contract {{\n{defines}  requires forall small(k in 0_u64..v^.len): v^[k] < {last};\n}} {{\n  return unit;\n}}\n\n"
    )
}

/// The declarations the repair of `rejection` offers to add, if it offers to.
fn offered(rejection: &str) -> Option<Vec<String>> {
    let fix = rejection
        .lines()
        .find_map(|line| line.split_once(RESTATE))?
        .1;
    Some(
        fix.split('`')
            .skip(1)
            .step_by(2)
            .map(str::to_owned)
            .collect(),
    )
}

/// Names the elements of `v` and states nothing of them: [EFF-5] a function
/// names what the contract of a callee it passes `v` to reads through it.
const NAMES_V: &str = "requires forall held(at in 0_u64..0_u64): v^[at] <= v^[at];";

/// The contract of `lines` and [`NAMES_V`], which follows the definitions.
fn naming_v(lines: &[String]) -> String {
    let defines = lines.partition_point(|line| line.starts_with("define "));
    let (defines, clauses) = lines.split_at(defines);
    let lines = [defines, &[NAMES_V.to_owned()], clauses].concat();
    format!(" contract {{\n  {}\n}}", lines.join("\n  "))
}

/// The function `signature`, with `contract` and `body`.
fn relay(signature: &str, contract: &[String], body: &str) -> String {
    let contract = if signature.contains("v: &[") {
        naming_v(contract)
    } else if contract.is_empty() {
        String::new()
    } else {
        format!(" contract {{\n  {}\n}}", contract.join("\n  "))
    };
    // A signature that begins with generic parameters writes its own `(`.
    let open = if signature.starts_with('<') { "" } else { "(" };
    let result = if signature.contains("Option<u64>") {
        "None<u64>()"
    } else {
        "unit"
    };
    format!("fn relay{open}{signature}{contract} {{\n{body}  return {result};\n}}\n\n")
}

/// The rejection of a call of `callee` from `relay`, and, where it offers to
/// restate the requirement, the verdict of the source that does so.
fn restate(callee: &str, signature: &str, own: &[&str], body: &str) -> (String, Option<String>) {
    let own = own
        .iter()
        .map(|line| (*line).to_owned())
        .collect::<Vec<_>>();
    let rejection = said(&format!("{callee}{}{MAIN}", relay(signature, &own, body)));
    assert!(
        rejection.contains("REL-6"),
        "the call owes the requirement: {rejection}"
    );
    let applied = offered(&rejection).map(|declarations| {
        // [GRAM-2] a contract writes its definitions, then `requires`, then
        // `ensures`.
        let (defines, clauses): (Vec<_>, Vec<_>) = declarations
            .into_iter()
            .partition(|line| line.starts_with("define "));
        let (kept, rest): (Vec<_>, Vec<_>) = own
            .iter()
            .cloned()
            .partition(|line| line.starts_with("define "));
        let (ensures, rest): (Vec<_>, Vec<_>) = rest
            .into_iter()
            .partition(|line| line.starts_with("ensures "));
        let contract = [kept, defines, rest, clauses, ensures].concat();
        said(&format!(
            "{callee}{}{MAIN}",
            relay(signature, &contract, body)
        ))
    });
    (rejection, applied)
}

/// The repair is offered and, carried out, accepted.
#[track_caller]
fn repaired(case: (String, Option<String>)) {
    let (rejection, applied) = case;
    assert_eq!(applied.as_deref(), Some("accepted"), "{rejection}");
}

/// The repair, where it is offered, is accepted as carried out.
#[track_caller]
fn never_wrong(case: (String, Option<String>)) {
    let (rejection, applied) = case;
    assert!(
        applied
            .as_deref()
            .is_none_or(|verdict| verdict == "accepted"),
        "{applied:?}\nafter\n{rejection}"
    );
}

const CALL: &str = "  need(v: v, n: n);\n";
const SIGNATURE: &str = "v: &[u64], n: u64) -> result: unit pure";

fn sum_callee() -> String {
    need("u64", &doubled(8, "n + n", "+"), "d7")
}

/// The control of the cases below: the offer, read and applied this way, is
/// accepted.
#[test]
fn a_restated_sum_chain_is_accepted() {
    repaired(restate(&sum_callee(), SIGNATURE, &[], CALL));
}

/// The measure of a reference parameter, named by a definition.
#[test]
fn a_chain_over_a_measure_is_offered_restated() {
    let defines = format!("  define size = v^.len;\n{}", doubled(8, "size + n", "+"));
    repaired(restate(&need("u64", &defines, "d7"), SIGNATURE, &[], CALL));
}

/// The control of the case below: a literal argument of a signed type.
#[test]
fn a_chain_over_a_signed_literal_argument_is_offered_restated() {
    let callee = need("i64", &doubled(8, "n + n", "+"), "d7");
    repaired(restate(
        &callee,
        "v: &[i64]) -> result: unit pure",
        &[],
        "  need(v: v, n: 1_i64);\n",
    ));
}

/// [FORM-5] a negative literal is a literal argument as `1_i64` is.
#[test]
fn a_chain_over_a_negative_literal_argument_is_offered_restated() {
    let callee = need("i64", &doubled(8, "n + n", "+"), "d7");
    repaired(restate(
        &callee,
        "v: &[i64]) -> result: unit pure",
        &[],
        "  need(v: v, n: -1_i64);\n",
    ));
}

/// An argument borrowed from the caller's own unchanged owned parameter.
#[test]
fn a_chain_over_a_borrowed_owned_parameter_is_offered_restated() {
    let callee = format!(
        "fn need(v: &Array<u64, 4>, n: u64) -> out: unit pure contract {{\n{}  requires forall small(k in 0_u64..4_u64): v^[k] < d7;\n}} {{\n  return unit;\n}}\n\n",
        doubled(8, "n + n", "+")
    );
    repaired(restate(
        &callee,
        "a: Array<u64, 4>, n: u64) -> result: unit pure",
        &[],
        "  need(v: &a, n: n);\n",
    ));
}

/// [TYPE-6] the caller's own definition that none of its clauses names.
#[test]
fn a_restatement_does_not_redeclare_a_definition_no_clause_names() {
    never_wrong(restate(
        &sum_callee(),
        SIGNATURE,
        &["define d3 = n + 1_u64;", "requires n <= 9_u64;"],
        CALL,
    ));
}

/// The control of the two cases above: the caller's own definition that a
/// clause of it does name.
#[test]
fn a_restatement_does_not_redeclare_a_definition_a_clause_names() {
    never_wrong(restate(
        &sum_callee(),
        SIGNATURE,
        &["define d3 = n + 1_u64;", "requires n <= d3;"],
        CALL,
    ));
}

/// A body binding may take the spelling of a definition, which is not visible
/// in the body, or of the clause's name or bound variable: none redeclares
/// another [TYPE-6], so the restatement is still offered.
#[test]
fn a_restatement_beside_a_body_binding_of_the_same_name_is_accepted() {
    let body = format!("  let d3 = 1_u64;\n  let small = d3;\n  let k = small;\n{CALL}");
    repaired(restate(&sum_callee(), SIGNATURE, &[], &body));
}

/// A definition of 1,000 bytes written out is written and one of 1,001 is
/// named, the bound the decision `unwritable-values-are-described-in-words`
/// gives.
#[test]
fn a_definition_is_written_out_up_to_a_thousand_bytes() {
    let instance = |first: usize, second: usize| {
        let (one, other) = ("a".repeat(first), "b".repeat(second));
        let callee =
            need("u64", "  define d0 = n + m;\n", "d0").replace("n: u64)", "n: u64, m: u64)");
        let rejection = said(&format!(
            "{callee}fn relay(v: &[u64], {one}: u64, {other}: u64) -> result: unit pure contract {{\n  {NAMES_V}\n}} {{\n  need(v: v, n: {one}, m: {other});\n  return unit;\n}}\n\n{MAIN}"
        ));
        (
            rejection.clone(),
            format!("v^[k] < ({one} + {other})"),
            rejection.contains("the value d0 that the callee's"),
        )
    };
    let (rejection, written, named) = instance(498, 499);
    assert!(rejection.contains(&written) && !named, "{rejection}");
    let (rejection, written, named) = instance(499, 499);
    assert!(!rejection.contains(&written) && named, "{rejection}");
}

/// The restated clause beside a loop of the caller whose invariant has the
/// clause's name.
#[test]
fn a_restatement_beside_a_loop_invariant_of_the_clauses_name_is_accepted() {
    let body = format!(
        "  for (\n    i in 0_u64..v^.len,\n    invariant forall small(k in 0_u64..i): v^[k] <= v^[k]\n  ) {{\n    let got = v^[i];\n  }}\n{CALL}"
    );
    never_wrong(restate(
        &sum_callee(),
        "v: &[u64], n: u64) -> result: unit reads(v)",
        &[],
        &body,
    ));
}

/// [REL-3] the restated clause beside a local invariant of the caller that has
/// the clause's name.
#[test]
fn a_restatement_beside_a_local_invariant_of_the_clauses_name_is_never_wrong() {
    let body = format!("  invariant small: n <= n;\n{CALL}");
    never_wrong(restate(&sum_callee(), SIGNATURE, &[], &body));
}

/// [TYPE-6] a const generic is a value name, so a definition restated under it
/// redeclares it.
#[test]
fn a_restatement_does_not_redeclare_a_const_generic() {
    never_wrong(restate(
        &sum_callee(),
        "<const d3: u64>(v: &[u64], n: u64) -> result: unit pure",
        &[],
        CALL,
    ));
}

/// [REL-3] a route's binder differs from every definition.
#[test]
fn a_restatement_does_not_redeclare_a_route_binder() {
    never_wrong(restate(
        &sum_callee(),
        "v: &[u64], n: u64) -> result: Option<u64> pure",
        &["ensures when Some(value: d3): d3 < 4_u64;"],
        &format!("{CALL}  if n < 1_u64 {{\n    return Some<u64>(value: 0_u64);\n  }}\n"),
    ));
}

/// [TYPE-6] a function-kind parameter is a callable and a definition a value,
/// so they do not compete and the restatement is offered.
#[test]
fn a_restatement_beside_a_function_parameter_of_a_definitions_name_is_accepted() {
    let signature = "<fn d3() -> out: u64 pure>(v: &[u64], n: u64) -> result: unit pure";
    repaired(restate(&sum_callee(), signature, &[], CALL));
}

/// A callee of another module, whose definitions have the names `d0` to `d7`,
/// called by `callee` from a file that begins with `header`, beside another
/// file of the caller's module holding `sibling`.
#[track_caller]
fn across_modules(header: &str, sibling: Option<&str>, callee: &str) -> (String, Option<String>) {
    let graph = crate::form_module_graph(
        SourceInput::new(
            "modules.wfg",
            b"pkg::lib: [];\npkg: [pkg::lib, std::process];\n\nentry app = pkg::main;\n",
        ),
        CompilerLimits::default(),
    )
    .expect("the graph forms");
    let interface = need("u64", &doubled(8, "n + n", "+"), "d7")
        .replace("fn need", "public fn need")
        .replace(
            "{\n  return unit;\n}\n\n",
            "doc \"Requires every element below a sum.\";\n",
        );
    let implementation = format!(
        "{}\n",
        need("u64", &doubled(8, "n + n", "+"), "d7").trim_end()
    );
    let verdict = |contract: &[String]| {
        let main = format!(
            "{header}{}{MAIN}",
            relay(SIGNATURE, contract, &format!("  {callee}(v: v, n: n);\n"))
        );
        let mut records: Vec<(&str, &[u8])> = vec![
            ("lib/module.wfm", interface.as_bytes()),
            ("lib/need.wf", implementation.as_bytes()),
            ("module.wfm", super::ROOT_INTERFACE),
            ("main.wf", main.as_bytes()),
        ];
        records.extend(sibling.map(|text| ("other.wf", text.as_bytes())));
        let inputs = super::module_inputs(&graph, &records);
        crate::driver::check_module_program(&graph, &inputs, CompilerLimits::default())
            .map_or_else(|failure| failure.to_string(), |()| "accepted".to_owned())
    };
    let rejection = verdict(&[]);
    assert!(
        rejection.contains("REL-6"),
        "the call owes the requirement: {rejection}"
    );
    (
        rejection.clone(),
        offered(&rejection).map(|declarations| verdict(&declarations)),
    )
}

/// [TYPE-6] a named constant of the caller's module is visible in the caller's
/// contract and not in another module's.
#[test]
fn a_restatement_does_not_redeclare_a_constant_of_the_callers_module() {
    never_wrong(across_modules(
        "const d3: u64 = 1_u64;\n\n",
        None,
        "pkg::lib::need",
    ));
}

/// A constant is visible in every file of its module, not only in the one that
/// declares it.
#[test]
fn a_restatement_does_not_redeclare_a_constant_of_another_file_of_the_module() {
    never_wrong(across_modules(
        "",
        Some("const d3: u64 = 1_u64;\n"),
        "pkg::lib::need",
    ));
}

/// [MOD-4, TYPE-6] so is a file's alias of a module.
#[test]
fn a_restatement_does_not_redeclare_an_alias_of_the_callers_file() {
    never_wrong(across_modules("alias d3 = pkg::lib;\n\n", None, "d3::need"));
}

/// [MOD-4] an alias is visible in its own file alone.
#[test]
fn a_restatement_beside_another_files_alias_of_a_definitions_name_is_accepted() {
    repaired(across_modules(
        "",
        Some("alias d3 = pkg::lib;\n"),
        "pkg::lib::need",
    ));
}

/// [MOD-4, TYPE-6] an alias of a function is a callable, as its target is.
#[test]
fn a_restatement_beside_an_alias_of_a_function_of_a_definitions_name_is_accepted() {
    repaired(across_modules("alias d3 = pkg::lib::need;\n\n", None, "d3"));
}

/// The call of `need` from the public `relay` of `need`'s own module, whose
/// body is `body`, and the verdict with the offered declarations in the
/// contract of both of its records [MOD-7].
#[track_caller]
fn public_caller(row: &str, body: &str) -> (String, Option<String>) {
    let graph = crate::form_module_graph(
        SourceInput::new(
            "modules.wfg",
            b"pkg::lib: [];\npkg: [pkg::lib, std::process];\n\nentry app = pkg::main;\n",
        ),
        CompilerLimits::default(),
    )
    .expect("the graph forms");
    let callee = need("u64", &doubled(8, "n + n", "+"), "d7");
    let declared = callee.replace("fn need", "public fn need").replace(
        "{\n  return unit;\n}\n\n",
        "doc \"Requires every element below a sum.\";\n",
    );
    let verdict = |contract: &[String]| {
        let block = naming_v(contract);
        let head = format!("fn relay(v: &[u64], n: u64) -> result: unit {row}{block}");
        let interface = format!("{declared}\npublic {head} doc \"Forwards to need.\";\n");
        let implementation = format!("{callee}{head} {{\n{body}  return unit;\n}}\n");
        let records: Vec<(&str, &[u8])> = vec![
            ("lib/module.wfm", interface.as_bytes()),
            ("lib/need.wf", implementation.as_bytes()),
            ("module.wfm", super::ROOT_INTERFACE),
            ("main.wf", MAIN.as_bytes()),
        ];
        let inputs = super::module_inputs(&graph, &records);
        crate::driver::check_module_program(&graph, &inputs, CompilerLimits::default())
            .map_or_else(|failure| failure.to_string(), |()| "accepted".to_owned())
    };
    let rejection = verdict(&[]);
    assert!(
        rejection.contains("REL-6"),
        "the call owes the requirement: {rejection}"
    );
    (
        rejection.clone(),
        offered(&rejection).map(|declarations| verdict(&declarations)),
    )
}

/// The control of the case below: a public caller is offered the restatement,
/// and it is accepted in both records.
#[test]
fn a_restatement_in_a_public_caller_is_accepted() {
    repaired(public_caller("pure", CALL));
}

/// [REL-3] the invariants of a public caller's body are declared in its
/// implementation record, not in its interface record.
#[test]
fn a_restatement_in_a_public_caller_does_not_redeclare_a_loop_invariant() {
    never_wrong(public_caller(
        "reads(v)",
        &format!(
            "  for (\n    i in 0_u64..v^.len,\n    invariant forall small(k in 0_u64..i): v^[k] <= v^[k]\n  ) {{\n    let got = v^[i];\n  }}\n{CALL}"
        ),
    ));
}

/// The call of `need` from a caller returning a `u64` under the name `name`,
/// whose generic list is `generics` and whose contract holds `ensures`.
#[track_caller]
fn integer_result(name: &str, generics: &str, ensures: &[&str]) -> (String, Option<String>) {
    let callee = sum_callee();
    let source = |declarations: &[String]| {
        let own = ensures.iter().map(|line| (*line).to_owned());
        let contract = declarations.iter().cloned().chain(own).collect::<Vec<_>>();
        let block = naming_v(&contract);
        format!(
            "{callee}fn relay{generics}(v: &[u64], n: u64) -> {name}: u64 pure{block} {{\n{CALL}  return 0_u64;\n}}\n\n{MAIN}"
        )
    };
    let rejection = said(&source(&[]));
    assert!(
        rejection.contains("REL-6"),
        "the call owes the requirement: {rejection}"
    );
    (
        rejection.clone(),
        offered(&rejection).map(|declarations| said(&source(&declarations))),
    )
}

const PARAMETER_WITH_CONTRACT: &str =
    "<fn f(x: u64) -> out: u64 pure contract {\n  requires x < 4_u64;\n}>";

/// [REL-3] a result's name differs from every definition of its function,
/// whatever the function ensures, so no such definition is offered.
#[track_caller]
fn withheld(case: (String, Option<String>)) {
    let (rejection, applied) = case;
    assert_eq!(applied, None, "{rejection}");
}

#[test]
fn a_restatement_does_not_redeclare_a_result_binder() {
    withheld(integer_result("d3", "", &[]));
}

/// The same where a function parameter's own contract stands before the
/// caller's result in the declaration.
#[test]
fn a_restatement_does_not_redeclare_a_result_binder_after_a_parameters_contract() {
    withheld(integer_result("d3", PARAMETER_WITH_CONTRACT, &[]));
}

/// The same beside routed clauses, which cannot name the result.
#[test]
fn a_restatement_does_not_redeclare_a_result_binder_beside_a_routed_clause() {
    withheld(restate(
        &sum_callee(),
        "v: &[u64], n: u64) -> d3: Option<u64> pure",
        &["ensures when Some(value: w): w < 4_u64;"],
        &format!("{CALL}  if n < 1_u64 {{\n    return Some<u64>(value: 0_u64);\n  }}\n"),
    ));
}

/// The call of another module's `need` from a public `relay` whose interface
/// record begins with `header`, with the offered declarations in the contract
/// of both of the caller's records [MOD-7]. `generics` are `relay`'s generic
/// lists in that record and in its definition.
#[track_caller]
fn public_caller_elsewhere(header: &str, generics: [&str; 2]) -> (String, Option<String>) {
    public_caller_of(
        header,
        generics,
        [("result: unit", ""); 2],
        "  return unit;\n",
    )
}

/// [`public_caller_elsewhere`], where `signatures` are the result and the
/// `ensures` clauses the two records write, and `end` ends `relay`'s body.
#[track_caller]
fn public_caller_of(
    header: &str,
    generics: [&str; 2],
    signatures: [(&str, &str); 2],
    end: &str,
) -> (String, Option<String>) {
    let graph = crate::form_module_graph(
        SourceInput::new(
            "modules.wfg",
            b"pkg::lib: [];\npkg::mid: [pkg::lib, std::process];\npkg: [pkg::lib, pkg::mid, std::process];\n\nentry app = pkg::main;\n",
        ),
        CompilerLimits::default(),
    )
    .expect("the graph forms");
    let callee = need("u64", &doubled(8, "n + n", "+"), "d7");
    let declared = callee.replace("fn need", "public fn need").replace(
        "{\n  return unit;\n}\n\n",
        "doc \"Requires every element below a sum.\";\n",
    );
    let body = format!("{}\n", callee.trim_end());
    let verdict = |contract: &[String]| {
        let head = |list: &str, (result, ensures): (&str, &str)| {
            let own = (!ensures.is_empty()).then(|| ensures.to_owned());
            let lines = contract.iter().cloned().chain(own).collect::<Vec<_>>();
            let block = naming_v(&lines);
            format!("fn relay{list}(v: &[u64], n: u64) -> {result} pure{block}")
        };
        let [declares, defines] = generics;
        let [declared_as, defined_as] = signatures;
        let interface = format!(
            "{header}public {} doc \"Forwards to need.\";\n",
            head(declares, declared_as)
        );
        let implementation = format!(
            "{} {{\n  pkg::lib::need(v: v, n: n);\n{end}}}\n",
            head(defines, defined_as)
        );
        let records: Vec<(&str, &[u8])> = vec![
            ("lib/module.wfm", declared.as_bytes()),
            ("lib/need.wf", body.as_bytes()),
            ("mid/module.wfm", interface.as_bytes()),
            ("mid/relay.wf", implementation.as_bytes()),
            ("module.wfm", super::ROOT_INTERFACE),
            ("main.wf", MAIN.as_bytes()),
        ];
        let inputs = super::module_inputs(&graph, &records);
        crate::driver::check_module_program(&graph, &inputs, CompilerLimits::default())
            .map_or_else(|failure| failure.to_string(), |()| "accepted".to_owned())
    };
    let rejection = verdict(&[]);
    assert!(
        rejection.contains("REL-6"),
        "the call owes the requirement: {rejection}"
    );
    (
        rejection.clone(),
        offered(&rejection).map(|declarations| verdict(&declarations)),
    )
}

/// The control of the case below.
#[test]
fn a_restatement_in_a_public_caller_of_another_module_is_accepted() {
    repaired(public_caller_elsewhere("", ["", ""]));
}

/// [MOD-4, TYPE-6] a public caller's contract stands in its interface record
/// too, where that record's aliases are visible.
#[test]
fn a_restatement_in_a_public_caller_does_not_redeclare_an_alias_of_its_interface() {
    never_wrong(public_caller_elsewhere(
        "alias d3 = std::process;\n\n",
        ["", ""],
    ));
}

/// [MOD-7] the two records may name a generic differently.
#[test]
fn a_restatement_in_a_public_caller_does_not_redeclare_a_generic_of_its_interface() {
    never_wrong(public_caller_elsewhere(
        "",
        ["<const d3: u64>", "<const size: u64>"],
    ));
}

/// [TYPE-6] a variable a `requires` binds is in no scope with a result's name
/// or a route's binder, so it may have either.
#[test]
fn a_restatement_binding_a_variable_of_a_results_name_is_accepted() {
    repaired(integer_result("k", "", &["ensures k == 0_u64;"]));
}

#[test]
fn a_restatement_binding_a_variable_of_a_route_binders_name_is_accepted() {
    repaired(restate(
        &sum_callee(),
        "v: &[u64], n: u64) -> result: Option<u64> pure",
        &["ensures when Some(value: k): k < 4_u64;"],
        &format!("{CALL}  if n < 1_u64 {{\n    return Some<u64>(value: 0_u64);\n  }}\n"),
    ));
}

/// [REL-3] a route's binder in the interface record differs from every
/// definition too.
#[test]
fn a_restatement_in_a_public_caller_does_not_redeclare_a_route_binder_of_its_interface() {
    let returns =
        "  if n < 1_u64 {\n    return Some<u64>(value: 0_u64);\n  }\n  return None<u64>();\n";
    never_wrong(public_caller_of(
        "",
        ["", ""],
        [
            (
                "result: Option<u64>",
                "ensures when Some(value: d3): d3 < 4_u64;",
            ),
            (
                "result: Option<u64>",
                "ensures when Some(value: w): w < 4_u64;",
            ),
        ],
        returns,
    ));
}

/// [TYPE-6] a `doc` text declares no name.
#[test]
fn a_restatement_beside_a_doc_that_names_a_definition_is_offered() {
    repaired(restate(
        &sum_callee(),
        SIGNATURE,
        &[],
        &format!("  doc \"Callers define d3, and the invariant small holds.\";\n{CALL}"),
    ));
}

/// A caller of a sum bound that assigns, by `write`, a part of its by-value
/// parameter `s` that `argument` does not read: the requirement offered names
/// the unchanged part and is accepted [REL-6].
#[track_caller]
fn required_beside_a_written_part(parameter: &str, write: &str, argument: &str) {
    let callee = "struct Limits {\n  run: Slots<u8, 8>;\n  other: u64;\n}\n\nfn need(v: &[u64], n: u64) -> out: unit pure contract {\n  requires forall small(k in 0_u64..v^.len): v^[k] < n;\n} {\n  return unit;\n}\n\n";
    let body = format!("  {write}\n  need(v: v, n: {argument});\n");
    let signature = format!("{parameter}, v: &[u64]) -> result: unit pure");
    let rejection = said(&format!("{callee}{}{MAIN}", relay(&signature, &[], &body)));
    let written = format!("requires forall small(k in 0_u64..v^.len): v^[k] < {argument};");
    assert!(
        rejection.contains(&format!("add `{written}` to the function")),
        "{rejection}"
    );
    let applied = relay(&signature, &[written], &body);
    assert_eq!(
        said(&format!("{callee}{applied}{MAIN}")),
        "accepted",
        "{rejection}"
    );
}

#[test]
fn a_requirement_over_a_measure_beside_an_assigned_field_is_offered() {
    required_beside_a_written_part("s: Limits", "set s.other = 1_u64;", "s.run.len");
}

#[test]
fn a_requirement_over_an_element_beside_an_assigned_element_is_offered() {
    required_beside_a_written_part("a: Array<u64, 4>", "set a[1_u64] = 7_u64;", "a[0_u64]");
}

/// A field the requirement would name has since been assigned: the value
/// passed is another parameter's at entry, and the field's own is not.
#[test]
fn a_requirement_naming_an_assigned_field_is_not_offered() {
    let callee = "struct Limits {\n  run: Slots<u8, 8>;\n  other: u64;\n}\n\nfn need(v: &[u64], n: u64) -> out: unit pure contract {\n  requires forall small(k in 0_u64..v^.len): v^[k] < n;\n} {\n  return unit;\n}\n\n";
    let body = "  set s.run = move w;\n  need(v: v, n: s.run.len);\n";
    let signature = "s: Limits, w: Slots<u8, 8>, v: &[u64]) -> result: unit pure";
    let rejection = said(&format!("{callee}{}{MAIN}", relay(signature, &[], body)));
    assert!(rejection.contains("REL-6"), "{rejection}");
    assert!(
        !rejection.contains("v^[k] < s.run.len;` to the function"),
        "{rejection}"
    );
}

/// [REL-1] a field of a struct is no range term, so no clause or invariant
/// naming the one passed is offered, written out or restated.
#[test]
fn a_field_passed_is_offered_in_no_clause() {
    let short = "fn need(v: &[u64], n: u64) -> out: unit pure contract {\n  requires forall small(k in 0_u64..v^.len): v^[k] < n;\n} {\n  return unit;\n}\n\n".to_owned();
    let limits = "struct Limits {\n  limit: u64;\n  other: u64;\n}\n\n";
    for callee in [short, sum_callee()] {
        let body = "  need(v: v, n: s.limit);\n";
        let signature = "s: Limits, v: &[u64]) -> result: unit pure";
        let rejection = said(&format!(
            "{limits}{callee}{}{MAIN}",
            relay(signature, &[], body)
        ));
        assert!(rejection.contains("REL-6"), "{rejection}");
        assert!(!rejection.contains("add `requires"), "{rejection}");
        assert!(offered(&rejection).is_none(), "{rejection}");
        assert!(!rejection.contains("counted loop"), "{rejection}");
    }
}

/// [TYPE-6] a variable the caller's own `requires` binds is a lexical name
/// that a definition restated before it would be live around.
#[test]
fn a_restatement_does_not_redeclare_a_variable_the_callers_requirement_binds() {
    never_wrong(restate(
        &sum_callee(),
        SIGNATURE,
        &["requires forall mine(d3 in 0_u64..v^.len): v^[d3] <= v^[d3];"],
        CALL,
    ));
}

/// The control of the case above: a definition is not visible in the body
/// [REL-3], so a variable a loop invariant binds may have its name.
#[test]
fn a_restatement_beside_a_loop_variable_of_a_definitions_name_is_accepted() {
    let body = format!(
        "  for (\n    i in 0_u64..v^.len,\n    invariant forall seen(d3 in 0_u64..i): v^[d3] <= v^[d3]\n  ) {{\n    let got = v^[i];\n  }}\n{CALL}"
    );
    repaired(restate(
        &sum_callee(),
        "v: &[u64], n: u64) -> result: unit reads(v)",
        &[],
        &body,
    ));
}

/// [REL-6] the element passed has been assigned, so a requirement over the one
/// held at entry would not give the call what it owes: any requirement offered
/// is accepted as written.
#[test]
fn a_requirement_over_an_assigned_element_passed_is_never_wrong() {
    let callee = "fn need(v: &[u64], n: u64) -> out: unit pure contract {\n  requires forall small(k in 0_u64..v^.len): v^[k] < n;\n} {\n  return unit;\n}\n\n";
    let body = "  set a[0_u64] = 0_u64;\n  need(v: v, n: a[0_u64]);\n";
    let signature = "a: Array<u64, 4>, v: &[u64]) -> result: unit pure";
    let rejection = said(&format!("{callee}{}{MAIN}", relay(signature, &[], body)));
    assert!(rejection.contains("REL-6"), "{rejection}");
    let written = rejection
        .split_once("add `requires ")
        .and_then(|(_, rest)| rest.split_once('`'))
        .map(|(clause, _)| format!("requires {clause}"));
    if let Some(written) = written {
        let applied = relay(signature, &[written], body);
        assert_eq!(
            said(&format!("{callee}{applied}{MAIN}")),
            "accepted",
            "{rejection}"
        );
    }
}

/// [TYPE-6] the same where the caller's `ensures` binds the variable, which
/// stands after the restated definitions too.
#[test]
fn a_restatement_does_not_redeclare_a_variable_the_callers_postcondition_binds() {
    never_wrong(integer_result(
        "out",
        "",
        &["ensures forall mine(d3 in 0_u64..v^.len): v^[d3] <= v^[d3];"],
    ));
}
