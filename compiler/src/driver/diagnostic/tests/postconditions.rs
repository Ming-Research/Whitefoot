use super::{DiagnosticFormat, assert_no_internal_identity, stop};

const MAIN: &str = "\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";

/// The rejection of `source`, whose postcondition is not derived where `atom`
/// is what a value it returns has to satisfy.
fn assert_atom(source: &str, atom: &str) -> crate::CompilationFailure {
    let failure = stop("clause.wf", source.as_bytes());
    let text = failure.to_string();
    assert!(
        text.contains("error[REL-6]: UndischargedRelation\n"),
        "{text}"
    );
    assert!(text.contains("\n  place: Postcondition\n"), "{text}");
    assert!(text.contains(&format!("\n  atom: {atom}\n")), "{text}");
    let json = failure.render(DiagnosticFormat::Json);
    assert!(json.contains(&format!("\"atom\":\"{atom}\"")), "{json}");
    assert_no_internal_identity(&text);
    failure
}

#[test]
fn a_failed_clause_is_quoted_beside_the_normalized_relation() {
    let source = format!(
        "fn small() -> result: u64 pure contract {{\n  ensures result < 10_u64;\n}} {{\n  return 20_u64;\n}}\n{MAIN}"
    );
    let failure = assert_atom(&source, "20_u64 <= 9_u64");
    let clause = "\n  clause: clause.wf:2:3 \"ensures result < 10_u64;\"\n";
    assert!(failure.to_string().contains(clause), "{failure}");
}

#[test]
fn a_clause_over_a_definition_is_stated_of_the_returned_value() {
    let source = format!(
        "fn larger(value: u64) -> result: u64 pure contract {{\n  define limit = 2_u64 + 3_u64;\n  ensures limit > result + 1_u64;\n}} {{\n  return value;\n}}\n{MAIN}"
    );
    assert_atom(&source, "value <= 3_u64");
}

#[test]
fn a_generic_clause_and_return_state_the_integers_of_the_parameter_s_identities() {
    let source = "fn zero<T: Int>() -> result: T pure contract {\n  ensures result == 0_T;\n} {\n  return 1_T;\n}\n\nfn main() -> status: std::process::ExitStatus pure {\n  let value = zero::<u64>();\n  return std::process::exit_status(code: 0_u8);\n}\n";
    // The return names the template parameter. The folded zero has no
    // parameter left and REL-2 allows a different integer type on each side.
    let failure = assert_atom(source, "1_T == 0_u64");
    assert!(!failure.to_string().contains("requested_at"), "{failure}");
}

#[test]
fn a_generic_clause_states_its_identities_whatever_the_parameter_is_called() {
    let source = "fn zero<Num: Int>() -> result: Num pure contract {\n  ensures result == 0_Num;\n} {\n  return 1_Num;\n}\n\nfn main() -> status: std::process::ExitStatus pure {\n  let value = zero::<u64>();\n  return std::process::exit_status(code: 0_u8);\n}\n";
    // The template is judged first, and is no instance a call asks for.
    let failure = assert_atom(source, "1_Num == 0_u64");
    assert!(!failure.to_string().contains("requested_at"), "{failure}");
}

#[test]
fn a_routed_clause_substitutes_the_selected_constructor_field() {
    let source = format!(
        "enum Choice {{\n  Number(value: u64);\n  Empty();\n}}\n\nfn small() -> result: Choice pure contract {{\n  ensures when result is Number(value: payload): payload < 10_u64;\n}} {{\n  return Choice::Number(value: 20_u64);\n}}\n{MAIN}"
    );
    assert_atom(&source, "20_u64 <= 9_u64");
}

#[test]
fn a_forwarded_route_describes_the_returned_value_s_selected_field() {
    let source = format!(
        "enum Choice {{\n  Number(value: u64);\n  Empty();\n}}\n\nfn small(value: Choice) -> result: Choice pure contract {{\n  ensures when result is Number(value: payload): payload < 10_u64;\n}} {{\n  return value;\n}}\n{MAIN}"
    );
    assert_atom(&source, "‹a part of what value held at entry› <= 9_u64");
}

#[test]
fn a_clause_over_characters_is_stated_of_their_values() {
    let source = format!(
        "enum Letter {{\n  Value(byte: u8);\n}}\n\nfn letter() -> result: Letter pure contract {{\n  define limit = 'a'_u8;\n  ensures when Value(byte: payload): payload < limit;\n}} {{\n  return Letter::Value(byte: 'z'_u8);\n}}\n{MAIN}"
    );
    assert_atom(&source, "122_u8 <= 96_u8");
}

#[test]
fn a_result_measure_of_a_fixed_extent_is_its_number() {
    let source = format!(
        "struct Packet {{\n  bytes: Array<u8, 2>;\n}}\n\nfn small(packet: Packet, limit: u64) -> result: Packet pure contract {{\n  ensures result.bytes.len < limit;\n}} {{\n  return packet;\n}}\n{MAIN}"
    );
    assert_atom(&source, "2_u64 < limit");
}

#[test]
fn a_clause_substitutes_each_named_result_ordinal() {
    let source = format!(
        "fn pair() -> (first: u8, second: u8) pure contract {{\n  ensures first < second;\n}} {{\n  return 'z'_u8, 'a'_u8;\n}}\n{MAIN}"
    );
    assert_atom(&source, "122_u8 < 97_u8");
}

#[test]
fn a_propagated_error_clause_describes_the_error() {
    let source = include_str!(
        "../../../../../tests/conformance/cases/fn9-neg-written-err-propagated-route.wf"
    );
    assert_atom(source, "‹a part of a value the program computes› <= 6_u64");
}

#[test]
fn a_consumed_result_measure_of_a_fixed_extent_is_its_number() {
    let source = format!(
        "fn small(packet: Box<Array<u8, 2>>, limit: u64) -> result: Box<Array<u8, 2>> pure contract {{\n  ensures result.inner.len < limit;\n}} {{\n  return move packet;\n}}\n{MAIN}"
    );
    assert_atom(&source, "2_u64 < limit");
}

#[test]
fn a_clause_no_returned_value_satisfies_says_so() {
    let source = include_str!(
        "../../../../../tests/conformance/cases/fn9-neg-enum-halo-return-out-of-bounds.wf"
    );
    assert_atom(source, "‹a relation that never holds›");
}
