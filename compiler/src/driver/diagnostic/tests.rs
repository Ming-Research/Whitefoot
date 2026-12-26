//! The rendered record, pinned byte for byte for one representative of each
//! family a writer meets, in both formats.
//!
//! The per-rule sentences are pinned by `driver::pinned_sentences`; these
//! pin the shape around them: the summary line, the marked source line,
//! related positions, escaping, and the complete JSON object.

use super::{DiagnosticFormat, Value, render_driver_failure, render_driver_note, write_text};
use crate::{CompilationFailure, CompilerLimits, SourceInput, check};

mod match_sites;
mod postconditions;

/// The failure one source-only compilation must stop with.
fn stop(name: &str, source: &[u8]) -> CompilationFailure {
    check(&[SourceInput::new(name, source)], CompilerLimits::default())
        .expect_err("this fixture exists to be rejected")
}

/// No record a writer is shown names a compiler-internal identity.
fn assert_no_internal_identity(rendered: &str) {
    for identity in ["SourceId", "NodePath", "ByteOffset", "SyntaxCoordinate"] {
        assert!(!rendered.contains(identity), "{identity} in {rendered}");
    }
}

/// A string-list reader uses quoted items, not comma splitting: the source
/// text decoder reads each item and leaves its following delimiter intact.
fn read_string_list(rendered: &str) -> Vec<String> {
    let mut rest = rendered.strip_prefix('[').expect("a list opens with a bracket");
    let mut items = Vec::new();
    while rest != "]" {
        let quoted = crate::syntax::text::quoted_text(
            rest.as_bytes(),
            crate::syntax::text::STRING_QUOTE,
        )
        .expect("every string item is quoted and escaped");
        items.push(
            quoted
                .items
                .iter()
                .map(|item| item.scalar().expect("a string contains Unicode scalars"))
                .collect(),
        );
        rest = &rest[quoted.suffix_start..];
        if rest != "]" {
            rest = rest.strip_prefix(", ").expect("items have a delimiter");
            assert_ne!(rest, "]", "a list has no trailing delimiter");
        }
    }
    items
}

#[test]
fn string_list_items_round_trip_delimiters_and_escapes() {
    let items = [
        "writes(stats.count), reads(stats.total)",
        "quoted \"name\"\\path\n\t\r\u{e9}",
        "",
    ];
    let value = Value::List(
        items
            .iter()
            .map(|item| Value::Text((*item).to_owned()))
            .collect(),
    );
    let mut rendered = String::new();
    write_text(&mut rendered, &value);
    assert_eq!(
        rendered,
        r#"["writes(stats.count), reads(stats.total)", "quoted \"name\"\\path\n\t\r\u{e9}", ""]"#
    );
    assert_eq!(read_string_list(&rendered), items);
}

#[test]
fn quoting_string_list_items_preserves_other_value_shapes() {
    let value = Value::List(vec![
        Value::Text("IDENT".to_owned()),
        Value::Exact(b"pkg".to_vec()),
        Value::Number(3),
        Value::Fields(vec![("name", Value::Text("bare".to_owned()))]),
        Value::Variant("Premise", vec![("use_index", Value::Number(0))]),
        Value::List(vec![Value::Text("nested".to_owned())]),
    ]);
    let mut rendered = String::new();
    write_text(&mut rendered, &value);
    assert_eq!(
        rendered,
        r#"["IDENT", "pkg", 3, {name: bare}, Premise {use_index: 0}, ["nested"]]"#
    );
    rendered.clear();
    write_text(&mut rendered, &Value::List(Vec::new()));
    assert_eq!(rendered, "[]");
    rendered.clear();
    write_text(&mut rendered, &Value::Text("unquoted prose".to_owned()));
    assert_eq!(rendered, "unquoted prose");
}

const BOUNDS: &[u8] =
    br#"fn drop_spaces(out: &[u8], src: &[u8]) -> kept: u64 reads(src), writes(out) contract {
  requires out^.len >= src^.len;
} {
  doc "Copies every byte of src that is not a space to the front of out.";
  let kept = 0_u64;
  let count = src^.len;
  for (at in 0_u64..count) {
    let byte = src^[at];
    if byte == 32_u8 {
    } else {
      set out^[kept] = byte;
      set kept = kept +wrap 1_u64;
    }
  }
  return kept;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;

/// `kept` is a local the loop writes, so the repair offers the proof and
/// guard routes rather than a requirement, and no call returns it, so no
/// callee's `ensures` either [DIAG-1].
const OP4_FIX: &str = "`kept < out^.len` is not proved here: when facts that reach the access imply it, prove it with an `invariant` whose `use` steps name them (a loop's header `invariant` for a value the loop computes); or guard the access with `if kept < out^.len` where skipping it is the intended behavior, adding to the effect row any read that condition makes which the row does not yet declare";

#[test]
fn an_undischarged_subscript_prints_its_residual_under_a_marked_line() {
    let failure = stop("bounds.wf", BOUNDS);
    let expected = format!(
        "bounds.wf:11:15: error[OP-4]: UndischargedBoundsObligation
  source:       set out^[kept] = byte;
  marker:               ^^^^^^
  residual: kept < out^.len
  disposition: Unproved
  mechanical_fix: {OP4_FIX}"
    );
    assert_eq!(failure.to_string(), expected);
    assert_no_internal_identity(&expected);
}

/// The text form is lean; JSON is complete, with the envelope the text
/// leaves in its summary line and the byte interval it omits.
#[test]
fn the_json_record_is_complete_on_one_line() {
    let failure = stop("bounds.wf", BOUNDS);
    let expected = format!(
        r#"{{"rule":"OP-4","kind":"UndischargedBoundsObligation","category":"Source","stage":"Semantics","at":{{"file":"bounds.wf","line":11,"column":15}},"bytes":{{"start":347,"end":353}},"source":"      set out^[kept] = byte;","detail":{{"residual":"kept < out^.len","disposition":"Unproved","mechanical_fix":"{OP4_FIX}"}}}}"#
    );
    let json = failure.render(DiagnosticFormat::Json);
    assert_eq!(json, expected);
    assert!(!json.contains('\n'));
    // One compiler executable renders one stop the same way every time.
    assert_eq!(
        stop("bounds.wf", BOUNDS).render(DiagnosticFormat::Json),
        json
    );
}

#[test]
fn propagation_payload_types_and_repair_are_rendered_in_both_formats() {
    let failure = stop(
        "propagation.wf",
        include_bytes!("../../../../tests/conformance/cases/err3-neg-error-type-mismatch.wf"),
    );
    let text = failure.to_string();
    let json = failure.render(DiagnosticFormat::Json);
    for (label, value) in [
        ("enclosing_return_type", "Result<i32, ErrB>"),
        ("operand_type", "Result<i32, ErrA>"),
    ] {
        assert!(text.contains(&format!("\n  {label}: {value}")), "{text}");
        assert!(json.contains(&format!("\"{label}\":\"{value}\"")), "{json}");
    }
    assert!(
        text.contains("\n  mechanical_fix: `propagate` needs"),
        "{text}"
    );
    assert!(
        json.contains("\"mechanical_fix\":\"`propagate` needs"),
        "{json}"
    );
    assert!(
        json.contains("\"kind\":\"InvalidPropagation\""),
        "{json}"
    );
    assert_no_internal_identity(&text);
    assert_no_internal_identity(&json);
}

#[test]
fn a_call_requirement_names_the_callee_clause_by_its_position_and_text() {
    let source =
        br#"fn drop_spaces(out: &[u8], src: &[u8]) -> kept: u64 reads(src), writes(out) contract {
  requires out^.len >= src^.len;
} {
  doc "Copies every byte of src that is not a space to the front of out.";
  let kept = 0_u64;
  let count = src^.len;
  for (
    at in 0_u64..count,
    invariant behind: kept <= at
  ) {
    let byte = src^[at];
    if byte == 32_u8 {
    } else {
      set out^[kept] = byte;
      set kept = kept + 1_u64;
    }
  }
  return kept;
}

fn main() -> status: std::process::ExitStatus pure {
  let text = array_filled::<u8, 6>(value: 32_u8);
  let buffer = array_filled::<u8, 5>(value: 0_u8);
  let kept = drop_spaces(out: &buffer[0_u64..5_u64], src: &text[0_u64..6_u64]);
  return std::process::exit_status(code: 0_u8);
}
"#;
    let failure = stop("caller.wf", source);
    let expected = format!(
        "caller.wf:24:14: error[FN-8]: UndischargedCallRequirement
  source:   let kept = drop_spaces(out: &buffer[0_u64..5_u64], src: &text[0_u64..6_u64]);
  marker:              {}
  concrete_callee: drop_spaces
  requires_clause: caller.wf:2:3 \"requires out^.len >= src^.len;\"
  instantiated_goal: buffer[0_u64..5_u64].len >= text[0_u64..6_u64].len
  disposition: Refuted
  mechanical_fix: `buffer[0_u64..5_u64].len >= text[0_u64..6_u64].len` is false for the values that reach this call, so no fact can establish it here: pass arguments that satisfy it, or change the statements or requirements that fix those values",
        "^".repeat(65)
    );
    assert_eq!(failure.to_string(), expected);
    assert_no_internal_identity(&expected);
    // The related position is an object with `at`, `bytes` and its own text.
    assert!(
        failure.render(DiagnosticFormat::Json).contains(
            r#""requires_clause":{"at":{"file":"caller.wf","line":2,"column":3},"bytes":{"start":89,"end":119},"text":"requires out^.len >= src^.len;"}"#
        ),
        "{}",
        failure.render(DiagnosticFormat::Json)
    );
}

/// A requirement of a supplied declaration is quoted from the record that
/// declares it: a PRE-1 record under a name no writer will try to open as a
/// file, and a host module's function from the standard library record
/// [PRE-2, MOD-10] that states it.
#[test]
fn a_supplied_requirement_is_quoted_from_its_declaring_record() {
    let prelude = br#"fn fill() -> result: u64 pure {
  let slots = slots_new::<u64, 0>();
  place_back(window: &slots, value: 1_u64);
  return slots.len;
}
"#;
    let detail = stop("fill.wf", prelude).detail();
    assert!(
        detail.contains(
            "requires_clause: <prelude>/place_back.wf:2:3 \"requires window^.len < window^.cap;\"\n"
        ),
        "{detail}"
    );
    let host = br#"fn walk(factory: &std::io::HandleFactory, root: &std::fs::DirectoryRead, name: &[u8]) -> result: u8 reads(root), reads(name), writes(factory) waits {
  match std::fs::open_file(factory: factory, root: root, name: name, start: 0_u64, end: 1_u64) {
    Ok(value: handle) => {
      std::fs::close_read(factory: factory, file: move handle);
    }
    Err(error: problem) => {
    }
  }
  return 0_u8;
}
"#;
    let detail = stop("walk.wf", host).detail();
    assert!(
        detail.contains("requires_clause: std/fs/module.wfm:99:3 \"requires end <= name^.len;\"\n"),
        "{detail}"
    );
}

/// Each node an FN-9 payload names prints its own text: the clause and the
/// selector, not the header line they sit on.
#[test]
fn a_postcondition_names_its_clause_and_selector_by_their_own_text() {
    let source = br#"fn unproved(value: i32, choose: Bool) -> result: i32 pure contract {
  ensures result == value;
} {
  if choose {
    return 0_i32;
  } else {
    return value;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let failure = stop("ensures.wf", source);
    assert_eq!(
        failure.to_string(),
        r#"ensures.wf:5:5: error[FN-9]: UndischargedPostcondition
  source:     return 0_i32;
  marker:     ^^^^^^^^^^^^^
  concrete_function: unproved
  postcondition: ensures.wf:2:3 "ensures result == value;"
  conjunct: 0
  selector: ensures.wf:1:42 "result: i32"
  relation: 0_i32 = value
  clause: 0_i32 == value
  disposition: Unproved
  mechanical_fix: the postcondition is not proved where this `return` delivers its value: add a `requires` over the parameters the value is computed from, prove the bound before the return with an `invariant` whose `use` steps name the facts it follows from, or state a postcondition the body proves"#
    );
    assert_eq!(
        failure.render(DiagnosticFormat::Json),
        r#"{"rule":"FN-9","kind":"UndischargedPostcondition","category":"Source","stage":"Semantics","at":{"file":"ensures.wf","line":5,"column":5},"bytes":{"start":118,"end":131},"source":"    return 0_i32;","detail":{"concrete_function":"unproved","postcondition":{"at":{"file":"ensures.wf","line":2,"column":3},"bytes":{"start":71,"end":95},"text":"ensures result == value;"},"conjunct":0,"selector":{"at":{"file":"ensures.wf","line":1,"column":42},"bytes":{"start":41,"end":52},"text":"result: i32"},"relation":"0_i32 = value","clause":"0_i32 == value","disposition":"Unproved","mechanical_fix":"the postcondition is not proved where this `return` delivers its value: add a `requires` over the parameters the value is computed from, prove the bound before the return with an `invariant` whose `use` steps name the facts it follows from, or state a postcondition the body proves"}}"#
    );
}

#[test]
fn a_failed_loop_invariant_names_its_obligation_and_required_relation() {
    // [ENT-3.S16] now preserves the one-step bound through L0 and the
    // join. Advancing by two deliberately violates the next-header bound,
    // keeping this a diagnostic test of a genuinely unproved backedge.
    let source =
        br#"fn drop_spaces(out: &[u8], src: &[u8]) -> kept: u64 reads(src), writes(out) contract {
  requires out^.len >= src^.len;
} {
  doc "Deliberately advances kept twice for one input byte, violating the header bound.";
  let kept = 0_u64;
  let count = src^.len;
  for (
    at in 0_u64..count,
    invariant behind: kept <= at
  ) {
    let byte = src^[at];
    if byte == 32_u8 {
    } else {
      set out^[kept] = byte;
      set kept = kept +wrap 2_u64;
    }
  }
  return kept;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(
        stop("invariant.wf", source).to_string(),
        "invariant.wf:9:5: error[INV-1]: UndischargedLoopInvariant
  source:     invariant behind: kept <= at
  marker:     ^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  name: behind
  obligation: Backedge
  incoming_edge: fallthrough from the `else` branch at line 12
  required_relation: kept <= (at + 1_u64)
  disposition: Unproved
  mechanical_fix: `behind` is not proved preserved at the next loop header: strengthen the invariant prefix, weaken or correct it, or establish in the body the facts from which every reachable fallthrough preserves it"
    );
}

/// A certificate part that carries use ordinals prints them as its fields,
/// not as a `Debug` spelling.
#[test]
fn a_failed_certificate_part_prints_its_use_ordinal_as_a_field() {
    let source = br#"fn increment(x: u8, middle: u8) -> result: u8 pure contract {
  requires middle <= 254_u8;
} {
  invariant upper_bound: x <= 254_u8 {
    use (x <= middle);
    use (middle <= 254_u8);
  }
  return x;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let failure = stop("premise.wf", source);
    assert!(
        failure
            .detail()
            .contains("\nobligation: Premise {use_index: 0}\n"),
        "{failure}"
    );
    assert!(
        failure
            .render(DiagnosticFormat::Json)
            .contains(r#""obligation":{"kind":"Premise","use_index":0}"#),
        "{}",
        failure.render(DiagnosticFormat::Json)
    );
}

#[test]
fn a_grammar_rejection_quotes_the_expected_terminals_and_the_token_it_found() {
    let source = b"fn main() -> status: std::process::ExitStatus pure {\n  let a = 42;\n  return std::process::exit_status(code: 0_u8);\n}\n";
    // Fixed terminals and token classes are both quoted list items. Exact
    // terminal spellings already carry their quotes and gain no second pair.
    assert_eq!(
        stop("suffix.wf", source).to_string(),
        r#"suffix.wf:2:11: error[FORM-5]: UnexpectedToken
  source:   let a = 42;
  marker:           ^^
  expected: ["IDENT", "TYPEID", "pkg", "std", "&", "entry", "move", "if", "propagate", "match", "literal", "musttail", "spawn", "OPNAME"]
  found: "42""#
    );
}

#[test]
fn a_canonical_rejection_quotes_the_trivia_and_marks_the_line_it_ends_in() {
    let source = b"fn main() -> status: std::process::ExitStatus pure {\n    let a = 1_i32;\n  return std::process::exit_status(code: 0_u8);\n}\n";
    let failure = stop("indent.wf", source);
    assert_eq!(
        failure.to_string(),
        r#"indent.wf:2:1: error[FORM-2]: NonCanonicalTrivia
  source:     let a = 1_i32;
  marker: ^^^^
  expected: "\n  "
  found: "\n    "
  mechanical_fix: make the change below to reach the canonical layout; it gives the bytes FORM-2 requires between two terminals [FORM-2]: line 1 between `{` and `let`: write "\n  " instead of "\n    ""#
    );
    // JSON carries the same escaped spelling the text form quotes.
    assert_eq!(
        failure.render(DiagnosticFormat::Json),
        r#"{"rule":"FORM-2","kind":"NonCanonicalTrivia","category":"Source","stage":"CanonicalSource","at":{"file":"indent.wf","line":2,"column":1},"bytes":{"start":52,"end":57},"source":"    let a = 1_i32;","detail":{"expected":"\\n  ","found":"\\n    ","mechanical_fix":"make the change below to reach the canonical layout; it gives the bytes FORM-2 requires between two terminals [FORM-2]: line 1 between `{` and `let`: write \"\\n  \" instead of \"\\n    \""}}"#
    );
}

/// Source text is ASCII up to its first defect [DIAG-1], so a multi-byte
/// scalar on the quoted line is the defect itself or lies after it. The
/// defect is marked by one caret per character, not per byte, the line is
/// shown as written, and the field that quotes the defect escapes it; `bytes`
/// stays the exact interval.
#[test]
fn a_multi_byte_scalar_is_marked_as_one_character_and_escaped_where_quoted() {
    let source = "fn main() -> status: std::process::ExitStatus pure {\n  let x = \u{2192} caf\u{e9};\n  return std::process::exit_status(code: 0_u8);\n}\n";
    let failure = stop("utf8.wf", source.as_bytes());
    assert_eq!(
        failure.to_string(),
        "utf8.wf:2:11: error[FORM-1]: UnexpectedByte
  source:   let x = \u{2192} caf\u{e9};
  marker:           ^
  found: \"\\u{2192}\""
    );
    assert_eq!(
        failure.render(DiagnosticFormat::Json),
        "{\"rule\":\"FORM-1\",\"kind\":\"UnexpectedByte\",\"category\":\"Source\",\"stage\":\"Lexing\",\"at\":{\"file\":\"utf8.wf\",\"line\":2,\"column\":11},\"bytes\":{\"start\":63,\"end\":66},\"source\":\"  let x = \u{2192} caf\u{e9};\",\"detail\":{\"found\":\"\\\\u{2192}\"}}"
    );
}

/// A byte that is not a scalar is escaped both where the line is shown and
/// where it is quoted, and JSON carries the same spelling rather than a
/// replacement character.
#[test]
fn an_invalid_byte_is_escaped_in_both_formats() {
    let failure = stop(
        "byte.wf",
        b"fn main() -> status: std::process::ExitStatus pure {\n  let x = \xff;\n  return std::process::exit_status(code: 0_u8);\n}\n",
    );
    assert_eq!(
        failure.to_string(),
        "byte.wf:2:11: error[FORM-2]: InvalidUtf8
  source:   let x = \\xff;
  marker:           ^^^^
  found: \"\\xff\""
    );
    assert_eq!(
        failure.render(DiagnosticFormat::Json),
        r#"{"rule":"FORM-2","kind":"InvalidUtf8","category":"Source","stage":"Lexing","at":{"file":"byte.wf","line":2,"column":11},"bytes":{"start":63,"end":64},"source":"  let x = \\xff;","detail":{"found":"\\xff"}}"#
    );
}

/// A control or bidirectional formatting character later on the quoted line
/// is escaped, so the line cannot read differently from its bytes and the
/// marker stays under the defect.
#[test]
fn a_quoted_line_escapes_control_and_reordering_characters() {
    let source = "fn main() -> status: std::process::ExitStatus pure {\n  let x = @ \t\u{202e}y;\n  return std::process::exit_status(code: 0_u8);\n}\n";
    assert_eq!(
        stop("bidi.wf", source.as_bytes()).to_string(),
        "bidi.wf:2:11: error[FORM-3]: MissingLabelName
  source:   let x = @ \\t\\u{202e}y;
  marker:           ^
  found: \"@\""
    );
}

/// Zero-width characters, the byte-order mark, and the line and paragraph
/// separators are escaped on the quoted line too: each is invisible or breaks
/// the line in some reader. The first is the defect, so the marker covers its
/// printed escape.
#[test]
fn a_quoted_line_escapes_zero_width_and_separator_characters() {
    let source = "fn main() -> status: std::process::ExitStatus pure {\n  let x = \u{200b}y\u{2028}z\u{feff}\u{2029}\u{200d};\n  return std::process::exit_status(code: 0_u8);\n}\n";
    assert_eq!(
        stop("zero-width.wf", source.as_bytes()).to_string(),
        "zero-width.wf:2:11: error[FORM-1]: UnexpectedByte
  source:   let x = \\u{200b}y\\u{2028}z\\u{feff}\\u{2029}\\u{200d};
  marker:           ^^^^^^^^
  found: \"\\u{200b}\""
    );
}

/// A declaration origin points at the declared name and quotes the
/// declaration it belongs to, so the record shows what the other declaration
/// is rather than repeating the spelling it already names.
#[test]
fn a_declaration_origin_quotes_its_declaration() {
    let source = b"fn scale(factor: u64) -> result: u64 pure {\n  let factor = 2_u64;\n  return factor;\n}\n\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";
    let failure = stop("shadow.wf", source);
    let rendered = failure.to_string();
    assert!(
        rendered.starts_with("shadow.wf:2:7: error[TYPE-6]: DeclarationCollision\n"),
        "{rendered}"
    );
    assert!(rendered.contains("\n  spelling: factor\n"), "{rendered}");
    assert!(
        rendered.contains(r#"origin: shadow.wf:1:10 "factor: u64""#),
        "{rendered}"
    );
    // JSON keeps the name's own coordinate in `at` and `bytes`.
    assert!(
        failure.render(DiagnosticFormat::Json).contains(
            r#""origin":{"at":{"file":"shadow.wf","line":1,"column":10},"bytes":{"start":9,"end":15},"text":"factor: u64"}"#
        ),
        "{}",
        failure.render(DiagnosticFormat::Json)
    );
}

#[test]
fn a_capability_stop_names_its_stage_and_never_cites_a_rule() {
    let failure = stop(
        "layout.wf",
        b"struct Node {\n  next: Node;\n}\n\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n",
    );
    let rendered = failure.to_string();
    assert!(
        rendered.starts_with(
            "layout.wf:1:1: unsupported capability in Semantics: RecursiveNominalLayout\n  source: struct Node {\n"
        ),
        "{rendered}"
    );
    assert!(!rendered.contains("error["), "{rendered}");
    assert_no_internal_identity(&rendered);
    assert!(
        failure.render(DiagnosticFormat::Json).starts_with(
            r#"{"kind":"RecursiveNominalLayout","category":"Unsupported","stage":"Semantics","at":"#
        ),
        "{}",
        failure.render(DiagnosticFormat::Json)
    );
}

#[test]
fn a_compiler_facing_stop_keeps_its_payload_under_its_category_and_stage() {
    let failure = check(&[], CompilerLimits::default()).expect_err("no source record");
    assert_eq!(
        failure.to_string(),
        "whitefootc: invocation failure in SourceEnvelope: EmptySourceSequence
  payload: EmptySourceSequence"
    );
    assert_eq!(
        failure.render(DiagnosticFormat::Json),
        r#"{"kind":"EmptySourceSequence","category":"Invocation","stage":"SourceEnvelope","detail":{"payload":"EmptySourceSequence"}}"#
    );
}

#[test]
fn a_page_length_postcondition_names_the_unsupported_construct() {
    let source = br#"fn page_width(p: &Paged<u64>, k: u64) -> r: u64 pure contract {
  requires k < p^.pages.len;
  ensures r <= p^.pages[k].len;
} {
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let failure = stop("page-width.wf", source);
    let rendered = failure.to_string();
    assert!(
        rendered.starts_with(
            "page-width.wf:3:3: unsupported capability in Semantics: PageLengthPostcondition\n"
        ),
        "{rendered}"
    );
    assert!(
        rendered.ends_with(
            "\n  reason: not yet supported: a page's length in a postcondition"
        ),
        "{rendered}"
    );
    assert!(!rendered.contains("NoSelectedNormalExit"), "{rendered}");
    assert_eq!(failure.rule_id(), None);
    assert!(
        failure
            .render(DiagnosticFormat::Json)
            .contains(r#""category":"Unsupported""#)
    );
}

#[test]
fn a_weaker_existing_requirement_does_not_supply_the_missing_bound() {
    let failure = stop(
        "weaker-bound.wf",
        br#"const first_index: u64 = 0_u64;

fn inspect(rows: &[Slots<u8, 4>]) -> result: unit pure contract {
  requires rows^[0_u64].len == 0_u64;
  requires first_index <= rows^.len;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
    );
    let rendered = failure.to_string();
    assert_eq!(failure.rule_id(), Some("OP-4"));
    assert!(
        rendered.contains("mechanical_fix: add `requires 0_u64 < rows^.len;`"),
        "{rendered}"
    );
    assert!(!rendered.contains("move the existing"), "{rendered}");
}

#[test]
fn an_implicit_type_invariant_is_not_a_requirement_the_writer_can_move() {
    let failure = stop(
        "implicit-bound.wf",
        br#"struct Rows {
  cells: Slots<Slots<u8, 4>, 2>;
  invariant nonempty(r): 0_u64 < r.cells.len;
}

fn inspect(rows: &Rows) -> result: unit pure contract {
  requires rows^.cells[0_u64].len == 0_u64;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
    );
    let rendered = failure.to_string();
    assert_eq!(failure.rule_id(), Some("OP-4"));
    assert!(
        rendered.contains("mechanical_fix: add `requires 0_u64 < rows^.cells.len;`"),
        "{rendered}"
    );
    assert!(!rendered.contains("move the existing"), "{rendered}");
}

#[test]
fn a_driver_stop_is_one_sentence_in_text_and_an_envelope_in_json() {
    let message = "cannot read \"missing.wf\": No such file or directory (os error 2)";
    assert_eq!(
        render_driver_failure("Invocation", message, DiagnosticFormat::Text),
        format!("whitefootc: {message}")
    );
    assert_eq!(
        render_driver_failure("Invocation", message, DiagnosticFormat::Json),
        r#"{"category":"Invocation","stage":"Driver","detail":{"message":"cannot read \"missing.wf\": No such file or directory (os error 2)"}}"#
    );
}

#[test]
fn a_driver_note_is_one_note_line_in_text_and_a_note_envelope_in_json() {
    let message = "the clang answers were not taken (\"x\")";
    assert_eq!(
        render_driver_note("Toolchain", message, DiagnosticFormat::Text),
        format!("whitefootc: note: {message}")
    );
    assert_eq!(
        render_driver_note("Toolchain", message, DiagnosticFormat::Json),
        r#"{"kind":"Note","category":"Toolchain","stage":"Driver","detail":{"message":"the clang answers were not taken (\"x\")"}}"#
    );
}

#[test]
fn invalid_float_literals_render_the_repair_in_text_and_json() {
    for (literal, canonical, repair) in [
        (
            "0.5e3_f64",
            Some("5.0e2_f64"),
            "write the literal as `5.0e2_f64`",
        ),
        (
            "1.0e999_f64",
            None,
            "replace the literal with a canonical spelling of a finite value representable in its stated type",
        ),
    ] {
        let source = format!(
            "fn value() -> result: f64 pure {{\n  return {literal};\n}}\n\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n",
        );
        let failure = stop("float.wf", source.as_bytes());
        assert_eq!(failure.rule_id(), Some("FORM-7"), "{failure}");
        let text = failure.render(DiagnosticFormat::Text);
        assert!(
            text.contains(&format!("\n  mechanical_fix: {repair}")),
            "{text}"
        );
        let json = failure.render(DiagnosticFormat::Json);
        assert!(
            json.contains(&format!("\"mechanical_fix\":\"{repair}\"")),
            "{json}"
        );
        if let Some(spelling) = canonical {
            assert!(
                json.contains(&format!("\"canonical_spelling\":\"{spelling}\"")),
                "{json}"
            );
        } else {
            assert!(!json.contains("canonical_spelling"), "{json}");
        }
    }
}

#[test]
fn normalized_postcondition_relations_keep_legal_literal_suffixes() {
    for ty in ["i64", "u64"] {
        let (parameter, bound) = if ty == "i64" {
            ("", "0_i64")
        } else {
            (", limit: u64", "limit")
        };
        let source = format!("struct Word {{\n  value: {ty};\n}}\n\nfn below(w: Word{parameter}) -> result: {ty} pure contract {{\n  ensures result < {bound};\n}} {{\n  return w.value;\n}}\n\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n");
        let failure = stop("typed-relation.wf", source.as_bytes());
        let rendered = failure.to_string();
        assert_eq!(failure.rule_id(), Some("REL-6"), "{rendered}");
        assert!(
            rendered.contains(&format!("\n  relation: w.value - {bound} <= -1_i64\n")),
            "{rendered}"
        );
    }
}

#[test]
fn unproved_goal_spells_a_match_payload_place_by_variant_and_field_name() {
    let source = br#"enum Shape {
  Circle(radius: u64);
}

fn need(radius: &u64, limit: u64) -> result: unit reads(radius) contract {
  requires radius^ < limit;
} {
  let observed = radius^;
  return unit;
}

fn probe(shapes: &Array<Shape, 1>, limit: u64) -> result: unit reads(shapes) {
  match &shapes^[0_u64] {
    Circle(radius: chosen) => {
      need(radius: chosen, limit: limit);
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let failure = stop("proof-place-spelling.wf", source);
    let rendered = failure.to_string();
    assert_eq!(failure.rule_id(), Some("FN-8"), "{rendered}");
    assert!(
        rendered.contains("\n  instantiated_goal: shapes^[0_u64].Circle.radius < limit\n"),
        "{rendered}"
    );
    assert!(rendered.contains("\n  disposition: Unproved\n"), "{rendered}");
}

#[test]
fn indexed_atomic_call_goal_names_the_written_payload_alias() {
    let source = br#"const key: Array<u8, 2> =[107_u8, 49_u8];

struct Word {
  value: u64;
}

fn need(value: &u64, limit: u64) -> result: unit reads(value) contract {
  requires value^ < limit;
} {
  let observed = value^;
  return unit;
}

fn probe(store: &Shared<ConcurrentHashMap<Word>>, limit: u64) -> result: unit reads(store) waits {
  let observed = &key[0_u64..2_u64];
  atomic slot = &store^[observed] {
    match slot^ {
      Some(value: word) => {
        need(value: &word^.value, limit: limit);
      }
      None() => {
      }
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let failure = stop("atomic-place-spelling.wf", source);
    let rendered = failure.to_string();
    assert_eq!(failure.rule_id(), Some("FN-8"), "{rendered}");
    assert!(
        rendered.contains("\n  instantiated_goal: word^.value < limit\n"),
        "{rendered}"
    );
    assert!(rendered.contains("\n  disposition: Unproved\n"), "{rendered}");
    assert!(!rendered.contains("slot^[?]"), "{rendered}");
}

#[test]
fn entry_measures_keep_reference_boundaries_before_box_content() {
    for (parameter_type, measure) in [
        ("&Box<Slots<u8>>", "part^.inner.len"),
        ("&[Box<u64>]", "part^.len"),
        ("&Run<Box<u64>>", "part^.len"),
    ] {
        let source = format!(
            "fn size(part: {parameter_type}) -> result: u64 pure contract {{\n  ensures result <= {measure};\n}} {{\n  return 1_u64;\n}}\n\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n"
        );
        let failure = stop("boxed-entry-measure.wf", source.as_bytes());
        let rendered = failure.to_string();
        assert_eq!(failure.rule_id(), Some("REL-6"), "{rendered}");
        let entry_measure = measure.replace("part^", "entry(part)^");
        assert!(
            rendered.contains(&format!("\n  relation: 0_u64 - {entry_measure} <= -1_i64\n")),
            "{rendered}"
        );
        assert!(rendered.contains("\n  disposition: Unproved\n"), "{rendered}");
    }
}

#[test]
fn segment_rejections_render_in_source_order_in_text_and_json() {
    let source = b"fn first(a: u64) -> r: u64 {\n  return a;\n}\n\nfn second(a: u64) -> r: u64 pure {\n  let x = [a, a];\n  return a;\n}\n";
    let failure = stop("segments.wf", source);
    let diagnostics = failure.diagnostics().collect::<Vec<_>>();
    assert_eq!(diagnostics.len(), 2);
    assert_eq!(diagnostics[0].location().expect("first location").line(), 1);
    assert_eq!(diagnostics[1].location().expect("second location").line(), 6);
    assert_eq!(
        failure
            .render(DiagnosticFormat::Text)
            .matches(": error[")
            .count(),
        2
    );
    let json = failure.render(DiagnosticFormat::Json);
    let lines = json.lines().collect::<Vec<_>>();
    assert_eq!(lines.len(), 2);
    assert!(lines[0].contains("\"line\":1,"), "{}", lines[0]);
    assert!(lines[1].contains("\"line\":6,"), "{}", lines[1]);
    assert!(
        diagnostics[1]
            .source_coordinate()
            .expect("coordinate")
            .start()
            .value()
            > 50
    );
}

#[test]
fn a_later_lexical_rejection_does_not_hide_an_earlier_grammar_rejection() {
    let failure = stop("mixed.wf", b"fn first() -> r: unit {\n  return unit;\n}\n\nfn second() -> r: unit pure {\n  // forbidden\n}\n");
    let stages = failure
        .diagnostics()
        .map(CompilationFailure::stage)
        .collect::<Vec<_>>();
    assert_eq!(
        stages,
        vec![
            crate::CompilationStage::Parsing,
            crate::CompilationStage::Lexing
        ]
    );
    assert_eq!(
        failure.diagnostics().nth(1).expect("second defect").rule_id(),
        Some("FORM-4")
    );
}

#[test]
fn missing_closing_brace_stops_at_its_segment_boundary() {
    let first = "fn first() -> r: unit pure {\n  return unit;\n";
    let source = format!("{first}fn second() -> r: unit pure {{\n  return unit;\n}}\n");
    let failure = stop("missing-brace.wf", source.as_bytes());
    assert_eq!(failure.diagnostics().count(), 1);
    let coordinate = failure.source_coordinate().expect("segment boundary");
    assert_eq!(coordinate.start().value(), first.len() as u64);
    assert_eq!(coordinate.end(), coordinate.start());
}

#[test]
fn segmented_graph_reports_rows_but_keeps_whole_graph_ordering() {
    let limits = CompilerLimits::default();
    let failure = crate::form_module_graph(
        SourceInput::new("modules.wfg", b"pkg [];\nentry run pkg;\n"),
        limits,
    )
    .expect_err("two malformed graph rows");
    assert_eq!(failure.diagnostics().count(), 2);
    let failure = crate::form_module_graph(
        SourceInput::new("modules.wfg", b"entry run = pkg;\npkg: [];\n"),
        limits,
    )
    .expect_err("individually valid rows retain graph ordering");
    assert_eq!(failure.diagnostics().count(), 1);
    assert_eq!(failure.stage(), crate::CompilationStage::Parsing);
}

#[test]
fn segments_preserve_source_ordinals_and_gate_canonical_form() {
    let failure = check(
        &[
            SourceInput::new("first.wf", b"fn first() -> r: unit {\n  return unit;\n}\n"),
            SourceInput::new(
                "second.wf",
                b"fn second() -> r: unit pure {\n  // forbidden\n}\n",
            ),
        ],
        CompilerLimits::default(),
    )
    .expect_err("both source segments reject");
    let coordinates = failure
        .diagnostics()
        .map(|diagnostic| {
            diagnostic.source_coordinate().expect("coordinate").source().ordinal()
        })
        .collect::<Vec<_>>();
    assert_eq!(coordinates, vec![0, 1]);
    let failure = stop("canonical.wf", b"fn first() -> r: unit pure {\n   return unit;\n}\n\nfn second() -> r: unit {\n  return unit;\n}\n");
    assert_eq!(failure.diagnostics().count(), 1);
    assert_eq!(failure.stage(), crate::CompilationStage::Parsing);
}

#[test]
fn graph_segments_allow_trivia_prefix_and_multiple_rows_but_not_empty_graphs() {
    let limits = CompilerLimits::default();
    let source = SourceInput::new("modules.wfg", b"\npkg: []; other: [];\n");
    let bundle = crate::SourceBundle::with_limits(&[source], limits.source).expect("bundle");
    super::super::segments::check(&bundle, limits, true).expect("graph segments derive");
    super::super::derive_syntax(&bundle, limits, true, false).expect("whole graph derives");
    for bytes in [b"".as_slice(), b"\n", b"package dependency = \"../dependency\";\n"] {
        let bundle = crate::SourceBundle::with_limits(
            &[SourceInput::new("modules.wfg", bytes)],
            limits.source,
        )
        .expect("bundle");
        super::super::segments::check(&bundle, limits, true).expect("graph segments derive");
        assert!(super::super::derive_syntax(&bundle, limits, true, false).is_err());
    }
}

#[test]
fn all_segment_rejections_survive_recorded_outcome_round_trip() {
    let source = b"fn first() -> r: unit {\n  return unit;\n}\n\nfn second() -> r: unit {\n  return unit;\n}\n";
    let records = [SourceInput::new("recorded.wf", source)];
    let failure = check(&records, CompilerLimits::default()).expect_err("two invalid headers");
    let outcome = super::super::outcome_of(Err(failure), &records).expect("source verdict");
    let crate::CheckOutcome::Rejected {
        failure,
        tasks,
        diagnostics,
        complete,
        ..
    } = &outcome else {
        panic!("source rejection");
    };
    assert_eq!(failure.matches(": error[").count(), 2);
    assert_eq!(tasks.len(), 2);
    assert!(
        tasks
            .iter()
            .all(|task| task.failure().matches(": error[").count() == 1)
    );
    assert!(!complete);
    assert_eq!(diagnostics.len(), 2);
    for diagnostic in diagnostics {
        assert_eq!(diagnostic.rule(), "GRAM-3");
        assert_eq!(
            diagnostic.expected().expect("grammar expectation"),
            &["pure".to_owned(), "reads".to_owned(), "writes".to_owned()]
        );
        let coordinate = diagnostic.source_coordinate().expect("original coordinate");
        assert_eq!(coordinate.source().ordinal(), 0);
        assert_eq!(source[coordinate.start().value() as usize], b'{');
        assert_eq!(coordinate.end().value(), coordinate.start().value() + 1);
    }
    let reading = b"exact recorded input";
    let bytes = super::super::encode_outcome(&outcome, reading);
    assert_eq!(
        super::super::decode_outcome(&bytes, reading),
        Some(outcome.clone())
    );
    let mut missing = outcome;
    if let crate::CheckOutcome::Rejected { diagnostics, .. } = &mut missing {
        diagnostics.clear();
    }
    let bytes = super::super::encode_outcome(&missing, reading);
    assert_eq!(super::super::decode_outcome(&bytes, reading), None);
}

#[test]
fn lexical_priority_is_retained_inside_each_segment() {
    let failure = stop("priority.wf", b"fn first() -> r: unit {\n  // forbidden\n}\n\nfn second() -> r: unit {\n  return unit;\n}\n");
    let stages = failure
        .diagnostics()
        .map(CompilationFailure::stage)
        .collect::<Vec<_>>();
    assert_eq!(
        stages,
        vec![
            crate::CompilationStage::Lexing,
            crate::CompilationStage::Parsing
        ]
    );
}

#[test]
fn syntax_impact_tasks_do_not_assign_an_unparsed_function() {
    for (source, expected_count) in [
        (
            b"fn first() -> r: unit pure {\n  return unit;\nfn second() -> r: unit pure {\n  return unit;\n}\n".as_slice(),
            1,
        ),
        (
            b"fn first() -> r: unit {\n  return unit;\n}\nfn second() -> r: unit {\n  return unit;\n}\n",
            2,
        ),
    ] {
        let records = [SourceInput::new("impact.wf", source)];
        let failure = check(&records, CompilerLimits::default()).expect_err("syntax defects");
        assert_eq!(failure.diagnostics().count(), expected_count);
        let outcome = super::super::outcome_of(Err(failure), &records).expect("source verdict");
        let crate::CheckOutcome::Rejected { tasks, .. } = outcome else {
            panic!("source rejection");
        };
        assert_eq!(tasks.len(), expected_count);
        assert!(tasks.iter().all(|task| task.function().is_none()));
    }
}

#[test]
fn duplicate_integer_arm_diagnostic_names_the_value_earlier_arm_and_repair() {
    let failure = stop(
        "integer-arms.wf",
        include_bytes!("../../../../tests/conformance/cases/gram12-neg-duplicate-const-value.wf"),
    );
    let rendered = failure.to_string();
    assert!(
        rendered.contains("error[GRAM-12]: DuplicateIntegerMatchValue"),
        "{rendered}"
    );
    assert!(rendered.contains("earlier:"), "{rendered}");
    assert!(
        rendered.contains("mechanical_fix: remove the later arm"),
        "{rendered}"
    );
    assert_no_internal_identity(&rendered);
    let json = failure.render(DiagnosticFormat::Json);
    assert!(json.contains("\"rule\":\"GRAM-12\""), "{json}");
    assert!(json.contains("\"earlier\":{\"at\":"), "{json}");
}

#[test]
fn integer_match_coverage_diagnostic_carries_full_domain_and_repair() {
    let failure = stop(
        "coverage.wf",
        include_bytes!("../../../../tests/conformance/cases/err2-neg-integer-missing-else.wf"),
    );
    let rendered = failure.to_string();
    assert!(
        rendered.contains("error[ERR-2]: InvalidIntegerMatchCoverage"),
        "{rendered}"
    );
    assert!(
        rendered.contains("all 256 mathematical values"),
        "{rendered}"
    );
    assert!(
        rendered.contains("add one final `else => { ... }` arm"),
        "{rendered}"
    );
    assert_no_internal_identity(&rendered);
}

/// The failure of [`BOUNDS`] with one payload field added to its record.
fn with_field(label: &'static str, value: Value) -> CompilationFailure {
    let mut failure = stop("bounds.wf", BOUNDS);
    failure.record.detail.push((label, value));
    failure
}

/// A rejection whose words are sound reports no defect.
#[test]
fn a_rejection_with_sound_words_has_no_text_defects() {
    let defects = stop("bounds.wf", BOUNDS).text_defects();
    assert!(defects.is_empty(), "{defects:?}");
    let defects = with_field(
        "mechanical_fix",
        Value::Text("write `let at = count;` before `src^[at]`".to_owned()),
    )
    .text_defects();
    assert!(defects.is_empty(), "{defects:?}");
}

/// A `?` that stands for a value the renderer could not write is a defect,
/// whichever field carries it.
#[test]
fn a_question_mark_standing_for_a_value_is_a_text_defect() {
    let defects = with_field(
        "instantiated_goal",
        Value::Text("0_u64 < rows^[?].len".to_owned()),
    )
    .text_defects();
    assert_eq!(defects.len(), 1, "{defects:?}");
    assert!(defects[0].starts_with("instantiated_goal:"), "{defects:?}");
    let defects = with_field(
        "residual",
        Value::List(vec![Value::Text("t^[?][i] and t^[?][j]".to_owned())]),
    )
    .text_defects();
    assert_eq!(defects.len(), 1, "{defects:?}");
}

/// A stretch the text marks as source that the lexer does not read as source
/// is a defect; an unmarked stretch and a stretch left open are not read.
#[test]
fn a_marked_stretch_that_is_not_source_is_a_text_defect() {
    let defects = with_field(
        "mechanical_fix",
        Value::Text("write `a # b` here".to_owned()),
    )
    .text_defects();
    assert_eq!(defects.len(), 1, "{defects:?}");
    assert!(defects[0].contains("is not source text"), "{defects:?}");
    let defects = with_field(
        "mechanical_fix",
        Value::Text("the value of k before it was rewritten, then `a # b".to_owned()),
    )
    .text_defects();
    assert!(defects.is_empty(), "{defects:?}");
}

/// The writer's own source bytes, which a record quotes exactly, are not
/// read for placeholders.
#[test]
fn quoted_source_bytes_are_not_read_for_defects() {
    let defects = with_field("found", Value::Exact(b"\"why?\"".to_vec())).text_defects();
    assert!(defects.is_empty(), "{defects:?}");
}

/// A value with no source spelling is written as a description between two
/// marks, and a backtick-marked stretch that holds one is not marked as
/// source; other stretches and text without a description are untouched.
#[test]
fn a_described_value_leaves_its_stretch_unmarked() {
    use crate::diagnostic_repairs::{described, unmark_described};

    let value = described("the value of k before it was rewritten");
    let text = format!("`0_u64 < rows^[{value}].len` reads `k`, then `let k0 = k;`");
    assert_eq!(
        unmark_described(&text),
        format!("0_u64 < rows^[{value}].len reads `k`, then `let k0 = k;`")
    );
    assert_eq!(unmark_described("a `b` c"), "a `b` c");
    assert_eq!(
        unmark_described(&format!("open `{value} and no close")),
        format!("open `{value} and no close")
    );
}

/// The payload a rendering shows for a described value passes the text check:
/// it holds no `?` and no stretch marked as source that is not.
#[test]
fn a_described_value_in_a_field_is_sound_words() {
    use crate::diagnostic_repairs::described;

    let goal = format!("2_u64 < rows[{}].len", described("the value of k before it was rewritten"));
    let defects = with_field("instantiated_goal", Value::Source(goal)).text_defects();
    assert!(defects.is_empty(), "{defects:?}");
}

/// A field that holds a source relation is read as source with each
/// description replaced by a name: a place or relation written as a phrase in
/// words is a defect, the same relation with its description is not, and the
/// forms the grammar writes with a word beside a word are admitted.
#[test]
fn a_source_relation_field_is_read_as_source_around_its_descriptions() {
    use crate::diagnostic_repairs::described;

    let described_index = described("the value of k before it was rewritten");
    for text in [
        "rows element at k".to_owned(),
        format!("{described_index} is below the length of rows"),
        "a # b".to_owned(),
        "i < rows^[?].len".to_owned(),
        format!("i < rows^[{}", described_index.trim_end_matches('\u{203a}')),
    ] {
        let defects = with_field("residual", Value::Source(text.clone())).text_defects();
        assert_eq!(defects.len(), 1, "{text}: {defects:?}");
    }
    for text in [
        format!("rows^[{described_index}].len"),
        format!("0_u64 < rows^[{described_index}].len"),
        format!("t^[{described_index}][i].Some.value.a"),
        "i < entry(rows)^.len".to_owned(),
        "s +wrap 1_u64 < 10_u64".to_owned(),
        "cvt::<u32, u64>(s) < 10_u64".to_owned(),
        "cell^.inner.len unchanged".to_owned(),
        "move rows".to_owned(),
        "need::<4>".to_owned(),
        "relay::<A, fn apply>".to_owned(),
    ] {
        let defects = with_field("residual", Value::Source(text.clone())).text_defects();
        assert!(defects.is_empty(), "{text}: {defects:?}");
    }
    // The same phrase in a field not marked as a source relation is prose.
    let defects =
        with_field("reason", Value::Text("rows element at k".to_owned())).text_defects();
    assert!(defects.is_empty(), "{defects:?}");
}

/// The words [FN-8] fixes for an evaluated-value datum are the specification's
/// own spelling: read as a name in a source-relation field, and only in their
/// exact form.
#[test]
fn the_specified_call_argument_datum_is_read_as_a_name() {
    use crate::diagnostic_repairs::call_argument_datum;

    assert_eq!(call_argument_datum(0), "argument #0 pre-transfer value");
    for text in [
        format!("{} < 10_u64", call_argument_datum(0)),
        format!("{}.count < 10_u64", call_argument_datum(12)),
    ] {
        let defects = with_field("instantiated_goal", Value::Source(text.clone())).text_defects();
        assert!(defects.is_empty(), "{text}: {defects:?}");
    }
    for text in [
        "argument #x pre-transfer value < 10_u64",
        "argument pre-transfer value < 10_u64",
        "argument #0 pre-transfer values < 10_u64",
    ] {
        let defects =
            with_field("instantiated_goal", Value::Source(text.to_owned())).text_defects();
        assert_eq!(defects.len(), 1, "{text}: {defects:?}");
    }
}

/// The residual of a call separation is read path by path through the table of
/// its sentence forms: a path written as a phrase in words is a defect, a
/// sentence that is no form is a defect, and every form the renderer writes is
/// read back to its two paths.
#[test]
fn a_call_separation_residual_is_read_by_its_two_paths() {
    use crate::diagnostic_repairs::{described, separation_paths, SeparationForm};

    let hidden = described("a computed value with no source spelling");
    for form in SeparationForm::ALL {
        let left = format!("t^[{hidden}][i].Some.value.a");
        let text = form.render(&left, "values^[a..b]");
        let plain = crate::diagnostic_repairs::replace_described(&text, "described")
            .expect("balanced description");
        assert_eq!(
            separation_paths(&plain),
            Some(("t^[described][i].Some.value.a", "values^[a..b]")),
            "{text}"
        );
        let defects = with_field("residual", Value::Separation(text.clone())).text_defects();
        assert!(defects.is_empty(), "{text}: {defects:?}");
        let text = form.render("rows element at k", "values^[a..b]");
        let defects = with_field("residual", Value::Separation(text.clone())).text_defects();
        assert_eq!(defects.len(), 1, "{text}: {defects:?}");
        let text = form.render("rows^[i]", "the other place");
        let defects = with_field("residual", Value::Separation(text.clone())).text_defects();
        assert_eq!(defects.len(), 1, "{text}: {defects:?}");
    }
    let defects = with_field(
        "residual",
        Value::Separation("rows^[i] and rows^[j] differ".to_owned()),
    )
    .text_defects();
    assert_eq!(defects.len(), 1, "{defects:?}");
    assert!(defects[0].contains("none of the forms"), "{defects:?}");
    let defects = with_field(
        "residual",
        Value::Separation("rows^[?] and rows^[j] require their captured indices to be distinct".to_owned()),
    )
    .text_defects();
    assert_eq!(defects.len(), 1, "{defects:?}");
}

/// A description that names a place already described holds one pair of marks,
/// so the text check reads the value and reports no defect; a nested pair
/// written by hand stays a defect.
#[test]
fn a_description_that_names_a_described_place_has_one_pair_of_marks() {
    use crate::diagnostic_repairs::described;

    let nested = described(&format!(
        "the value of rows[{}] before it was rewritten",
        described("parameter #0")
    ));
    assert_eq!(nested, "\u{2039}the value of rows[parameter #0] before it was rewritten\u{203a}");
    let defects = with_field(
        "instantiated_goal",
        Value::Source(format!("0_u64 < rows^[{nested}].len")),
    )
    .text_defects();
    assert!(defects.is_empty(), "{defects:?}");
    let defects = with_field(
        "mechanical_fix",
        Value::Text(format!("write `rows^[{nested}].len` here")),
    )
    .text_defects();
    assert!(defects.is_empty(), "{defects:?}");
    let by_hand = "0_u64 < rows^[\u{2039}a \u{2039}b\u{203a}\u{203a}].len".to_string();
    let defects = with_field("instantiated_goal", Value::Source(by_hand)).text_defects();
    assert_eq!(defects.len(), 1, "{defects:?}");
}

/// A backtick-marked stretch that holds a description is read with the
/// description replaced by a name, so the source around it must be source.
#[test]
fn a_described_stretch_is_read_around_its_description() {
    use crate::diagnostic_repairs::described;

    let value = described("the value of k before it was rewritten");
    let defects = with_field(
        "mechanical_fix",
        Value::Text(format!("write `a # {value}` here")),
    )
    .text_defects();
    assert_eq!(defects.len(), 1, "{defects:?}");
    assert!(defects[0].contains("is not source text"), "{defects:?}");
    let defects = with_field(
        "mechanical_fix",
        Value::Text(format!("write `rows^[{value}].len` here")),
    )
    .text_defects();
    assert!(defects.is_empty(), "{defects:?}");
    let defects = with_field(
        "mechanical_fix",
        Value::Text(format!("write `rows^[{}.len` here", value.trim_end_matches('\u{203a}'))),
    )
    .text_defects();
    assert_eq!(defects.len(), 1, "{defects:?}");
    assert!(defects[0].contains("not closed"), "{defects:?}");
}

/// A listing marks which payload fields hold a source relation, and the
/// record holds them as source values that print as the text does.
#[test]
fn a_bounds_residual_is_held_as_a_source_relation() {
    let failure = stop("bounds.wf", BOUNDS);
    let held = failure
        .record
        .detail
        .iter()
        .find(|(label, _)| *label == "residual")
        .map(|(_, value)| value);
    assert!(matches!(held, Some(Value::Source(_))), "{held:?}");
    assert!(failure.text_defects().is_empty(), "{:?}", failure.text_defects());
}

// Adversarial tests of the text check and the kind list. Their reference is
// the acceptance of the work (the check reads a source-relation field as
// source with each description a name, and two words, names or literals side
// by side are a defect), the words [FN-8] fixes for the evaluated-value datum
// (spec/kernel-spec.md, "argument #N pre-transfer value"), and the rendering
// the record already gives a `Value::Text`.

/// A description is read as a name; two names with nothing between them are
/// two names side by side, however the stand-in is spliced into the text.
#[test]
fn descriptions_and_names_side_by_side_are_not_one_name() {
    use crate::diagnostic_repairs::{SeparationForm, described};

    let first = described("the value of a before it was rewritten");
    let second = described("the value of b before it was rewritten");
    for text in [
        format!("rows^[{first}{second}].len"),
        format!("rows{first}.len"),
        format!("{first}rows < 10_u64"),
    ] {
        let defects = with_field("residual", Value::Source(text.clone())).text_defects();
        assert_eq!(defects.len(), 1, "{text}: {defects:?}");
    }
    let text = SeparationForm::DISTINCT_INDICES.render(&format!("rows^[{first}{second}]"), "values^[c]");
    let defects = with_field("residual", Value::Separation(text.clone())).text_defects();
    assert_eq!(defects.len(), 1, "{text}: {defects:?}");
    // Separated by punctuation they are two places and not a defect.
    let text = SeparationForm::DISTINCT_INDICES
        .render(&format!("rows^[{first}][{second}]"), "values^[c]");
    let defects = with_field("residual", Value::Separation(text.clone())).text_defects();
    assert!(defects.is_empty(), "{text}: {defects:?}");
}

/// [FN-8] fixes the words `argument #N pre-transfer value`; the same words
/// glued to the end of a longer word are not that datum.
#[test]
fn the_specified_datum_is_not_found_inside_a_longer_word() {
    use crate::diagnostic_repairs::replace_call_argument_datums;

    for unchanged in [
        "xargument #0 pre-transfer value",
        "a_argument #3 pre-transfer value.n",
        "argument # pre-transfer value",
        "argument #-1 pre-transfer value",
        "argument #1 pre-transfer values",
        "argument #1 pre-transfer value_x",
    ] {
        assert_eq!(replace_call_argument_datums(unchanged, "D"), unchanged);
    }
    assert_eq!(
        replace_call_argument_datums("0_u64 < argument #7 pre-transfer value.len", "D"),
        "0_u64 < D.len"
    );
    assert_eq!(
        replace_call_argument_datums(
            "argument #1 pre-transfer value + argument #22 pre-transfer value",
            "D"
        ),
        "D + D"
    );
    assert_eq!(
        replace_call_argument_datums("\u{e9} argument #1 pre-transfer value \u{fc}", "D"),
        "\u{e9} D \u{fc}"
    );
    let defects = with_field(
        "instantiated_goal",
        Value::Source("xargument #0 pre-transfer value < 10_u64".to_owned()),
    )
    .text_defects();
    assert_eq!(defects.len(), 1, "{defects:?}");
    // In a backtick stretch the exact datum is read as a name, a near miss is not.
    let defects = with_field(
        "mechanical_fix",
        Value::Text("write `argument #0 pre-transfer value < 10_u64` here".to_owned()),
    )
    .text_defects();
    assert!(defects.is_empty(), "{defects:?}");
    let defects = with_field(
        "mechanical_fix",
        Value::Text("write `argument #x pre-transfer value < 10_u64` here".to_owned()),
    )
    .text_defects();
    assert_eq!(defects.len(), 1, "{defects:?}");
}

/// A source relation inside a list or a structured payload element is read
/// like one in a field of its own, and its defect names the inner label.
#[test]
fn a_source_relation_nested_in_a_payload_is_read() {
    let defects = with_field(
        "residual",
        Value::List(vec![
            Value::Source("rows^[i]".to_owned()),
            Value::Source("rows element at k".to_owned()),
        ]),
    )
    .text_defects();
    assert_eq!(defects.len(), 1, "{defects:?}");
    let defects = with_field(
        "detail",
        Value::Variant(
            "Inner",
            vec![("inner", Value::Source("rows element at k".to_owned()))],
        ),
    )
    .text_defects();
    assert_eq!(defects.len(), 1, "{defects:?}");
    assert!(defects[0].starts_with("inner:"), "{defects:?}");
    let defects = with_field(
        "detail",
        Value::Fields(vec![("inner", Value::Text("rows^[?]".to_owned()))]),
    )
    .text_defects();
    assert_eq!(defects.len(), 1, "{defects:?}");
}

/// A `?` hides in no description, and a description holding a backtick
/// cannot leave the source around it unread.
#[test]
fn a_description_hides_neither_a_question_mark_nor_a_stretch_boundary() {
    use crate::diagnostic_repairs::described;

    let asking = described("what is the value of k?");
    let defects = with_field("mechanical_fix", Value::Text(format!("write {asking} here")))
        .text_defects();
    assert_eq!(defects.len(), 1, "{defects:?}");
    let defects = with_field("residual", Value::Source(format!("rows^[{asking}].len")))
        .text_defects();
    assert_eq!(defects.len(), 1, "{defects:?}");
    let ticked = described("the value of `k` before it was rewritten");
    let defects = with_field(
        "mechanical_fix",
        Value::Text(format!("write `rows^[{ticked}].len` here")),
    )
    .text_defects();
    assert!(!defects.is_empty(), "{defects:?}");
}

/// The descriptions are found, and only well-formed ones.
#[test]
fn descriptions_are_replaced_only_where_they_are_closed() {
    use crate::diagnostic_repairs::replace_described;

    assert_eq!(replace_described("", "N").as_deref(), Some(""));
    assert_eq!(replace_described("plain", "N").as_deref(), Some("plain"));
    assert_eq!(
        replace_described("a\u{2039}x\u{203a}b\u{2039}\u{203a}c", "N").as_deref(),
        Some("aNbNc")
    );
    assert_eq!(
        replace_described("\u{2039}\u{e9}\u{fc} words\u{203a}", "N").as_deref(),
        Some("N")
    );
    for open in [
        "\u{2039}x",
        "x\u{203a}",
        "\u{2039}a\u{2039}b\u{203a}\u{203a}",
        "\u{203a}\u{2039}x\u{203a}",
    ] {
        assert_eq!(replace_described(open, "N"), None, "{open:?}");
    }
}

/// Only the stretches that hold a description lose their backticks.
#[test]
fn only_a_stretch_holding_a_description_is_unmarked() {
    use crate::diagnostic_repairs::unmark_described;

    assert_eq!(
        unmark_described("`a` and `b\u{2039}x\u{203a}` and `c`"),
        "`a` and b\u{2039}x\u{203a} and `c`"
    );
    assert_eq!(unmark_described("`a` and `c`"), "`a` and `c`");
    assert_eq!(unmark_described(""), "");
}

/// A source value, a separation residual and a text print alike, in the text
/// and the JSON rendering, alone and inside a list; a stretch that holds a
/// description is printed without its backticks and with its marks.
#[test]
fn source_values_print_as_text_does() {
    use crate::diagnostic_repairs::described;

    let hidden = described("a computed value with no source spelling");
    for text in [
        format!("rows^[{hidden}].len"),
        "plain `b` text, \"q\" and \\ \u{e9}".to_owned(),
        format!("write `rows^[{hidden}].len` here, then `k`"),
    ] {
        let as_text = with_field("field", Value::Text(text.clone()));
        let in_list = with_field("field", Value::List(vec![Value::Text(text.clone())]));
        for make in [Value::Source as fn(String) -> Value, Value::Separation] {
            let other = with_field("field", make(text.clone()));
            assert_eq!(other.to_string(), as_text.to_string(), "{text}");
            assert_eq!(
                other.render(DiagnosticFormat::Json),
                as_text.render(DiagnosticFormat::Json),
                "{text}"
            );
            let listed = with_field("field", Value::List(vec![make(text.clone())]));
            assert_eq!(listed.to_string(), in_list.to_string(), "{text}");
            assert_eq!(
                listed.render(DiagnosticFormat::Json),
                in_list.render(DiagnosticFormat::Json),
                "{text}"
            );
        }
    }
    let printed = with_field(
        "field",
        Value::Source(format!("write `rows^[{hidden}].len` here, then `k`")),
    )
    .to_string();
    assert!(
        printed.contains(&format!("write rows^[{hidden}].len here, then `k`")),
        "{printed}"
    );
}

/// The kind a record prints is the kind its summary line names and is in the
/// list of rejection kinds, which is sorted, has no repeat and names only
/// kinds: no variant of a field's classification, and no capability stop.
#[test]
fn the_kind_a_record_prints_is_listed_and_the_list_is_well_formed() {
    let kinds = crate::rejection_kinds();
    let mut sorted = kinds.clone();
    sorted.sort_unstable();
    sorted.dedup();
    assert_eq!(kinds, sorted);
    for kind in &kinds {
        assert!(
            kind.chars().next().is_some_and(|first| first.is_ascii_uppercase())
                && kind.chars().all(|character| character.is_ascii_alphanumeric()),
            "{kind}"
        );
    }
    for not_a_kind in [
        "Function", "Binding", "Module", "Label", "Base", "Backedge", "Generics", "Refuted",
        "Unproved", "SemanticUnsupported",
    ] {
        assert!(!kinds.contains(&not_a_kind), "{not_a_kind}");
    }
    let mut printed = 0;
    for (name, source) in [
        ("bounds.wf", BOUNDS),
        ("incomplete.wf", b"fn".as_slice()),
        ("byte.wf", b"#".as_slice()),
        ("utf8.wf", b"\xff\xfe".as_slice()),
        ("layout.wf", b"fn  main() {}\n".as_slice()),
    ] {
        let Err(failure) = check(&[SourceInput::new(name, source)], CompilerLimits::default())
        else {
            panic!("{name} must be rejected");
        };
        if let Some(kind) = failure.kind_name() {
            let rendered = failure.to_string();
            assert!(rendered.contains(&format!("]: {kind}")), "{name}: {rendered}");
            assert!(kinds.contains(&kind), "{name}: {kind} is not listed");
            printed += 1;
        }
    }
    assert!(printed >= 3, "{printed}");
}
