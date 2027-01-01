//! The payloads of a rejection, each pinned by the exact rendered text a
//! writer reads. A change to any of these sentences is a change to what the
//! compiler teaches, and has to be made here on purpose.

use super::{CompilerLimits, compile};
use crate::SourceInput;

/// The complete record of one compilation that must fail, exactly as
/// `whitefootc` prints it: its summary line cites `error[RULE]`, and every
/// field is one `\n  label: value` line.
fn rejection(name: &str, source: &[u8]) -> String {
    compile(&[SourceInput::new(name, source)], CompilerLimits::default())
        .expect_err("this fixture exists to be rejected")
        .to_string()
}

/// [EFF-1] states the condition the row failed and the row that repairs it.
///
/// Retired subject: the v0.59 defect this case showed was `writes(cwd),
/// writes(out)` — two occurrences of one category, which that version's
/// row forbade. v0.60 admits a category more than once in one row, so
/// that source is no longer a defect and the sentence it published no
/// longer exists. The successor pinned here is the condition the rule
/// does still state: a row lists each path at most once per category.
#[test]
fn an_effect_row_defect_names_its_condition_and_the_row_that_repairs_it() {
    let detail = rejection(
            "row.wf",
            br#"fn probe(cwd: &u64, out: &u64) -> status: std::process::ExitStatus writes(cwd), writes(cwd), writes(out) {
  set cwd^ = 1_u64;
  set out^ = 2_u64;
  return std::process::exit_status(code: 0_u8);
}
"#,
        );
    assert!(detail.contains("[EFF-1]"), "{detail}");
    assert!(
            detail.contains(
                "\n  reason: a row lists each path at most once per category, and this entry repeats one\n"
            ),
            "{detail}"
        );
    assert!(
        detail.contains("\n  mechanical_fix: delete the repeated entry"),
        "{detail}"
    );
}

/// [EFF-2] publishes both rows and the exact difference between them.
///
/// Four blind-writer rounds met a bare `EffectMismatch`: the writer was
/// told two rows differ and had to derive both sides by hand.
#[test]
fn an_effect_mismatch_publishes_both_rows_and_the_exact_difference() {
    let detail = rejection(
        "effects.wf",
        br#"fn count(data: &[u8]) -> lines: u64 reads(data) {
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
    );
    assert!(detail.contains("[EFF-2]"), "{detail}");
    assert!(
            detail.contains(
                "\n  expected_row: pure\n  found_row: reads(data)\n  missing: []\n  extra: [\"reads(data)\"]\n"
            ),
            "{detail}"
        );
    assert!(
            detail.ends_with(
                "\n  mechanical_fix: declare the row as `pure`, which covers every access the body makes and no other"
            ),
            "{detail}"
        );
}

/// [TYPE-5] publishes the two sides it compared.
#[test]
fn a_type_mismatch_publishes_the_type_required_and_the_type_written() {
    let detail = rejection(
        "types.wf",
        br#"fn main() -> status: std::process::ExitStatus pure {
  let a = 1_u64;
  let b = 2_u32;
  let c = a <= b;
  return std::process::exit_status(code: 0_u8);
}
"#,
    );
    assert!(detail.contains("[TYPE-5]"), "{detail}");
    assert!(
        detail.starts_with("types.wf:4:16: error[TYPE-5]: TypeMismatch\n"),
        "{detail}"
    );
    assert!(
        detail.ends_with("\n  expected: own u64\n  found: own u32"),
        "{detail}"
    );
}

/// A generic form written with no type arguments names both spellings that
/// carry them.
///
/// A writer meeting this at `Ok(value: v)` sees a constructor name and no
/// type anywhere, so naming the type spelling alone would not locate the
/// repair.
#[test]
fn a_generic_form_without_type_arguments_names_both_spellings() {
    let detail = rejection(
        "result.wf",
        br#"fn helper(value: u8) -> out: Result<u8, unit> pure {
  return Ok(value: value);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
    );
    assert!(detail.contains("[TYPE-5]"), "{detail}");
    assert!(
            detail.contains(
                "\n  expected: Result with both type arguments written: as a type `Result<u64, IoError>`, and as a variant constructor `Ok<u64, IoError>(value: v)`\n  found: Result with no written type-argument list"
            ),
            "{detail}"
        );
    // And the spelling it names is accepted.
    compile(
        &[SourceInput::new(
            "result-repaired.wf",
            br#"fn helper(value: u8) -> out: Result<u8, unit> pure {
  return Ok<u8, unit>(value: value);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        )],
        CompilerLimits::default(),
    )
    .expect("the constructor spelling TYPE-5 names must be accepted");
}

/// A reference is never a result, and the grammar says so at the result
/// type.
///
/// Retired subject: [OWN-10]'s `InvalidBorrowLifetime` sentence, which
/// named a region, the binder whose storage it outlived, and the
/// `region 'r { .. }` repair. v0.60 has no regions, no region parameters
/// and no lifetimes, so that rule, that sentence and that repair all left
/// the language. The successor pinned here is [REF-3]'s own refusal,
/// which the grammar reaches first: `type` has no reference production
/// [GRAM-3], so a written reference result stops at the result type with
/// the spelling the position does admit, including a qualified type's
/// leading module alias or `pkg` [GRAM-3, MOD-3].
#[test]
fn a_reference_result_is_refused_at_the_result_type() {
    let detail = rejection(
        "reference-result.wf",
        br#"fn caller(anchor: &u64) -> out: &u64 pure {
  return anchor;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
    );
    assert!(detail.contains("[GRAM-3]"), "{detail}");
    assert!(
            detail.contains(
                r#"expected: ["IDENT", "TYPEID", "pkg", "std", "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "f32", "f64", "unit"]"#
            ),
            "{detail}"
        );
    assert!(
            detail.contains(
                "reference-result.wf:1:33: error[GRAM-3]: UnexpectedToken\n  source: fn caller(anchor: &u64) -> out: &u64 pure {\n"
            ),
            "{detail}"
        );
}

/// [FORM-2] quotes the line its offending bytes are in.
///
/// The coordinate is the trivia gap between two terminals, and a gap that
/// carries a line break starts at the end of the line *before* the one the
/// writer must edit: the verification writer was shown the enclosing item's
/// header with a byte offset two lines further down.
#[test]
fn a_canonical_gap_quotes_the_line_its_offending_bytes_are_in() {
    let detail = rejection(
            "indent.wf",
            b"fn helper(value: u64) -> out: u64 pure {\n  let a = value +wrap 1_u64;\n    let b = a +wrap 2_u64;\n  return b;\n}\n\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n",
        );
    assert!(detail.contains("[FORM-2]"), "{detail}");
    assert!(
            detail.starts_with("indent.wf:3:1: error[FORM-2]: NonCanonicalTrivia\n  source:     let b = a +wrap 2_u64;\n  marker: ^^^^\n"),
            "{detail}"
        );

    // A gap that stays inside one line is unchanged: the reader is sent to
    // the first byte of the gap, which is where the wrong bytes begin.
    let inline = rejection(
            "spacing.wf",
            b"fn helper(value: u64) -> out: u64 pure {\n  let a = value +wrap 1_u64;\n  let b = a  +wrap 2_u64;\n  return b;\n}\n\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n",
        );
    assert!(
            inline.starts_with(&format!(
                "spacing.wf:3:12: error[FORM-2]: NonCanonicalTrivia\n  source:   let b = a  +wrap 2_u64;\n  marker: {}^^\n",
                " ".repeat(11)
            )),
            "{inline}"
        );
}

/// [EFF-5, REF-4] a repair names a form its reader can write. The callee's
/// clause reads the length of a range the enclosing function forms from its
/// parameter, and no clause of that function can name it: a clause forms no
/// range. So either the call is accepted, that length being the difference of
/// two endpoints the formation captured, or its repair is not to state the
/// callee's clause.
#[test]
fn the_unnamed_length_of_a_formed_range_is_not_repaired_by_a_clause_no_one_can_write() {
    let source = |contract: &str| {
        format!(
            "fn note(part: &[u64], out: &u64) -> result: unit writes(out) contract {{\n  requires part^.len <= 4_u64;\n}} {{\n  set out^ = 1_u64;\n  return unit;\n}}\n\nfn outer(v: &Array<u64, 8>, out: &u64) -> result: unit writes(out){contract} {{\n  note(part: &v^[0_u64..4_u64], out: out);\n  return unit;\n}}\n\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n"
        )
    };
    let stated = source(" contract {\n  requires v^[0_u64..4_u64].len <= 4_u64;\n}");
    let detail = rejection("stated.wf", stated.as_bytes());
    assert!(
        detail.contains("[REL-5]"),
        "no clause names a formed range's length: {detail}"
    );
    let bare = source("");
    if let Err(failure) = compile(
        &[SourceInput::new("bare.wf", bare.as_bytes())],
        CompilerLimits::default(),
    ) {
        let detail = failure.to_string();
        assert!(!detail.contains("state the callee's clause"), "{detail}");
    }
}
