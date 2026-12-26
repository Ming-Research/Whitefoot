//! Which grammar a source is read by: the one of the rules it is judged
//! under, whichever rules judged the same bytes before.

use super::check_under;
use crate::{CompilationStage, CompilerLimits, RuleSet, SourceInput};

const MAIN: &str = "
fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";

fn accepted(source: &str, rule_set: RuleSet) -> bool {
    let inputs = [SourceInput::new("grammars.wf", source.as_bytes())];
    match check_under(&inputs, CompilerLimits::default(), rule_set) {
        Ok(()) => true,
        Err(failure) => {
            assert_eq!(failure.stage(), CompilationStage::Parsing, "{failure}");
            false
        }
    }
}

/// A truth operation in a clause is the draft's form, a step that names a
/// scalar fact alone the active one's, and a comparison clause both ones'.
/// Each source keeps each rule set's verdict in either order, so a parse kept
/// for one grammar is never taken for the other.
#[test]
fn a_source_is_read_by_the_grammar_of_its_rules_in_either_order() {
    let truth = format!(
        "fn pick(a: u64, b: u64) -> result: u64 pure contract {{
  requires bor(a < b, a == b);
}} {{
  return b;
}}
{MAIN}"
    );
    let named = format!(
        "fn pick(a: u64, b: u64) -> result: u64 pure contract {{
  requires a < b;
}} {{
  invariant below: a < b;
  invariant again: a <= b {{
    use below;
  }}
  return b;
}}
{MAIN}"
    );
    let shared = format!(
        "fn pick(a: u64, b: u64) -> result: u64 pure contract {{
  requires a < b;
}} {{
  return b;
}}
{MAIN}"
    );
    for (source, active, draft) in [
        (&truth, false, true),
        (&named, true, false),
        (&shared, true, true),
    ] {
        for order in [
            [RuleSet::Active, RuleSet::Draft, RuleSet::Active],
            [RuleSet::Draft, RuleSet::Active, RuleSet::Draft],
        ] {
            for rule_set in order {
                let expected = if rule_set == RuleSet::Active {
                    active
                } else {
                    draft
                };
                assert_eq!(
                    accepted(source, rule_set),
                    expected,
                    "{rule_set:?}:\n{source}"
                );
            }
        }
    }
}
