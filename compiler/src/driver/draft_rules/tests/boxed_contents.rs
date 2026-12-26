//! [TYPE-9, DIAG-5] A bare use of any content that takes only a cell is
//! refused with a repair that names no `move`, which TYPE-9 would refuse in
//! its turn. The pinned pairs hold an array and a window; these are the other
//! forms whose Placement cell is `cell content` [TYPE-12], through each way
//! to reach one.

use super::{MAIN, rejected};
use crate::RuleSet;

#[test]
fn a_bare_use_of_any_cell_content_advises_no_move() {
    let mut wrong = Vec::new();
    for form in ["Array<u8>", "Slots<u8>", "Ring<u8>", "Segments<u8>", "Paged<u8>"] {
        for (parameter, place) in [
            (format!("cell: &{form}"), "cell^"),
            (format!("cell: &Box<{form}>"), "cell^.inner"),
            (format!("cell: &Holder<{form}>"), "cell^.data.inner"),
        ] {
            let source = format!(
                "struct Holder<T: drop> {{\n  data: Box<T>;\n}}\n\nfn read({parameter}) -> result: unit reads(cell) {{\n  let copied = {place};\n  return unit;\n}}\n{MAIN}"
            );
            for (rules, rule) in [(RuleSet::Active, "OWN-1"), (RuleSet::Draft, "OWN-16")] {
                let (failure, at) = rejected(&source, rules);
                let text = failure.to_string();
                if failure.rule_id() != Some(rule)
                    || at != place
                    || text.contains("`move ")
                    || !text.contains("keep the value in its box")
                {
                    wrong.push(format!("{form} at `{place}` under {rules:?}: {text}"));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{} wrong:\n{}", wrong.len(), wrong.join("\n"));
}
