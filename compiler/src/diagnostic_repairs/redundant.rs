//! The words of the repairs of redundant and decided rejections [DIAG-1,
//! DIAG-5]: a redundant one's name the one deletion the request that deletes
//! redundant source makes [DIAG-3], and then the statements that deletion
//! leaves unreachable [FN-11], which the writer deletes too; a decided
//! condition's name the rewrite no deletion alone makes [OP-5]. A redundant certificate's words
//! are its rejection's, with every other certificate repair's
//! (`semantic::kernel::certificate::rejection::Alternative::words`).

use crate::semantic::kernel::redundancy::{Change, Deletion, Repair};
use crate::syntax::kept_branch::Left;

/// What a redundant rejection's repair deletes, with the source spellings
/// its words name.
#[derive(Clone, Copy, Debug)]
pub(crate) enum RedundantWords<'a> {
    /// The test of an `if` link decided `keep`; `later` for a link after
    /// the first of its chain.
    Test {
        condition: &'a str,
        keep: bool,
        later: bool,
    },
    /// The test of a value `if` link decided `keep`.
    ValueIf { condition: &'a str, keep: bool },
    /// The test of a decided link, which `changes` and `several` say why no
    /// deletion alone repairs, all of them: `several` where the kept branch
    /// leaves the `let` no form it can take, and `competing` the names its
    /// block declares that would be declared twice [TYPE-6]. `later` for a
    /// link after the first of its chain, `value` for a value chain's first
    /// link.
    Decided {
        condition: &'a str,
        keep: bool,
        later: bool,
        value: bool,
        several: bool,
        competing: &'a [&'a str],
        changes: &'a [Change],
    },
    /// An effect-row entry, covered by `covering` or exhibited by no access.
    #[cfg_attr(
        not(test),
        expect(
            dead_code,
            reason = "the request that deletes redundant source is reached only by the compiler's tests"
        )
    )]
    RowEntry {
        entry: &'a str,
        covering: Option<&'a str>,
    },
}

/// The disposition of a condition whose repair is `repair` [DIAG-1, OP-5]
/// and the repair's words, where `left` is what the deletion leaves of the
/// kept branch and `unreachable` spells the statements it leaves unreachable.
pub(crate) fn condition_fix<S>(
    condition: &str,
    repair: &Repair<S>,
    left: &Left,
    unreachable: &[String],
) -> (&'static str, String) {
    let (keep, value) = match repair.deletion {
        Deletion::ResolveValueIf { keep, .. } => (keep, true),
        Deletion::RemoveTest { keep, .. } => (keep, false),
        // No other deletion deletes a test.
        Deletion::RemoveUseBlock { .. } | Deletion::RemoveRowEntry { .. } => (true, false),
    };
    if repair.is_decided(left) {
        let competing = left
            .competing
            .iter()
            .map(String::as_str)
            .collect::<Vec<_>>();
        let words = RedundantWords::Decided {
            condition,
            keep,
            later: left.later,
            value,
            several: left.several,
            competing: &competing,
            changes: &repair.changes,
        };
        return ("decided", redundant_fix(words, unreachable));
    }
    let words = if value {
        RedundantWords::ValueIf { condition, keep }
    } else {
        RedundantWords::Test {
            condition,
            keep,
            later: left.later,
        }
    };
    ("redundant", redundant_fix(words, unreachable))
}

/// The repair's words: the deletion, then each statement it leaves
/// unreachable, by its source spelling.
pub(crate) fn redundant_fix(words: RedundantWords<'_>, unreachable: &[String]) -> String {
    let deletion = match words {
        RedundantWords::Test {
            condition,
            keep: true,
            later: false,
        } => format!(
            "`{condition}` always holds here: delete the test and its else branch and keep the then branch's statements in place"
        ),
        RedundantWords::Test {
            condition,
            keep: false,
            later: false,
        } => format!(
            "`{condition}` never holds here: delete the test and its then branch and keep the else branch's statements in place, or delete the whole statement when it has no else"
        ),
        RedundantWords::Test {
            condition,
            keep: true,
            later: true,
        } => format!(
            "`{condition}` always holds here: delete the test and every later link of the chain, and keep this link's then branch as the chain's final `else` branch"
        ),
        RedundantWords::Test {
            condition,
            keep: false,
            later: true,
        } => format!(
            "`{condition}` never holds here: delete this link and its then branch from the chain and keep the links after it"
        ),
        RedundantWords::ValueIf { condition, keep } => {
            let (kept, dead) = if keep {
                ("then", "else")
            } else {
                ("else", "then")
            };
            format!(
                "`{condition}` {} here: delete the test and its {dead} branch, move the {kept} branch's statements before the first that delivers in front of the `let`, and bind the `let` to the rest: a lone `give`'s value, a lone `if` with an `else` or a lone `match` as the `let`'s value form",
                if keep { "always holds" } else { "never holds" }
            )
        }
        RedundantWords::Decided {
            condition,
            keep,
            later,
            value,
            several,
            competing,
            changes,
        } => decided_fix(condition, keep, later, value, several, competing, changes),
        RedundantWords::RowEntry {
            entry,
            covering: Some(covering),
        } => format!(
            "`{covering}` covers `{entry}`: delete `{entry}` from the row and from the row of the declaration that corresponds to this one in its module, if there is one"
        ),
        RedundantWords::RowEntry {
            entry,
            covering: None,
        } => format!(
            "no access of the body exhibits `{entry}`: delete it from the row and from the row of the declaration that corresponds to the definition"
        ),
    };
    // [GRAM-6] the chained form of what a deleted test leaves.
    let deletion = match words {
        RedundantWords::Test { .. } | RedundantWords::ValueIf { .. } => format!(
            "{deletion}; delete an `else` this leaves with no statements, and write an `else` this leaves holding only an `if` statement as `else if`"
        ),
        RedundantWords::Decided { .. } | RedundantWords::RowEntry { .. } => deletion,
    };
    if unreachable.is_empty() {
        deletion
    } else {
        format!(
            "{deletion}; then delete the statements this leaves unreachable: {}",
            unreachable
                .iter()
                .map(|statement| format!("`{statement}`"))
                .collect::<Vec<_>>()
                .join(", ")
        )
    }
}

/// The words of a decided condition: what deleting its test alone would do,
/// then a step for each, in the order that leaves the earlier join in front of
/// the condition's call and both in front of the kept branch's statements, and
/// the deletion last.
fn decided_fix(
    condition: &str,
    keep: bool,
    later: bool,
    value: bool,
    several: bool,
    competing: &[&str],
    changes: &[Change],
) -> String {
    let (kept, dead) = if keep {
        ("then", "else")
    } else {
        ("else", "then")
    };
    let form = if value { "let" } else { "if" };
    let other = if value { "other " } else { "" };
    let mut losses = Vec::new();
    let mut steps = Vec::new();
    if changes.contains(&Change::EarlierJoin) {
        losses.push("delay the join of a call started before it".to_owned());
        steps.push(
            "in front of the statement that joins that call, name its binding, as `let done = seen;` names `seen`"
                .to_owned(),
        );
    }
    let calls = changes.contains(&Change::LostCall);
    if calls {
        losses.push("lose the call the condition makes".to_owned());
        steps.push(if later {
            format!(
                "write this `else if` as an `else` block that first binds the result of the condition's call, as `let answer = {condition};`, and then tests `answer` in an `if` with this link's branches"
            )
        } else {
            format!("directly in front of the `{form}`, bind the result of the condition's call, as `let answer = {condition};`")
        });
    }
    if several {
        losses.push("leave the `let` no form to take".to_owned());
        steps.push(format!(
            "end the {kept} branch in one statement that delivers on every path, such as a `give`, a `match`, or an `if` whose `else` holds the statements that now follow it"
        ));
    }
    if !competing.is_empty() {
        let names = competing
            .iter()
            .map(|name| format!("`{name}`"))
            .collect::<Vec<_>>()
            .join(", ");
        losses.push(format!("declare {names} twice"));
        steps.push(format!("rename {names} throughout the {kept} branch"));
    }
    let ends = changes.contains(&Change::BlockEnd);
    if ends {
        losses.push(format!(
            "delay the releases and joins at the {kept} branch's end"
        ));
        steps.push(format!(
            "move the {kept} branch's {other}statements in front of the `{form}`{}, and where the branch ended call `release` on each owned binding they declare and still hold and name each other binding of a call they started, as `let done = seen;` names `seen`{}",
            if calls { ", after that binding" } else { "" },
            if value {
                ", with the delivered value bound first where it reads one of them"
            } else {
                ""
            }
        ));
    }
    let bound = if several {
        "that statement"
    } else {
        "what the branch delivers"
    };
    steps.push(format!(
        "delete the test and its {dead} branch{}",
        match (value, ends) {
            (false, _) => String::new(),
            (true, true) => format!(", and bind the `let` to {bound}"),
            (true, false) => {
                format!(", move the {kept} branch's other statements in front of the `let`, and bind the `let` to {bound}")
            }
        }
    ));
    let last = losses.pop().unwrap_or_default();
    let losses = if losses.is_empty() {
        last
    } else {
        format!("{} and {last}", losses.join(", "))
    };
    format!(
        "`{condition}` {} here, and deleting the test alone would {losses}: {}",
        if keep { "always holds" } else { "never holds" },
        steps.join("; then ")
    )
}
