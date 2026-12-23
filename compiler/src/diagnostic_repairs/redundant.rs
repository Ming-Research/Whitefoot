//! The words of the repairs of redundant and decided rejections [DIAG-1,
//! DIAG-5]: a redundant one's name the one deletion the request that deletes
//! redundant source makes [DIAG-3], and then the statements that deletion
//! leaves unreachable [FN-11], which the writer deletes too; a decided
//! condition's name the rewrite no deletion alone makes [OP-5]. A redundant certificate's words
//! are its rejection's, with every other certificate repair's
//! (`semantic::kernel::certificate::rejection::Alternative::words`).
#![cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the new checker's redundant rejections have no consumer outside the compiler's tests until the checker that reports them is built"
    )
)]

/// What a redundant rejection's repair deletes, with the source spellings
/// its words name.
#[derive(Clone, Copy, Debug)]
pub(crate) enum RedundantWords<'a> {
    /// The test of an `if` link decided `keep`; `later` for a link after
    /// the first of its chain.
    Test { condition: &'a str, keep: bool, later: bool },
    /// The test of a value `if` link decided `keep`.
    ValueIf { condition: &'a str, keep: bool },
    /// The test of a decided value `if` link whose kept branch leaves the
    /// `let` no form it can take.
    SeveralDeliveries { condition: &'a str, keep: bool },
    /// The test of a decided link whose kept branch's block, at its end,
    /// releases a binding whose release does work or joins a strand it
    /// started; `value` for a value `if`.
    DelayedBlockEnd { condition: &'a str, keep: bool, value: bool },
    /// The test of a decided link whose condition calls a function; `later`
    /// for a link after the first of its chain, `value` for a value chain's
    /// first link.
    LostCall { condition: &'a str, keep: bool, later: bool, value: bool },
    /// The test of a decided link without which the joining statement of a
    /// call started before the statement that holds the test would come
    /// later; `value` for a value chain's first link.
    EarlierJoin { condition: &'a str, keep: bool, value: bool },
    /// An effect-row entry, covered by `covering` or exhibited by no access.
    RowEntry { entry: &'a str, covering: Option<&'a str> },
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
        } => format!("`{condition}` never holds here: delete this link and its then branch from the chain and keep the links after it"),
        RedundantWords::ValueIf { condition, keep } => {
            let (kept, dead) = if keep { ("then", "else") } else { ("else", "then") };
            format!(
                "`{condition}` {} here: delete the test and its {dead} branch, move the {kept} branch's statements before the first that delivers in front of the `let`, and bind the `let` to the rest: a lone `give`'s value, a lone `if` with an `else` or a lone `match` as the `let`'s value form",
                if keep { "always holds" } else { "never holds" }
            )
        }
        RedundantWords::SeveralDeliveries { condition, keep } => {
            let (kept, dead) = if keep { ("then", "else") } else { ("else", "then") };
            format!(
                "`{condition}` {} here, and deleting the test alone leaves the `let` no form to take: end the {kept} branch in one statement that delivers on every path, such as a `give`, a `match`, or an `if` whose `else` holds the statements that now follow it; then delete the test and its {dead} branch, move the {kept} branch's other statements in front of the `let`, and bind the `let` to that statement",
                if keep { "always holds" } else { "never holds" }
            )
        }
        RedundantWords::DelayedBlockEnd { condition, keep, value } => {
            let (kept, dead) = if keep { ("then", "else") } else { ("else", "then") };
            let (moved, rest) = if value {
                (
                    "other statements in front of the `let`",
                    ", with the delivered value bound first where it reads one of them, and bind the `let` to what the branch delivers",
                )
            } else {
                ("statements in front of the `if`", "")
            };
            format!(
                "`{condition}` {} here, and deleting the test alone would delay the releases and joins at the {kept} branch's end: move the {kept} branch's {moved}, and where the branch ended call `release` on each owned binding they declare and still hold and name each other binding of a call they started, as `let done = seen;` names `seen`{rest}; then delete the test and its {dead} branch",
                if keep { "always holds" } else { "never holds" }
            )
        }
        RedundantWords::LostCall { condition, keep, later, value } => format!(
            "`{condition}` {} here, and deleting the test alone would delete its call: {}, as `let answer = {condition};`, and test `answer` instead; that test can then be deleted alone",
            if keep { "always holds" } else { "never holds" },
            if later {
                "write this `else if` as an `else` block whose first statement binds the call's result"
            } else if value {
                "bind the call's result in front of the `let`"
            } else {
                "bind the call's result in front of the `if`"
            }
        ),
        RedundantWords::EarlierJoin { condition, keep, value } => {
            let (kept, dead) = if keep { ("then", "else") } else { ("else", "then") };
            let rest = if value {
                format!(", moving the {kept} branch's other statements in front of the `let` and binding the `let` to what the branch delivers")
            } else {
                String::new()
            };
            format!(
                "`{condition}` {} here, and deleting the test alone would delay the join of a call started before it: in front of the statement that joins the call, name the call's binding, as `let done = seen;` names `seen`; then delete the test and its {dead} branch{rest}",
                if keep { "always holds" } else { "never holds" }
            )
        }
        RedundantWords::RowEntry {
            entry,
            covering: Some(covering),
        } => format!(
            "`{covering}` covers `{entry}`: delete `{entry}` from the row and from the row of the declaration that corresponds to this one in its module, if there is one"
        ),
        RedundantWords::RowEntry { entry, covering: None } => format!(
            "no access of the body exhibits `{entry}`: delete it from the row and from the row of the declaration that corresponds to the definition"
        ),
    };
    // [GRAM-6] the chained form of what a deleted test leaves.
    let deletion = match words {
        RedundantWords::Test { .. } | RedundantWords::ValueIf { .. } => format!(
            "{deletion}; delete an `else` this leaves with no statements, and write an `else` this leaves holding only an `if` statement as `else if`"
        ),
        RedundantWords::SeveralDeliveries { .. }
        | RedundantWords::DelayedBlockEnd { .. }
        | RedundantWords::LostCall { .. }
        | RedundantWords::EarlierJoin { .. }
        | RedundantWords::RowEntry { .. } => deletion,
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
