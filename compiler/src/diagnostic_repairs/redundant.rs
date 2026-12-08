//! The words of the repairs of redundant rejections [DIAG-1, DIAG-5]: each
//! names the one deletion the request that deletes redundant source makes
//! [DIAG-3], and then the statements that deletion leaves unreachable
//! [FN-11], which the writer deletes too.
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
    /// A local invariant's certificate, whose target is derived without it.
    UseBlock { invariant: &'a str },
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
                "`{condition}` {} here: delete the test and its {dead} branch, move the {kept} branch's statements before the first that delivers in front of the `let`, and bind the `let` to the rest: a lone `give`'s value, a lone `if` with an `else` or a lone `match` as the `let`'s value form, or an `if` chain whose then branches never continue with the statements after it moved to the end of its final `else`, or written as its `else` where the chain has none",
                if keep { "always holds" } else { "never holds" }
            )
        }
        RedundantWords::UseBlock { invariant } => format!(
            "the invariant `{invariant}` is derived without its certificate: delete its `use` steps and their braces and end the invariant with `;`"
        ),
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
        RedundantWords::UseBlock { .. } | RedundantWords::RowEntry { .. } => deletion,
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
