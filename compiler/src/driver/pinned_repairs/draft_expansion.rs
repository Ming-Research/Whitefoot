//! The repairs of the limit on generic expansion [FN-12], judged under the
//! draft's rules [`crate::RuleSet::Draft`]. The repair gives the condition an
//! edit has to reach and three edits. At nine levels of two applications one
//! edit reaches it, whichever of the three it is; at ten levels one edit
//! leaves the declaration rejected and a second one is accepted.

use std::fmt::Write as _;
use std::sync::OnceLock;

use super::RepairPair;

/// What each of the three edits writes for a level's second application of
/// the level `next`.
const EDITS: [fn(usize) -> String; 3] = [
    |next| format!("level{next}::<u8>()"),
    |next| format!("level{next}::<Option<T>>()"),
    |_| "plain()".to_owned(),
];

/// `levels` levels that each apply the next at two wrappers, with the second
/// application of each level in `edited` replaced by `edit`.
fn chain(levels: usize, edited: &[usize], edit: fn(usize) -> String) -> &'static [u8] {
    let mut source = String::new();
    for level in 0..levels {
        let next = level + 1;
        let second = if edited.contains(&level) {
            edit(next)
        } else {
            format!("level{next}::<Box<T>>()")
        };
        let _ = write!(
            source,
            "fn level{level}<T: drop>() -> result: u8 pure {{\n  let left = level{next}::<Option<T>>();\n  let right = {second};\n  return left;\n}}\n\n"
        );
    }
    let _ = write!(
        source,
        "fn level{levels}<T: drop>() -> result: u8 pure {{\n  return 0_u8;\n}}\n\nfn plain() -> result: u8 pure {{\n  return 0_u8;\n}}\n\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n"
    );
    Box::leak(source.into_boxed_str()).as_bytes()
}

fn pair(
    name: &'static str,
    rejected: &'static [u8],
    (target, allowance): (&'static str, &'static str),
    repaired: Vec<&'static [u8]>,
) -> RepairPair {
    RepairPair {
        name,
        rejected,
        rule: "FN-12",
        sentences: Box::leak(Box::new([
            "]: ExpansionBeyondLimit\n",
            target,
            allowance,
            "\n  mechanical_fix: change as many of the listed applications as needed until the argument lists that arrive at this declaration are at most 16 times the open applications left on the way: write an argument that contains none of its writer's parameters, which closes the application; or write the same argument as the writer's other application of that declaration, so that only one type wraps the parameter at that level; or call a function or name a type without generic parameters in its place\n",
        ])),
        repaired: Box::leak(repaired.into_boxed_slice()),
    }
}

pub(super) fn draft_expansion() -> &'static [RepairPair] {
    static PAIRS: OnceLock<Vec<RepairPair>> = OnceLock::new();
    PAIRS.get_or_init(|| {
        let nine = pair(
            "draft-expansion-nine-levels.wf",
            chain(9, &[], EDITS[0]),
            ("\n  declaration: level9\n", "\n  allowance: 288\n"),
            EDITS.iter().map(|edit| chain(9, &[8], *edit)).collect(),
        );
        // Without the edit at level 9, 512 lists arrive at level10 over 19
        // open applications.
        let ten = [
            "draft-expansion-ten-levels-closed.wf",
            "draft-expansion-ten-levels-one-wrapper.wf",
            "draft-expansion-ten-levels-nongeneric.wf",
        ]
        .into_iter()
        .zip(EDITS)
        .map(|(name, edit)| {
            pair(
                name,
                chain(10, &[8], edit),
                ("\n  declaration: level10\n", "\n  allowance: 304\n"),
                vec![chain(10, &[8, 9], edit)],
            )
        });
        std::iter::once(nine).chain(ten).collect()
    })
}
