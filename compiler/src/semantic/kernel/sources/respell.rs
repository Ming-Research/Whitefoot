//! A range clause of a callee's contract in its caller's names [DIAG-1]: the
//! clause as written, each name its contract binds replaced by the text the
//! call passes for it. A clause's binders are its own; one that a passed
//! text also names is renamed.

use std::collections::BTreeSet;

use crate::diagnostic_repairs::described;

/// The arguments a call's source text writes, in order, each parameter's
/// name with its argument [GRAM-8].
pub(super) fn arguments(call: &str) -> Vec<(String, String)> {
    let Some(end) = call.rfind(')') else {
        return Vec::new();
    };
    let mut depth = 0_usize;
    let mut start = None;
    for (at, character) in call[..=end].char_indices().rev() {
        match character {
            ')' | ']' => depth += 1,
            '(' | '[' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    start = Some(at + 1);
                    break;
                }
            }
            _ => {}
        }
    }
    let Some(start) = start else {
        return Vec::new();
    };
    let mut arguments = Vec::new();
    let mut from = start;
    let mut depth = 0_i32;
    for (at, character) in call[..=end].char_indices().filter(|(at, _)| *at >= start) {
        match character {
            '(' | '[' | '<' => depth += 1,
            ')' | ']' | '>' if at < end => depth -= 1,
            _ => {}
        }
        if at == end || (character == ',' && depth == 0) {
            if let Some((name, argument)) = call[from..at].split_once(':') {
                arguments.push((name.trim().to_owned(), argument.trim().to_owned()));
            }
            from = at + 1;
        }
    }
    arguments
}

/// The text of the place `parameter^` where the argument is `argument`: the
/// place a borrow names, or the referent of a reference.
pub(super) fn referent(argument: &str) -> String {
    let argument = argument.strip_prefix("move ").unwrap_or(argument);
    match argument.strip_prefix('&') {
        // No suffix follows the range a borrow selects.
        Some(place) if place.contains("..") => described(&format!("the range {place}")),
        Some(place) => place.trim().to_owned(),
        None => format!("{argument}^"),
    }
}

/// One piece of a source text.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Piece<'t> {
    /// A name read as a value, and whether `^` follows it.
    Name(&'t str, bool),
    Other(&'t str),
}

/// The pieces of `text`: a field, a variant, a row, a qualified name and a
/// literal are no names read as values.
fn pieces(text: &str) -> Vec<Piece<'_>> {
    let word = |character: char| character.is_ascii_alphanumeric() || character == '_';
    let mut pieces = Vec::new();
    let mut rest = text;
    let mut before = "";
    while let Some(first) = rest.chars().next() {
        let length = if word(first) {
            rest.find(|character| !word(character)).unwrap_or(rest.len())
        } else {
            rest.find(word).unwrap_or(rest.len())
        };
        let (piece, after) = rest.split_at(length);
        let field = before.ends_with('.') && !before.ends_with("..");
        let value = (first.is_ascii_lowercase() || first == '_')
            && !field
            && !before.ends_with("::")
            && !after.starts_with('(')
            && !after.starts_with("::");
        pieces.push(if value { Piece::Name(piece, after.starts_with('^')) } else { Piece::Other(piece) });
        before = piece;
        rest = after;
    }
    pieces
}

/// The binders `text`, a range clause, declares: each name `in` follows.
fn binders(text: &str) -> BTreeSet<String> {
    let pieces = pieces(text);
    pieces
        .windows(3)
        .filter_map(|three| match three {
            [Piece::Name(name, false), Piece::Other(" "), Piece::Name("in", false)] => Some((*name).to_owned()),
            _ => None,
        })
        .collect()
}

/// `clause` with every name `replacement` answers replaced by its answer: it
/// is asked for a name and whether the text reads through it with `^`,
/// which the answer then stands for as well. A binder an answer also names
/// is renamed.
pub(super) fn respell(clause: &str, replacement: &dyn Fn(&str, bool) -> Option<String>) -> String {
    let own = binders(clause);
    let mut named = BTreeSet::new();
    let mut taken = own.clone();
    for piece in pieces(clause) {
        if let Piece::Name(name, through) = piece
            && !own.contains(name)
        {
            taken.insert(name.to_owned());
            let answer = replacement(name, through).unwrap_or_default();
            for piece in pieces(&answer) {
                if let Piece::Name(name, _) = piece {
                    named.insert(name.to_owned());
                }
            }
        }
    }
    taken.extend(named.iter().cloned());
    let fresh = |name: &str| {
        (1_u32..)
            .map(|count| format!("{name}{count}"))
            .find(|candidate| !taken.contains(candidate))
            .unwrap_or_else(|| name.to_owned())
    };
    let mut text = String::with_capacity(clause.len());
    let mut skipping = false;
    for piece in pieces(clause) {
        match piece {
            Piece::Name(name, _) if own.contains(name) => {
                text.push_str(&if named.contains(name) { fresh(name) } else { name.to_owned() });
            }
            Piece::Name(name, through) => match replacement(name, through) {
                Some(answer) => {
                    text.push_str(&answer);
                    skipping = through;
                }
                None => text.push_str(name),
            },
            Piece::Other(other) => {
                text.push_str(if skipping { other.strip_prefix('^').unwrap_or(other) } else { other });
                skipping = false;
            }
        }
    }
    text
}

#[cfg(test)]
mod tests {
    use super::{arguments, referent, respell};

    #[test]
    fn a_calls_arguments_are_split_at_its_own_commas() {
        let call = "let r = need::<4>(cells: &rows, m: at(i: i, j: j), n: t);";
        let expected = [("cells", "&rows"), ("m", "at(i: i, j: j)"), ("n", "t")]
            .map(|(name, argument)| (name.to_owned(), argument.to_owned()));
        assert_eq!(arguments(call), expected);
        assert_eq!(arguments("need()"), Vec::new());
    }

    #[test]
    fn a_clause_takes_the_names_of_its_caller() {
        let respelled = |clause: &str, passed: &[(&str, &str)]| {
            respell(clause, &|name, through| {
                let (_, argument) = passed.iter().find(|(parameter, _)| *parameter == name)?;
                Some(if through { referent(argument) } else { (*argument).to_owned() })
            })
        };
        let clause = "forall valid(j in 0_u64..m) when cells^[j].m is not Full: cells^[j].m < m";
        for (passed, spelled) in [
            (
                [("cells", "rows"), ("m", "t")],
                "forall valid(j in 0_u64..t) when rows^[j].m is not Full: rows^[j].m < t",
            ),
            (
                [("cells", "&rows"), ("m", "4_u64")],
                "forall valid(j in 0_u64..4_u64) when rows[j].m is not Full: rows[j].m < 4_u64",
            ),
            // The caller's own `j` is not the clause's.
            (
                [("cells", "&rows^[j]"), ("m", "j")],
                "forall valid(j1 in 0_u64..j) when rows^[j][j1].m is not Full: rows^[j][j1].m < j",
            ),
        ] {
            assert_eq!(respelled(clause, &passed), spelled);
        }
    }
}
