//! A range clause of a callee's contract in its caller's names [DIAG-1]: the
//! clause as written, each name its contract binds replaced by the text the
//! call passes for it. A clause's binders are its own; one that a passed
//! text also names is renamed.

use std::collections::BTreeSet;

use crate::diagnostic_repairs::described;

/// The bytes of the character literal `text` starts with, its suffix
/// included [FORM-5].
fn character_literal(text: &str) -> Option<usize> {
    let item = text.strip_prefix('\'')?;
    let length = match item.strip_prefix('\\') {
        Some(escape) if escape.starts_with("u{") => 1 + escape.find('}')? + 1,
        Some(escape) => 1 + escape.chars().next()?.len_utf8(),
        None => item.chars().next()?.len_utf8(),
    };
    let suffix = item[length..].strip_prefix('\'').filter(|suffix| suffix.starts_with('_'))?;
    Some(text.len() - suffix.trim_start_matches(word).len())
}

fn word(character: char) -> bool {
    character.is_ascii_alphanumeric() || character == '_'
}

/// The symbols of a source text with the byte each starts at: a character
/// literal whole, so that what it quotes is never read as source, and every
/// other character alone.
pub(super) fn symbols(text: &str) -> impl Iterator<Item = (usize, &str)> {
    let mut at = 0;
    std::iter::from_fn(move || {
        let rest = &text[at..];
        let length = character_literal(rest).or_else(|| rest.chars().next().map(char::len_utf8))?;
        let start = at;
        at += length;
        Some((start, &rest[..length]))
    })
}

/// The arguments a call's source text writes, in order, each parameter's
/// name with its argument [GRAM-8]: those of its last parentheses.
pub(super) fn arguments(call: &str) -> Vec<(String, String)> {
    let mut depth = 0_usize;
    let mut open = 0;
    let mut last = None;
    for (at, symbol) in symbols(call) {
        match symbol {
            "(" | "[" => {
                if depth == 0 {
                    open = at + 1;
                }
                depth += 1;
            }
            ")" | "]" => {
                depth = depth.saturating_sub(1);
                if depth == 0 && symbol == ")" {
                    last = Some(open..at);
                }
            }
            _ => {}
        }
    }
    let Some(written) = last.map(|range| &call[range]) else {
        return Vec::new();
    };
    let mut arguments = Vec::new();
    let mut add = |text: &str| {
        if let Some((name, argument)) = text.split_once(':') {
            arguments.push((name.trim().to_owned(), argument.trim().to_owned()));
        }
    };
    let mut from = 0;
    let mut depth = 0_i32;
    for (at, symbol) in symbols(written) {
        match symbol {
            "(" | "[" | "<" => depth += 1,
            ")" | "]" | ">" => depth -= 1,
            "," if depth == 0 => {
                add(&written[from..at]);
                from = at + 1;
            }
            _ => {}
        }
    }
    add(&written[from..]);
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

/// `text`, which a postcondition writes, as a requirement writes the same
/// values: `entry(rows)` names there what `rows` does where the body is
/// entered [MSR-3].
pub(super) fn at_entry(text: &str) -> String {
    const FORMER: &str = "entry(";
    let mut plain = String::with_capacity(text.len());
    // Whether each parenthesis still open is an entry former's.
    let mut formers = Vec::new();
    let mut skip = 0;
    let mut within = false;
    for (at, symbol) in symbols(text) {
        if at < skip {
            continue;
        }
        if !within && text[at..].starts_with(FORMER) {
            formers.push(true);
            skip = at + FORMER.len();
            continue;
        }
        within = symbol.starts_with(word);
        let former = match symbol {
            "(" => {
                formers.push(false);
                false
            }
            ")" => formers.pop() == Some(true),
            _ => false,
        };
        if !former {
            plain.push_str(symbol);
        }
    }
    plain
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
    let mut pieces = Vec::new();
    let mut rest = text;
    let mut before = "";
    while let Some(first) = rest.chars().next() {
        let length = character_literal(rest).unwrap_or_else(|| {
            // A run of word characters, or one of others up to a literal.
            symbols(rest)
                .find(|(at, symbol)| symbol.starts_with(word) != word(first) || (*at > 0 && character_literal(symbol).is_some()))
                .map_or(rest.len(), |(at, _)| at)
        });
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
    use super::{arguments, at_entry, referent, respell};

    /// [MSR-3] only the former goes: what it encloses, every other call and
    /// a name that ends in its word stay.
    #[test]
    fn an_entry_read_is_spelled_as_a_requirement_reads_it() {
        for (written, plain) in [
            ("i < entry(rows)^.len", "i < rows^.len"),
            ("entry(rows)^[entry(at)^.len].len", "rows^[at^.len].len"),
            ("entry(rows^[(i + 1_u64)].len)", "rows^[(i + 1_u64)].len"),
            ("reentry(rows)^.len", "reentry(rows)^.len"),
            ("rows^[i].len", "rows^[i].len"),
        ] {
            assert_eq!(at_entry(written), plain);
        }
    }

    #[test]
    fn a_calls_arguments_are_split_at_its_own_commas() {
        let call = "let r = need::<4>(cells: &rows, m: at(i: i, j: j), n: t);";
        let expected = [("cells", "&rows"), ("m", "at(i: i, j: j)"), ("n", "t")]
            .map(|(name, argument)| (name.to_owned(), argument.to_owned()));
        assert_eq!(arguments(call), expected);
        assert_eq!(arguments("need()"), Vec::new());
    }

    /// What a character literal quotes neither ends an argument nor closes
    /// the call.
    #[test]
    fn a_character_literal_is_one_symbol_of_an_argument() {
        for literal in [
            "','_u8", "')'_u8", "'('_u8", "'>'_u8", "'<'_u8", "']'_u8", "'['_u8", "':'_u8", "' '_u8", "'\"'_u8",
            r"'\''_u8", r"'\\'_u8", r"'\u{e9}'_u32",
        ] {
            for (call, expected) in [
                (format!("need(c: {literal}, n: t)"), vec![("c", literal), ("n", "t")]),
                (format!("need(n: t, c: {literal})"), vec![("n", "t"), ("c", literal)]),
                (format!("need(c: {literal}, d: {literal})"), vec![("c", literal), ("d", literal)]),
            ] {
                let expected = expected
                    .into_iter()
                    .map(|(name, argument)| (name.to_owned(), argument.to_owned()))
                    .collect::<Vec<_>>();
                assert_eq!(arguments(&call), expected, "{call}");
            }
        }
    }

    #[test]
    fn a_character_literal_of_a_clause_keeps_its_spelling() {
        let passed = |name: &str, _: bool| match name {
            "a" => Some("'j'_u8".to_owned()),
            "n" | "u" | "e9" | "_u8" => Some("t".to_owned()),
            _ => None,
        };
        for (clause, spelled) in [
            (
                "forall valid(j in 0_u64..n) when r[j] is not Full: r[j] < 'a'_u8, a <= 'n'_u8",
                "forall valid(j in 0_u64..t) when r[j] is not Full: r[j] < 'a'_u8, 'j'_u8 <= 'n'_u8",
            ),
            (r"r[('\n'_u8)] < '\u{e9}'_u32, '\''_u8 < a", r"r[('\n'_u8)] < '\u{e9}'_u32, '\''_u8 < 'j'_u8"),
        ] {
            assert_eq!(respell(clause, &passed), spelled);
        }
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
