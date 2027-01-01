//! The text of a range clause where an instance of it is owed [REL-3,
//! REL-6]. A range clause's goal is over bound variables, which no value of
//! the state stands for, so its text is the written clause's: at a call each
//! parameter of the callee is replaced by the argument passed for it, and
//! each name the callee's contract defines by what it is defined as [REL-1],
//! or, where that is too long to write out, by words that name it.

use std::collections::{HashMap, HashSet};

use crate::diagnostic_repairs::{DESCRIBED_OPEN, described};
use crate::semantic::kernel::relation::Meaning;

/// The words of a relation that name nothing.
const WORDS: &[&str] = &[
    "forall",
    "in",
    "when",
    "is",
    "not",
    "band",
    "bor",
    "bxor",
    "bnot",
    "entry",
    "unchanged",
    "move",
];

/// The bytes a definition's expansion is written out to: a longer one, and
/// one that uses a longer one, is named instead.
const DEFINITION_BOUND: usize = 1_000;

/// The bytes of the character literal `text` starts with, its suffix
/// included [FORM-5].
fn character_literal(text: &str) -> Option<usize> {
    let item = text.strip_prefix('\'')?;
    let length = match item.strip_prefix('\\') {
        Some(escape) if escape.starts_with("u{") => 1 + escape.find('}')? + 1,
        Some(escape) => 1 + escape.chars().next()?.len_utf8(),
        None => item.chars().next()?.len_utf8(),
    };
    let suffix = item[length..]
        .strip_prefix('\'')
        .filter(|suffix| suffix.starts_with('_'))?;
    let word = |character: char| character.is_ascii_alphanumeric() || character == '_';
    Some(text.len() - suffix.trim_start_matches(word).len())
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

/// One name written in a relation's text, with its bytes there.
struct Name<'t> {
    start: usize,
    end: usize,
    text: &'t str,
}

/// The names in `text` a value or a place can begin with, in order: no
/// member after a `.`, no label of a call's argument, no name of a function,
/// of a variant or of the clause itself.
fn names(text: &str) -> Vec<Name<'_>> {
    let bytes = text.as_bytes();
    let word = |byte: u8| byte.is_ascii_alphanumeric() || byte == b'_';
    let mut found = Vec::new();
    let mut depth = 0_usize;
    let mut at = 0;
    while at < bytes.len() {
        match bytes[at] {
            b'\'' => {
                at += character_literal(&text[at..]).unwrap_or(1);
                continue;
            }
            b'(' | b'[' => depth += 1,
            b')' | b']' => depth = depth.saturating_sub(1),
            byte if word(byte) => {
                let start = at;
                while at < bytes.len() && word(bytes[at]) {
                    at += 1;
                }
                let before = text[..start].trim_end();
                let after = text[at..].trim_start();
                let member = text[..start].ends_with('.') && !text[..start].ends_with("..");
                let label = depth > 0
                    && before.ends_with(['(', ','])
                    && after.starts_with(':')
                    && !after.starts_with("::");
                let named = &text[start..at];
                if !byte.is_ascii_digit()
                    && !byte.is_ascii_uppercase()
                    && !member
                    && !label
                    && !before.ends_with("::")
                    && !after.starts_with(['(', '{'])
                    && !after.starts_with("::")
                    && !WORDS.contains(&named)
                {
                    found.push(Name {
                        start,
                        end: at,
                        text: named,
                    });
                }
                continue;
            }
            _ => {}
        }
        at += 1;
    }
    found
}

/// For each place `text` writes from the name `name`, the members it selects;
/// `None` for one that goes on to a `^` or a subscript.
pub(super) fn places_of<'t>(text: &'t str, name: &str) -> Vec<Option<Vec<&'t str>>> {
    let word = |character: char| !(character.is_ascii_alphanumeric() || character == '_');
    let members = |mut rest: &'t str| {
        let mut found = Vec::new();
        while let Some(member) = rest
            .strip_prefix('.')
            .filter(|member| !member.starts_with('.'))
        {
            let end = member.find(word).unwrap_or(member.len());
            found.push(&member[..end]);
            rest = &member[end..];
        }
        (!rest.starts_with(['^', '['])).then_some(found)
    };
    let written = names(text)
        .into_iter()
        .filter(|written| written.text == name);
    written
        .map(|written| members(&text[written.end..]))
        .collect()
}

/// Whether no place `text` writes ends at a member other than a measure: a
/// struct's field is no range term outside an element [REL-1].
pub(super) fn range_terms(text: &str) -> bool {
    let word = |character: char| !(character.is_ascii_alphanumeric() || character == '_');
    names(text).into_iter().all(|name| {
        let mut rest = &text[name.end..];
        let mut last = None;
        loop {
            if let Some(after) = rest.strip_prefix('^') {
                rest = after;
            } else if let Some(member) = rest
                .strip_prefix('.')
                .filter(|member| !member.starts_with('.'))
            {
                let end = member.find(word).unwrap_or(member.len());
                last = Some(&member[..end]);
                rest = &member[end..];
            } else {
                break;
            }
        }
        rest.starts_with('[') || matches!(last, None | Some("len" | "cap" | "bytes"))
    })
}

/// The variables the range clause `text` binds.
pub(super) fn bound_names(text: &str) -> Vec<&str> {
    let bound = names(text)
        .into_iter()
        .filter(|name| text[name.end..].starts_with(" in "));
    bound.map(|name| name.text).collect()
}

/// The names `text` reads that its own binders do not bind.
pub(in crate::semantic::kernel) fn free_names(text: &str) -> Vec<&str> {
    let bound = bound_names(text);
    names(text)
        .into_iter()
        .map(|name| name.text)
        .filter(|name| !bound.contains(name))
        .collect()
}

/// The name of the range clause `text`.
pub(super) fn clause_name(text: &str) -> Option<&str> {
    text.trim_start()
        .strip_prefix("forall ")?
        .split_once('(')
        .map(|(name, _)| name.trim())
}

/// The parts of `text` between its separators `separator` outside every
/// bracket, string, character literal and description.
fn parts<'t>(text: &'t str, separator: &str) -> Vec<&'t str> {
    let mut depth = 0_usize;
    let mut quoted = false;
    let mut start = 0;
    let mut parts = Vec::new();
    let mut previous = "";
    for (at, symbol) in symbols(text) {
        match symbol {
            "\"" if previous != "\\" => quoted = !quoted,
            _ if quoted => {}
            "(" | "[" | "{" | "\u{2039}" => depth += 1,
            "<" if previous == ":" => depth += 1,
            ">" if previous != " "
                && depth > 0
                && text[..at]
                    .rfind("::<")
                    .is_some_and(|open| !text[open..at].contains('>')) =>
            {
                depth -= 1;
            }
            ")" | "]" | "}" | "\u{203a}" => depth = depth.saturating_sub(1),
            ":" if separator == ":" && (previous == ":" || text[at + 1..].starts_with(':')) => {}
            _ if symbol == separator && depth == 0 => {
                parts.push(text[start..at].trim());
                start = at + symbol.len();
            }
            _ => {}
        }
        previous = symbol;
    }
    parts.push(text[start..].trim());
    parts
}

/// The items of the list `text`, as a `return` writes its results.
pub(in crate::semantic::kernel) fn items(text: &str) -> Vec<&str> {
    parts(text, ",")
}

/// The label and the text of each argument of the call written `call`
/// [GRAM-2]: a label is the name of the parameter it is passed for.
pub(in crate::semantic::kernel) fn arguments(call: &str) -> Option<Vec<(&str, &str)>> {
    let inside = call.trim_end().strip_suffix(')')?;
    let open = parts_open(inside)?;
    let list = inside[open + 1..].trim();
    if list.is_empty() {
        return Some(Vec::new());
    }
    parts(list, ",")
        .into_iter()
        .map(|argument| {
            argument
                .split_once(':')
                .map(|(label, text)| (label.trim(), text.trim()))
        })
        .collect()
}

/// Where the parenthesis opens that a call's last one closes, `inside` being
/// the call's text before that one.
fn parts_open(inside: &str) -> Option<usize> {
    let mut depth = 0_usize;
    let mut quoted = false;
    let mut open = None;
    let mut previous = "";
    for (at, symbol) in symbols(inside) {
        match symbol {
            "\"" if previous != "\\" => quoted = !quoted,
            _ if quoted => {}
            "(" => {
                if depth == 0 {
                    open = Some(at);
                }
                depth += 1;
            }
            ")" => depth = depth.saturating_sub(1),
            _ => {}
        }
        previous = symbol;
    }
    (depth > 0).then_some(open).flatten()
}

/// Whether a selection can be written after `text`: it is a path.
pub(in crate::semantic::kernel) fn is_path(text: &str) -> bool {
    text.starts_with(|first: char| first.is_ascii_alphabetic() || first == '_')
        && !text.contains([' ', '(', '{', '"'])
}

/// `text`, a relation written in a loop's header, with `element` written
/// wherever it reads the loop's binder.
pub(crate) fn at_element(text: &str, binder: &str, element: &str) -> String {
    at_call(text, &[], &[(binder, element)]).0
}

/// What `text`, a relation of a callee's contract, reads at a call that
/// passes `arguments`: `meanings` are the names of the contract's own scope,
/// each with what it stands for. A bound variable an argument also names
/// gets a name of its own, so that the argument keeps its meaning. Also
/// whether a definition it names is past [`DEFINITION_BOUND`].
pub(in crate::semantic::kernel) fn at_call(
    text: &str,
    meanings: &[(String, Meaning)],
    arguments: &[(&str, &str)],
) -> (String, bool) {
    let constants = meanings.iter().filter_map(|(_, meaning)| match meaning {
        Meaning::Constant(Some(text)) => Some(text.as_str()),
        _ => None,
    });
    let written = arguments
        .iter()
        .map(|&(_, argument)| argument)
        .chain(constants);
    let taken = written
        .flat_map(names)
        .map(|name| name.text)
        .collect::<Vec<_>>();
    let renamed = bound_names(text)
        .into_iter()
        .filter(|bound| taken.contains(bound))
        .map(|bound| {
            let mut fresh = format!("{bound}_inner");
            while taken.contains(&fresh.as_str()) {
                fresh.push_str("_inner");
            }
            (bound, fresh)
        })
        .collect::<Vec<_>>();
    let arguments = renamed
        .iter()
        .map(|(bound, fresh)| (*bound, fresh.as_str()))
        .chain(arguments.iter().copied())
        .collect::<Vec<_>>();
    Substitution {
        meanings,
        arguments: &arguments,
        definitions: HashMap::new(),
    }
    .substituted(text)
}

/// `text`, a type's invariant over `binder`, with each field it reads of the
/// binder as `operand` gives it, a construction's operand by its label; `None`
/// where the binder is read whole.
pub(in crate::semantic::kernel) fn over_fields<'o>(
    text: &str,
    meanings: &[(String, Meaning)],
    binder: &str,
    operand: &dyn Fn(&str) -> Option<&'o str>,
) -> Option<String> {
    let word = |byte: &u8| byte.is_ascii_alphanumeric() || *byte == b'_';
    let used = names(text)
        .into_iter()
        .map(|name| name.text)
        .collect::<Vec<_>>();
    // Each field gets a name of its own in place of the binder's selection.
    let mut fields: Vec<(String, &str)> = Vec::new();
    let mut flat = String::with_capacity(text.len());
    let mut from = 0;
    for name in names(text).into_iter().filter(|name| name.text == binder) {
        let rest = &text[name.end..];
        let selected = rest.strip_prefix('^').unwrap_or(rest).strip_prefix('.')?;
        let field = &selected[..selected.bytes().take_while(word).count()];
        let below = &selected[field.len()..];
        let given = operand(field)?;
        let mut fresh = format!("{binder}_{field}");
        while used.contains(&fresh.as_str()) {
            fresh.push('_');
        }
        flat.push_str(&text[from..name.start]);
        flat.push_str(&fresh);
        from = text.len() - below.len();
        fields.push((fresh, given));
    }
    flat.push_str(&text[from..]);
    let arguments = fields
        .iter()
        .map(|(name, given)| (name.as_str(), *given))
        .collect::<Vec<_>>();
    Some(at_call(&flat, meanings, &arguments).0)
}

/// The writing of one text of a contract at a call.
struct Substitution<'t> {
    meanings: &'t [(String, Meaning)],
    arguments: &'t [(&'t str, &'t str)],
    /// What each definition is written as, and whether it is past the bound,
    /// written once however often it is named; `None` while it is written.
    definitions: HashMap<&'t str, Option<(String, bool)>>,
}

impl<'t> Substitution<'t> {
    /// What the name `name`, defined as `definition`, is written as.
    fn definition(&mut self, name: &'t str, definition: &'t str) -> (String, bool) {
        if let Some(written) = self.definitions.get(name) {
            return written
                .clone()
                .unwrap_or_else(|| (described("a value the contract defines"), false));
        }
        self.definitions.insert(name, None);
        let (expansion, past) = self.substituted(definition);
        let written = if past || expansion.len() > DEFINITION_BOUND {
            (
                described(&format!(
                    "the value {name} that the callee's contract defines"
                )),
                true,
            )
        } else {
            (expansion, false)
        };
        self.definitions.insert(name, Some(written.clone()));
        written
    }

    fn substituted(&mut self, text: &str) -> (String, bool) {
        let (meanings, arguments) = (self.meanings, self.arguments);
        let mut past = false;
        let mut written = String::with_capacity(text.len());
        let mut from = 0;
        for name in names(text) {
            // A selection already written with the name before it.
            if name.start < from {
                continue;
            }
            let rest = &text[name.end..];
            let mut end = name.end;
            // A value that is a whole subscript or a whole argument needs no
            // parentheses there.
            let before = &text[..name.start];
            let alone = before.ends_with('[') && rest.starts_with(']')
                || before.ends_with(['(', ' '])
                    && before.trim_end().ends_with(['(', ','])
                    && rest.starts_with([',', ')']);
            let factor = |value: String| {
                if alone {
                    value
                } else {
                    super::payloads::grouped(value)
                }
            };
            let value = if let Some((_, argument)) =
                arguments.iter().find(|(label, _)| *label == name.text)
            {
                match argument.strip_prefix('&') {
                    Some(place) => {
                        // The parameter's referent is the place the argument
                        // names. A slice's is a run of elements no path names,
                        // but its length and its elements have a text of
                        // their own.
                        if rest.starts_with('^') {
                            end += 1;
                        }
                        match slice(place) {
                            None => place.to_owned(),
                            Some((from, (low, high))) => {
                                let below = &text[end..];
                                let element = below
                                    .strip_prefix('[')
                                    .and_then(|inside| Some(&inside[..closing(inside)?]));
                                if below.starts_with(".len") && !below[4..].starts_with(is_word) {
                                    end += 4;
                                    factor(if low == "0_u64" {
                                        high.to_owned()
                                    } else {
                                        let (high, low) = (
                                            high.to_owned(),
                                            super::payloads::grouped(low.to_owned()),
                                        );
                                        format!("{high} - {low}")
                                    })
                                } else if let Some(offset) =
                                    element.filter(|offset| !offset.contains(".."))
                                {
                                    end += offset.len() + 2;
                                    let (offset, long) = self.substituted(offset);
                                    past |= long;
                                    if low == "0_u64" {
                                        format!("{from}[{offset}]")
                                    } else {
                                        let grouped = super::payloads::grouped;
                                        format!(
                                            "{from}[{} + {}]",
                                            grouped(low.to_owned()),
                                            grouped(offset)
                                        )
                                    }
                                } else {
                                    described(&format!("the slice {place}"))
                                }
                            }
                        }
                    }
                    None => {
                        let argument = argument.strip_prefix("move ").unwrap_or(argument);
                        if is_path(argument)
                            || !rest.starts_with(['^', '.', '['])
                            || rest.starts_with("..")
                        {
                            factor(argument.to_owned())
                        } else {
                            described(&format!("the argument {argument}"))
                        }
                    }
                }
            } else if let Some((noted, meaning)) =
                meanings.iter().find(|(noted, _)| noted == name.text)
            {
                match meaning {
                    Meaning::Define(definition) => {
                        let (value, long) = self.definition(noted, definition);
                        past |= long;
                        factor(value)
                    }
                    Meaning::Constant(Some(literal)) => literal.clone(),
                    Meaning::Constant(None) => described("a const argument of the call"),
                }
            } else {
                continue;
            };
            written.push_str(&text[from..name.start]);
            written.push_str(&value);
            from = end;
        }
        written.push_str(&text[from..]);
        (written, past)
    }
}

/// The declarations that state the callee's range clause `clause` in the
/// contract of the function that passes `arguments`: each definition of
/// `meanings` the clause names, with those it names, ahead of what uses it,
/// and then the requirement, each parameter of the callee replaced by its
/// argument. `None` where one of them reads a parameter that is not one of
/// `restating`, those whose arguments say the same in the caller's contract,
/// or names what the caller cannot write, or where a definition's name is one
/// of `taken`.
pub(super) fn restated(
    clause: &str,
    meanings: &[(String, Meaning)],
    arguments: &[(&str, &str)],
    restating: &[&str],
    taken: &[&str],
) -> Option<Vec<String>> {
    let constants = meanings
        .iter()
        .filter(|(_, meaning)| matches!(meaning, Meaning::Constant(_)))
        .cloned()
        .collect::<Vec<_>>();
    let mut definitions = Vec::new();
    let mut seen = HashSet::new();
    // Each entry is a text to read and, once what it names is listed, the
    // definition it is.
    let mut pending = vec![(clause, None::<&str>, false)];
    while let Some((text, name, listed)) = pending.pop() {
        if listed {
            if let Some(name) = name {
                definitions.push((name, text));
            }
            continue;
        }
        if name.is_some_and(|name| !seen.insert(name)) {
            continue;
        }
        pending.push((text, name, true));
        let bound = bound_names(text);
        for read in free_names(text)
            .into_iter()
            .rev()
            .filter(|read| !bound.contains(read))
        {
            if arguments.iter().any(|(label, _)| *label == read) {
                if !restating.contains(&read) {
                    return None;
                }
            } else {
                match meanings.iter().find(|(noted, _)| noted == read) {
                    Some((noted, Meaning::Define(definition))) => {
                        pending.push((definition, Some(noted), false));
                    }
                    Some((_, Meaning::Constant(Some(_)))) => {}
                    _ => return None,
                }
            }
        }
    }
    let mut declarations = Vec::with_capacity(definitions.len() + 1);
    for (name, definition) in definitions {
        if taken.contains(&name) {
            return None;
        }
        declarations.push(format!(
            "define {name} = {};",
            at_call(definition, &constants, arguments).0
        ));
    }
    declarations.push(format!(
        "requires {};",
        at_call(clause, &constants, arguments).0
    ));
    declarations
        .iter()
        .all(|declaration| !declaration.contains(DESCRIBED_OPEN))
        .then_some(declarations)
}

/// `text`, which a postcondition writes, as a requirement writes the same
/// values: `entry(rows)` names there what `rows` does where the body is
/// entered [MSR-3].
pub(super) fn at_entry(text: &str) -> String {
    const FORMER: &str = "entry(";
    let word = |character: char| character.is_ascii_alphanumeric() || character == '_';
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

/// Where the last selection of `place` is a range [REF-4]: the place it
/// selects from, and the range's two ends.
pub(super) fn slice(place: &str) -> Option<(&str, (&str, &str))> {
    let mut depth = 0_usize;
    let mut last = None;
    for (at, character) in place.char_indices() {
        match character {
            '[' => {
                if depth == 0 {
                    last = Some(at);
                }
                depth += 1;
            }
            ']' => depth = depth.saturating_sub(1),
            _ => {}
        }
    }
    let inside = place[last? + 1..].strip_suffix(']')?;
    let (low, high) = inside.split_once("..")?;
    Some((&place[..last?], (low.trim(), high.trim())))
}

/// Where the bracket closes that opens just before `inside`.
fn closing(inside: &str) -> Option<usize> {
    let mut depth = 0_usize;
    for (at, symbol) in symbols(inside) {
        match symbol {
            "[" => depth += 1,
            "]" if depth == 0 => return Some(at),
            "]" => depth -= 1,
            _ => {}
        }
    }
    None
}

fn is_word(character: char) -> bool {
    character.is_ascii_alphanumeric() || character == '_'
}

/// The conclusion numbered `ordinal` of the range clause `clause`, which has
/// `count`; `None` where the text does not write that many, as where one
/// written equality is formed as the equalities of its parts.
pub(super) fn conclusion(clause: &str, ordinal: usize, count: usize) -> Option<String> {
    let [_, conclusions] = parts(clause, ":").try_into().ok()?;
    let conclusions = parts(conclusions, ",");
    (conclusions.len() == count)
        .then(|| conclusions.get(ordinal).map(|text| (*text).to_owned()))
        .flatten()
}

/// The place before `subscript` in the place `whole`, which writes `later`
/// subscripts after it; `None` where `whole` is no one place, so that what
/// stands before the subscript may be part of another expression.
pub(super) fn subscripted_base<'t>(
    whole: &'t str,
    subscript: &str,
    later: usize,
) -> Option<&'t str> {
    let whole = whole.strip_prefix('&').unwrap_or(whole);
    // Where each outermost subscript starts and ends.
    let (mut depth, mut start, mut subscripts) = (0_usize, 0, Vec::new());
    for (at, symbol) in symbols(whole) {
        match symbol {
            "[" => {
                if depth == 0 {
                    start = at;
                }
                depth += 1;
            }
            "]" => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    subscripts.push(start..at + 1);
                }
            }
            _ if depth > 0 => {}
            _ if symbol
                .chars()
                .all(|part| part.is_alphanumeric() || matches!(part, '_' | '.' | '^')) => {}
            _ => return None,
        }
    }
    let own = subscripts.len().checked_sub(later + 1)?;
    let own = subscripts[own].clone();
    (whole[own.clone()] == *subscript && own.start > 0).then(|| &whole[..own.start])
}

#[cfg(test)]
mod tests {
    use super::{
        Meaning, arguments, at_entry, conclusion, free_names, over_fields, subscripted_base,
    };

    fn at_call(text: &str, meanings: &[(String, Meaning)], call: &str) -> String {
        super::at_call(
            text,
            meanings,
            &arguments(call).expect("the call's arguments are read"),
        )
        .0
    }

    /// `d0 = n + n`, then each `dN = dN-1 + dN-1`, `size` in all.
    fn doubled(size: usize) -> Vec<(String, Meaning)> {
        (0..size)
            .map(|index| {
                let before = if index == 0 {
                    "n".to_owned()
                } else {
                    format!("d{}", index - 1)
                };
                (
                    format!("d{index}"),
                    Meaning::Define(format!("{before} + {before}")),
                )
            })
            .collect()
    }

    #[test]
    fn a_definition_past_the_bound_is_named_and_not_written_out() {
        let written = |size: usize| {
            let clause = format!("forall small(k in 0_u64..n): k < d{}", size - 1);
            at_call(&clause, &doubled(size), "need(n: m)")
        };
        assert_eq!(
            written(2),
            "forall small(k in 0_u64..m): k < ((m + m) + (m + m))"
        );
        let named = |last: usize| {
            format!(
                "forall small(k in 0_u64..m): k < \u{2039}the value d{last} that the callee's contract defines\u{203a}"
            )
        };
        assert_eq!(written(9), named(8));
        assert_eq!(written(40), named(39));
    }

    #[test]
    fn a_clause_is_restated_with_the_definitions_it_names_first() {
        let meanings = [
            ("total", Meaning::Define("low + low".to_owned())),
            ("low", Meaning::Define("first + most".to_owned())),
            ("most", Meaning::Constant(Some("4_u64".to_owned()))),
        ]
        .map(|(name, meaning)| (name.to_owned(), meaning));
        let restated = |restating: &[&str], taken: &[&str]| {
            let passed = arguments("need(first: n)").expect("the call's arguments are read");
            super::restated(
                "forall all(k in 0_u64..total): k < first",
                &meanings,
                &passed,
                restating,
                taken,
            )
        };
        assert_eq!(
            restated(&["first"], &[]),
            Some(vec![
                "define low = n + 4_u64;".to_owned(),
                "define total = low + low;".to_owned(),
                "requires forall all(k in 0_u64..total): k < n;".to_owned(),
            ])
        );
        assert_eq!(restated(&[], &[]), None);
        assert_eq!(restated(&["first"], &["low"]), None);
    }

    #[test]
    fn an_invariant_reads_the_operands_of_a_construction() {
        let meanings = [("n".to_owned(), Meaning::Constant(Some("m".to_owned())))];
        let at = |text: &str, construct: &str| {
            let operands = arguments(construct).expect("the operands are read");
            let operand = |field: &str| {
                operands
                    .iter()
                    .find(|(label, _)| *label == field)
                    .map(|(_, text)| *text)
            };
            over_fields(text, &meanings, "it", &operand)
        };
        let same = "it.first == it.second";
        assert_eq!(
            at(same, "Same<u8>(first: x, second: 1_u8)").as_deref(),
            Some("x == 1_u8")
        );
        assert_eq!(
            at("it.part.value <= n", "Within(part: move p)").as_deref(),
            Some("p.value <= m")
        );
        assert_eq!(at("it == it", "Same<Bool>(first: x, second: y)"), None);
        let range = "forall low(k in 0_u64..n): it^.cells[k] <= it^.top";
        assert_eq!(
            at(range, "Row(cells: k, top: 3_u64)").as_deref(),
            Some("forall low(k_inner in 0_u64..m): k[k_inner] <= 3_u64")
        );
    }

    #[test]
    fn a_clause_reads_the_arguments_of_the_call() {
        let small = "forall small(k in 0_u64..value^.len): value^[k] < limit";
        let at = |call: &str| at_call(small, &[], call);
        assert_eq!(
            at("need(value: &v, limit: 4_u64)"),
            "forall small(k in 0_u64..v.len): v[k] < 4_u64"
        );
        assert_eq!(
            at("need(value: r, limit: a + b)"),
            "forall small(k in 0_u64..r^.len): r^[k] < (a + b)"
        );
        assert_eq!(
            at("need::<u8, 3>(value: &w^.rows[i], limit: value)"),
            "forall small(k in 0_u64..w^.rows[i].len): w^.rows[i][k] < value"
        );
        assert_eq!(
            at("need(value: &v[1_u64..3_u64], limit: n)"),
            "forall small(k in 0_u64..(3_u64 - 1_u64)): v[1_u64 + k] < n"
        );
        assert_eq!(
            at("need(value: &v[0_u64..end], limit: n)"),
            "forall small(k in 0_u64..end): v[k] < n"
        );
        assert_eq!(
            at_call(
                "value^[k + 1_u64].len < value^.length",
                &[],
                "need(value: &w^.rows[a..b], k: a - b)"
            ),
            "w^.rows[a + ((a - b) + 1_u64)].len < \u{2039}the slice w^.rows[a..b]\u{203a}.length"
        );
    }

    #[test]
    fn a_bound_variable_keeps_clear_of_the_arguments() {
        assert_eq!(
            at_call(
                "forall small(k in 0_u64..n): value^[k] < n",
                &[],
                "need(value: &v[k], n: k)"
            ),
            "forall small(k_inner in 0_u64..k): v[k][k_inner] < k"
        );
    }

    #[test]
    fn a_name_of_the_contract_is_what_it_stands_for() {
        let meanings = [
            ("cells", Meaning::Define("rows.items".to_owned())),
            ("total", Meaning::Define("first + second".to_owned())),
            ("most", Meaning::Constant(Some("4_u64".to_owned()))),
            ("size", Meaning::Constant(None)),
        ]
        .map(|(name, meaning)| (name.to_owned(), meaning));
        assert_eq!(
            at_call(
                "forall zero(k in 0_u64..total) when k != items: cells[k] == 0_u64, total <= most, k < size",
                &meanings,
                "needs(rows: move mine, first: n, second: 1_u64, items: m)"
            ),
            "forall zero(k in 0_u64..(n + 1_u64)) when k != m: mine.items[k] == 0_u64, (n + 1_u64) <= 4_u64, k < \u{2039}a const argument of the call\u{203a}"
        );
    }

    /// [FORM-5] What a character literal quotes neither ends an argument nor
    /// closes the call, and names nothing.
    #[test]
    fn a_character_literal_is_one_symbol() {
        for literal in [
            "','_u8",
            "')'_u8",
            "'('_u8",
            "'>'_u8",
            "'<'_u8",
            "']'_u8",
            "'['_u8",
            "':'_u8",
            "' '_u8",
            "'\"'_u8",
            r"'\''_u8",
            r"'\\'_u8",
            r"'\u{e9}'_u32",
        ] {
            assert_eq!(
                arguments(&format!("need(c: {literal}, n: t)")),
                Some(vec![("c", literal), ("n", "t")])
            );
            assert_eq!(
                arguments(&format!("need(n: t, c: {literal})")),
                Some(vec![("n", "t"), ("c", literal)])
            );
            assert_eq!(
                arguments(&format!("need(c: {literal}, d: {literal})")),
                Some(vec![("c", literal), ("d", literal)])
            );
        }
        assert_eq!(
            at_call(
                "forall valid(j in 0_u64..n): r^[j] < 'n'_u8, a <= '\\''_u8",
                &[],
                "need(r: &rows, n: t, a: 'j'_u8)"
            ),
            "forall valid(j in 0_u64..t): rows[j] < 'n'_u8, 'j'_u8 <= '\\''_u8"
        );
        assert_eq!(
            conclusion(
                "forall c(j in 0_u64..n): r[j] != ','_u8, r[j] != ':'_u8",
                1,
                2
            )
            .as_deref(),
            Some("r[j] != ':'_u8")
        );
    }

    #[test]
    fn a_member_a_label_and_a_variant_are_no_names() {
        assert_eq!(
            free_names(
                "forall ends(j in 0_u64..steps^.len) when steps^[j] is Halt: top(value: steps^[j].next) <= limit"
            ),
            ["steps", "steps", "steps", "limit"]
        );
    }

    #[test]
    fn a_conclusion_is_found_past_the_guards() {
        let clause = "forall both(a in 0_u64..n, b in a..n) when a != b, x[a] is Some: x[a] < y[b], min::<u64>(left: a, right: b) == 0_u64";
        assert_eq!(conclusion(clause, 0, 2).as_deref(), Some("x[a] < y[b]"));
        assert_eq!(
            conclusion(clause, 1, 2).as_deref(),
            Some("min::<u64>(left: a, right: b) == 0_u64")
        );
        assert_eq!(conclusion(clause, 0, 3), None);
    }

    /// [OP-4] the subscripted place is the text before its own subscript,
    /// whatever the read writes after it.
    #[test]
    fn a_subscripted_place_is_read_before_its_own_subscript() {
        for (whole, subscript, later, base) in [
            ("a[i]", "[i]", 0, Some("a")),
            ("c^.blocks.inner[at].y", "[at]", 0, Some("c^.blocks.inner")),
            ("&rows^[i].cells[i]", "[i]", 1, Some("rows^")),
            ("rows^[i].cells[i].x", "[i]", 0, Some("rows^[i].cells")),
            ("rows[order[i]].x", "[order[i]]", 0, Some("rows")),
            ("rows[order[i]].x", "[i]", 0, None),
            ("x + a[i].len", "[i]", 0, None),
            ("f(at: a[i].x)", "[i]", 0, None),
            ("a[i].x", "[i]", 1, None),
        ] {
            assert_eq!(subscripted_base(whole, subscript, later), base, "{whole}");
        }
    }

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
}
