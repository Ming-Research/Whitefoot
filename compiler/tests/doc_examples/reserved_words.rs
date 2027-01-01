//! The reserved-word table of the language manual's first chapter, checked
//! two ways. Every word in it must be refused by the compiler as a name, a
//! grammar word by its shape [FORM-3] and an operation name or mode word as
//! reserved [OP-7, TYPE-6], and each of its three classes must equal the set the active
//! specification defines, so a word the specification adds or removes fails
//! this test until the manual says so.

use std::collections::BTreeSet;
use std::path::Path;

use whitefoot::{CompilerLimits, SourceInput, check};

const CHAPTER: &str = "docs/manual/01-program.md";

/// The class labels of the table's lines, in the order the test reports them.
const CLASSES: [&str; 3] = ["grammar", "operations", "modes"];

fn is_lower_word(text: &str) -> bool {
    text.bytes()
        .next()
        .is_some_and(|byte| byte.is_ascii_lowercase())
        && text
            .bytes()
            .all(|byte| byte.is_ascii_lowercase() || byte.is_ascii_digit() || byte == b'_')
}

/// The table's three lines, each as the words it lists, in `CLASSES` order.
fn manual_table(chapter: &str) -> Result<[Vec<String>; 3], String> {
    let mut found: [Option<Vec<String>>; 3] = [None, None, None];
    for line in chapter.lines() {
        for (index, class) in CLASSES.iter().enumerate() {
            if let Some(words) = line.strip_prefix(&format!("{class}: ")) {
                if found[index].is_some() {
                    return Err(format!("the table has two `{class}:` lines"));
                }
                found[index] = Some(words.split_whitespace().map(str::to_owned).collect());
            }
        }
    }
    let [grammar, operations, modes] = found;
    match (grammar, operations, modes) {
        (Some(grammar), Some(operations), Some(modes)) => Ok([grammar, operations, modes]),
        _ => Err("the table needs a `grammar:`, an `operations:` and a `modes:` line".to_owned()),
    }
}

/// The lines of the fences of one kind in the specification, as the text of
/// each fence's body.
fn fence_bodies<'a>(specification: &'a str, info: &str) -> Vec<Vec<&'a str>> {
    let opening = format!("```{info}");
    let mut bodies = Vec::new();
    let mut current: Option<Vec<&str>> = None;
    for line in specification.lines() {
        match current.as_mut() {
            None => {
                if line == opening || line.starts_with(&format!("{opening} ")) {
                    current = Some(Vec::new());
                }
            }
            Some(body) => {
                if line == "```" {
                    bodies.push(current.take().unwrap_or_default());
                } else {
                    body.push(line);
                }
            }
        }
    }
    bodies
}

/// The strings of a line that sit between double quotes.
fn quoted(line: &str) -> Vec<&str> {
    line.split('"').skip(1).step_by(2).collect()
}

/// The three classes as the active specification defines them: the fixed
/// lowercase words of its grammar [FORM-3], the dotless operation names of
/// its operation table [OP-7], and the mode suffixes of the OPNAME form
/// [FORM-3].
fn specification_sets(specification: &str) -> Result<[BTreeSet<String>; 3], String> {
    let grammar = fence_bodies(specification, "wf-ebnf")
        .iter()
        .flatten()
        .flat_map(|line| quoted(line))
        .filter(|word| is_lower_word(word))
        .map(str::to_owned)
        .collect::<BTreeSet<_>>();
    // A row marked as called through its record names that record [PRE-1],
    // and no operation family.
    let operations = specification
        .lines()
        .skip_while(|line| !line.starts_with("| Operation |"))
        .skip(2)
        .take_while(|line| line.starts_with('|'))
        .filter_map(|row| row.split('|').nth(1))
        .filter(|cell| !cell.contains("called through its record"))
        .flat_map(|cell| cell.split('`').skip(1).step_by(2))
        .filter(|name| is_lower_word(name))
        .map(str::to_owned)
        .collect::<BTreeSet<_>>();
    let modes = specification
        .lines()
        .find(|line| line.contains("OPNAME `"))
        .and_then(|line| line.split_once("\\.(")?.1.split_once(')'))
        .map(|(alternatives, _)| {
            alternatives
                .split('|')
                .map(str::to_owned)
                .collect::<BTreeSet<_>>()
        })
        .ok_or("FORM-3 has no OPNAME suffix alternatives")?;
    if grammar.is_empty() || operations.is_empty() || modes.is_empty() {
        return Err("a class of the specification came out empty".to_owned());
    }
    Ok([grammar, operations, modes])
}

/// The rule of the compiler's first rejection of `word` written as a
/// parameter name, or `None` when the compiler accepts it.
fn name_rejection(word: &str) -> Option<String> {
    let source = format!("fn probe({word}: u64) -> result: u64 pure {{\n  return 0_u64;\n}}\n");
    let inputs = [SourceInput::new("probe.wf", source.as_bytes())];
    check(&inputs, CompilerLimits::default())
        .err()
        .map(|failure| failure.rule_id().unwrap_or("no rule").to_owned())
}

fn difference(left: &BTreeSet<String>, right: &BTreeSet<String>) -> Vec<String> {
    left.difference(right).cloned().collect()
}

fn check_table(chapter: &str, specification: &str) -> Vec<String> {
    let table = match manual_table(chapter) {
        Ok(table) => table,
        Err(error) => return vec![error],
    };
    let expected = match specification_sets(specification) {
        Ok(expected) => expected,
        Err(error) => return vec![error],
    };
    let mut failures = Vec::new();
    let [grammar, ..] = &expected;
    for ((class, words), expected) in CLASSES.iter().zip(&table).zip(&expected) {
        let listed = words.iter().cloned().collect::<BTreeSet<_>>();
        if listed.len() != words.len() {
            failures.push(format!("the `{class}` line lists a word twice"));
        }
        let missing = difference(expected, &listed);
        if !missing.is_empty() {
            failures.push(format!(
                "expected the `{class}` line to list the specification's {missing:?}; actual missing"
            ));
        }
        let extra = difference(&listed, expected);
        if !extra.is_empty() {
            failures.push(format!(
                "expected the `{class}` line to list only the specification's words; actual extra {extra:?}"
            ));
        }
        for word in words {
            let rule = if grammar.contains(word) {
                "FORM-3"
            } else {
                "TYPE-6"
            };
            let rejection = name_rejection(word);
            if rejection.as_deref() != Some(rule) {
                failures.push(format!(
                    "expected `{word}` as a parameter name to be rejected citing {rule}; actual {rejection:?}"
                ));
            }
        }
    }
    failures
}

#[test]
fn the_manual_reserved_word_table_matches_the_specification_and_the_compiler() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("compiler package lives directly under the repository root");
    let read = |path: &str| {
        std::fs::read_to_string(root.join(path))
            .unwrap_or_else(|error| panic!("cannot read {path}: {error}"))
    };
    let specification = format!(
        "{}{}",
        read("spec/kernel-spec.md"),
        read("spec/kernel-appendix.md")
    );
    let failures = check_table(&read(CHAPTER), &specification);
    assert!(
        failures.is_empty(),
        "the reserved-word table failed ({} failures):\n{}",
        failures.len(),
        failures.join("\n")
    );
}

#[test]
fn a_table_that_drops_or_adds_a_word_is_reported() {
    let specification = concat!(
        "The name classes are: OPNAME `[a-z][a-z0-9_]*\\.(wrap|sat)`.\n",
        "```wf-ebnf GRAM-2\n",
        "item := \"fn\" | \"[0-9]+\" | \"let\";\n",
        "```\n",
        "\n",
        "| Operation | Domain |\n",
        "| --- | --- |\n",
        "| `+wrap` `ineg` | int |\n",
        "| `cvt` | any |\n",
        "| `place_back`, called through its record [PRE-1] | window |\n",
    );
    let table = |grammar: &str, operations: &str, modes: &str| {
        format!("grammar: {grammar}\noperations: {operations}\nmodes: {modes}\n")
    };
    assert_eq!(
        specification_sets(specification).expect("sets"),
        [
            ["fn", "let"].map(str::to_owned).into_iter().collect(),
            ["cvt", "ineg"].map(str::to_owned).into_iter().collect(),
            ["sat", "wrap"].map(str::to_owned).into_iter().collect(),
        ]
    );
    let sound = |chapter: &str| {
        check_table(chapter, specification)
            .into_iter()
            .filter(|failure| !failure.contains("parameter name"))
            .collect::<Vec<_>>()
    };
    assert!(sound(&table("fn let", "cvt ineg", "sat wrap")).is_empty());
    let dropped = sound(&table("fn", "cvt ineg", "sat wrap"));
    assert_eq!(dropped.len(), 1, "{dropped:?}");
    assert!(dropped[0].contains("\"let\""), "{dropped:?}");
    let added = sound(&table("fn let", "cvt ineg box_new", "sat wrap"));
    assert_eq!(added.len(), 1, "{added:?}");
    assert!(added[0].contains("\"box_new\""), "{added:?}");
    let doubled = sound(&table("fn let fn", "cvt ineg", "sat wrap"));
    assert_eq!(doubled.len(), 1, "{doubled:?}");
    assert!(doubled[0].contains("twice"), "{doubled:?}");
    assert_eq!(
        name_rejection("box_new"),
        None,
        "a name the compiler does not reserve is accepted"
    );
}
