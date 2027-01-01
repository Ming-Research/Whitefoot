//! The derivation's shortcut: before the search of an obligation's whole
//! problem, the same decision [DER-1] on the part of the problem connected
//! to the goal, answering proved where it finds that part contradictory.
//!
//! DER-1's monotonicity in literals applies within one problem. Here the
//! part also has fewer reads and definitions, and no join choice. A pair
//! open only in the part already has a case settled by the whole's root
//! literals. Trying it cannot make a join near in the part. The model's
//! `DerPartRefutes` proves the implication for such parts and
//! `DerPartShortcutSound` applies it after the ceilings (see
//! `research/investigations/spec-redesign/S5-PREMISES/2089.md`).
//! A build with debug assertions judges the whole problem again
//! wherever the shortcut answers proved, and a difference is an internal
//! failure (`derive::decide_with`).
//!
//! - It takes only the literals the problem gives with no case. A literal of
//!   a choice's alternative or of a rule's conclusion holds in one case and
//!   is not a given literal of the whole problem.
//! - It answers only proved. Refuted needs the search of the negation's
//!   problem first, and open is the search's own answer.
//! - It is tried only on a problem within the ceilings [DER-2], so a problem
//!   over one has that outcome with the shortcut on and off.
//! - It tries cases, so it answers no question of the basis [DER-3], which
//!   tries none. It answers no question of a value's interval [OP-18] or a
//!   join's bound [STATE-4] either, which try none too, nor whether a state is
//!   contradictory, which has no goal to connect from.

use std::collections::BTreeMap;

use super::literal::{AtomId, Lin, Literal};
use super::search::{Choice, Given, Problem, Work};
use super::theory::AtomKind;

/// Whether the derivation tries its shortcut before the search.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Shortcuts {
    On,
    #[cfg_attr(
        not(test),
        expect(
            dead_code,
            reason = "the derivation's tests and recording turn the shortcut off; the checker runs with it on"
        )
    )]
    Off,
}

/// The decision [DER-1] on the part of `problem` connected to the goal
/// whose negation `negated` it holds: whether the part is refuted by the
/// trials of cases, with the decision's work; `None` where the part would be
/// the whole problem, which the search decides anyway.
pub(crate) fn decide(problem: &Problem, negated: &[Vec<Literal>]) -> Option<(bool, Work)> {
    Some(part(problem, negated)?.contradictory())
}

/// The part of the problem `problem`, with the goal's negation `negated`
/// held, that is connected to the goal; `None` where it would be the whole
/// problem.
///
/// The reached atoms start from the atoms the negation's alternatives name.
/// A reached atom reaches the atoms of every given literal that names it
/// and a read reaches its subscripts. Link reads of one version where the
/// negation or a given literal other than a type range or join bound names
/// them, including through subscripts. Otherwise the ranges alone would
/// bring in read pairs from instances whose rules the part omits.
/// Keep every given literal that names a reached atom or names no atom,
/// including the contradiction for a negation with no alternative. Its
/// choices are the negation's where the negation has several alternatives
/// and the definition of each combination whose truth value it reaches,
/// and it has no rule. A read its literals do not name, directly or through
/// a subscript of a read they name, is a plain atom in it, so the search
/// pairs only the reads the part names.
pub(crate) fn part(problem: &Problem, negated: &[Vec<Literal>]) -> Option<Problem> {
    let count = problem.atoms.len();
    let mut naming = vec![Vec::new(); count];
    let mut taken = vec![false; problem.given.len()];
    for (position, given) in problem.given.iter().enumerate() {
        let mut atoms = given.literal.atoms().peekable();
        if atoms.peek().is_none() {
            taken[position] = true;
        }
        for atom in atoms {
            if let Some(list) = naming.get_mut(atom as usize) {
                list.push(position);
            }
        }
    }
    let named = named_atoms(
        problem,
        problem.given.iter().filter(|given| given.reaches),
        negated,
    );
    let mut versions: BTreeMap<u32, Vec<AtomId>> = BTreeMap::new();
    for (atom, kind) in problem.atoms.iter().enumerate() {
        if named[atom]
            && let AtomKind::Read { base, .. } = kind
        {
            versions
                .entry(*base)
                .or_default()
                .push(AtomId::try_from(atom).ok()?);
        }
    }
    let mut reached = vec![false; count];
    let mut defining = Vec::new();
    let mut pending = negated
        .iter()
        .flatten()
        .flat_map(Literal::atoms)
        .collect::<Vec<_>>();
    while let Some(atom) = pending.pop() {
        let Some(seen) = reached.get_mut(atom as usize) else {
            continue;
        };
        if *seen {
            continue;
        }
        *seen = true;
        if let AtomKind::Read { base, subscripts } = &problem.atoms[atom as usize] {
            pending.extend(subscripts.iter().flat_map(Lin::atoms));
            if named[atom as usize]
                && let Some(reads) = versions.remove(base)
            {
                pending.extend(reads);
            }
        }
        for position in &naming[atom as usize] {
            if !taken[*position] {
                taken[*position] = true;
                pending.extend(problem.given[*position].literal.atoms());
            }
        }
        if let Some((_, choices)) = problem.named.iter().find(|(named, _)| *named == atom) {
            defining.extend(choices.iter().copied());
            pending.extend(
                choices
                    .iter()
                    .flat_map(|index| definition_atoms(problem, *index)),
            );
        }
    }
    let choice = negated.len() > 1;
    if taken.iter().all(|taken| *taken)
        && problem.rules.is_empty()
        && problem.choices.len() == usize::from(choice) + defining.len()
    {
        return None;
    }
    let given = problem
        .given
        .iter()
        .zip(&taken)
        .filter(|(_, taken)| **taken)
        .map(|(given, _)| given.clone())
        .collect::<Vec<Given>>();
    let mut named = named_atoms(problem, given.iter(), negated);
    for atom in defining
        .iter()
        .flat_map(|index| definition_atoms(problem, *index))
    {
        named[atom as usize] = true;
    }
    let choices = choice
        .then(|| Choice {
            alternatives: negated.to_vec(),
            join: None,
        })
        .into_iter()
        .chain(defining.iter().map(|index| problem.choices[*index].clone()))
        .collect();
    Some(Problem {
        atoms: problem
            .atoms
            .iter()
            .zip(&named)
            .map(|(kind, named)| {
                if *named {
                    kind.clone()
                } else {
                    AtomKind::Plain
                }
            })
            .collect(),
        given,
        choices,
        rules: Vec::new(),
        conditions: Vec::new(),
        named: Vec::new(),
        unlisted: false,
    })
}

/// The atoms the cases of the definition `index` name.
fn definition_atoms(problem: &Problem, index: usize) -> impl Iterator<Item = AtomId> + '_ {
    problem.choices[index]
        .alternatives
        .iter()
        .flatten()
        .flat_map(Literal::atoms)
}

/// The atoms the literals name, directly or through a read's subscripts.
fn named_atoms<'a>(
    problem: &Problem,
    given: impl Iterator<Item = &'a Given>,
    negated: &[Vec<Literal>],
) -> Vec<bool> {
    let mut named = vec![false; problem.atoms.len()];
    let mut pending = given
        .flat_map(|given| given.literal.atoms())
        .chain(negated.iter().flatten().flat_map(Literal::atoms))
        .collect::<Vec<_>>();
    while let Some(atom) = pending.pop() {
        let Some(seen) = named.get_mut(atom as usize) else {
            continue;
        };
        if *seen {
            continue;
        }
        *seen = true;
        if let Some(AtomKind::Read { subscripts, .. }) = problem.atoms.get(atom as usize) {
            pending.extend(subscripts.iter().flat_map(Lin::atoms));
        }
    }
    named
}
