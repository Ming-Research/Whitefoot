//! The derivation's shortcut: before the search of an obligation's whole
//! problem, the same decision [DER-1] on the part of the problem connected
//! to the goal, answering proved where it finds that part contradictory.
//!
//! Its ground is DER-1's own sentence: "A set stays contradictory when
//! literals are added to it, and each split covers its item's cases, so the
//! order of splits and probes does not change the outcome." The part's
//! literals are literals the problem gives with no case, its one choice is
//! the problem's choice of the goal's negation, and each read it pairs is a
//! read of the problem. A read the part's literals do not name is a plain
//! atom there, which only takes read congruence away. So whatever part is
//! taken, a part the decision refutes belongs to a problem the decision
//! refutes, and the shortcut changes which work answers proved, never the
//! outcome. A build with debug assertions judges the whole problem again
//! wherever the shortcut answers proved, and a difference is an internal
//! failure (`derive::decide_with`).
//!
//! - It takes only the literals the problem gives with no case. A literal of
//!   a choice's alternative or of a rule's conclusion holds in one case and
//!   is not one of the set the sentence speaks of.
//! - It answers only proved. Refuted needs the search of the negation's
//!   problem first, and open is the search's own answer.
//! - It is tried only on a problem within the ceilings [DER-2], so a problem
//!   over one has that outcome with the shortcut on and off.
//! - It splits, so it answers no question of the basis [DER-3], which splits
//!   nothing. It answers no question of a value's interval [OP-18] or a join's
//!   bound [STATE-4] either, which split nothing too, nor whether a state is
//!   contradictory, which has no goal to connect from.

use std::collections::BTreeMap;

use super::literal::{AtomId, Lin, Literal};
use super::search::{Choice, Given, Problem, Work};
use super::theory::AtomKind;

/// Whether the derivation tries its shortcut before the search.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Shortcuts {
    On,
    #[cfg_attr(not(test), expect(dead_code, reason = "the derivation's tests and recording turn the shortcut off; the checker runs with it on"))]
    Off,
}

/// The decision [DER-1] on the part of `problem` connected to the goal
/// whose negation `negated` it holds: whether the part is contradictory in
/// every branch, with the decision's work; `None` where the part would be
/// the whole problem, which the search decides anyway.
pub(crate) fn decide(problem: &Problem, negated: &[Vec<Literal>]) -> Option<(bool, Work)> {
    part(problem, negated).map(|part| part.contradictory())
}

/// The part of the problem `problem`, with the goal's negation `negated`
/// held, that is connected to the goal; `None` where it would be the whole
/// problem.
///
/// The reached atoms start from the atoms the negation's alternatives name.
/// A reached atom reaches the atoms of every given literal that names it,
/// and a read reaches the atoms of its subscripts and the other reads of its
/// version, until nothing more is reached. The part gives every given
/// literal that names a reached atom, and every one that names no atom, the
/// contradiction a negation with no alternative holds among them. Its one
/// choice is the negation's where the negation has several alternatives,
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
    let mut linked = vec![Vec::new(); count];
    let mut versions: BTreeMap<u32, Vec<AtomId>> = BTreeMap::new();
    for (atom, kind) in problem.atoms.iter().enumerate() {
        let AtomKind::Read { base, subscripts } = kind else {
            continue;
        };
        let atom = AtomId::try_from(atom).ok()?;
        versions.entry(*base).or_default().push(atom);
        linked[atom as usize].extend(subscripts.iter().flat_map(Lin::atoms));
    }
    for reads in versions.values().filter(|reads| reads.len() > 1) {
        for read in reads {
            linked[*read as usize].extend(reads.iter().copied().filter(|other| other != read));
        }
    }
    let mut reached = vec![false; count];
    let mut pending = negated.iter().flatten().flat_map(Literal::atoms).collect::<Vec<_>>();
    while let Some(atom) = pending.pop() {
        let Some(seen) = reached.get_mut(atom as usize) else {
            continue;
        };
        if *seen {
            continue;
        }
        *seen = true;
        pending.extend(linked[atom as usize].iter().copied());
        for position in &naming[atom as usize] {
            if !taken[*position] {
                taken[*position] = true;
                pending.extend(problem.given[*position].literal.atoms());
            }
        }
    }
    let choice = negated.len() > 1;
    if taken.iter().all(|taken| *taken) && problem.rules.is_empty() && problem.choices.len() == usize::from(choice) {
        return None;
    }
    let given = problem
        .given
        .iter()
        .zip(&taken)
        .filter(|(_, taken)| **taken)
        .map(|(given, _)| given.clone())
        .collect::<Vec<Given>>();
    let mut named = vec![false; count];
    let mut pending = given
        .iter()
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
    Some(Problem {
        atoms: problem
            .atoms
            .iter()
            .zip(&named)
            .map(|(kind, named)| if *named { kind.clone() } else { AtomKind::Plain })
            .collect(),
        given,
        choices: if choice {
            vec![Choice {
                alternatives: negated.to_vec(),
                join: None,
            }]
        } else {
            Vec::new()
        },
        rules: Vec::new(),
    })
}
