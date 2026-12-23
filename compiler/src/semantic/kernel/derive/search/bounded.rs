//! The decision with a bound on how deeply case trials nest (#1751), which
//! the counts of a test build run; the derivation's verdicts are the full
//! search's, and #1749 decides whether a bound becomes the rule.
//!
//! At level 0 a branch is saturated: the theory, the probing of a join's
//! choice as the full search does it, the rules whose guards are entailed and
//! the disequalities reads force. No other item is tried. At level `k` every
//! open item the full search would split is tried case by case, each case at
//! level `k - 1`: the cases refuted are dropped, a branch left with no case
//! of an item is refuted, and an item left with one case adds it; until no
//! item changes. With `join_items`, a near join's choice is such an item too.

use super::{Branch, Case, Problem, ReadPair, Run, literal_cases, pair_cases, pair_literals};
use super::super::theory::AtomKind;

/// An open item and its cases, with the choice it decides where it is one.
struct Item {
    choice: Option<usize>,
    cases: Vec<Case>,
}

impl Problem {
    /// Whether the problem is refuted within `level` nested trials; `None`
    /// where more than `trials` cases were tried.
    pub(crate) fn contradictory_within(&self, level: u8, join_items: bool, trials: usize) -> Option<bool> {
        self.trials_within(level, join_items, trials).0
    }

    /// [`Problem::contradictory_within`] with the case trials it made.
    pub(crate) fn trials_within(&self, level: u8, join_items: bool, trials: usize) -> (Option<bool>, usize) {
        let mut left = trials;
        let answer = self.run().within(self.root(), level, join_items, &mut left);
        (answer, trials - left)
    }

    /// The items open at the saturated root.
    pub(crate) fn open_items(&self) -> usize {
        let mut run = self.run();
        let mut root = self.root();
        if run.settle(&mut root) {
            return 0;
        }
        run.items(&root, false).len()
    }

    pub(crate) fn has_join_choice(&self) -> bool {
        self.choices.iter().any(|choice| choice.join.is_some())
    }
}

impl Run<'_> {
    /// Saturates the branch, the disequalities its reads force included:
    /// whether it is refuted.
    fn settle(&mut self, branch: &mut Branch) -> bool {
        loop {
            if self.saturate(branch, 0, false).is_some() {
                return true;
            }
            if !self.paired {
                return false;
            }
            let solved = self.theory.solve(&branch.units);
            match self.open_read_pair(&branch.units, &solved, 0) {
                ReadPair::Derived(derived) => branch.units.extend(derived),
                ReadPair::Split { .. } | ReadPair::Settled => return false,
            }
        }
    }

    fn items(&mut self, branch: &Branch, join_items: bool) -> Vec<Item> {
        let problem = self.problem;
        let mut items = Vec::new();
        for (index, choice) in problem.choices.iter().enumerate() {
            let wanted = match choice.join {
                None => true,
                Some(_) => join_items && Self::near(choice, &branch.reached),
            };
            if wanted && !branch.decided[index] {
                items.push(Item {
                    choice: Some(index),
                    cases: self.choice_cases(index, 0),
                });
            }
        }
        let solved = self.theory.solve(&branch.units);
        if self.paired {
            for (first, second) in self.open_pairs(&branch.units, &solved) {
                let (Some(AtomKind::Read { subscripts: left, .. }), Some(AtomKind::Read { subscripts: right, .. })) =
                    (problem.atoms.get(first as usize), problem.atoms.get(second as usize))
                else {
                    continue;
                };
                let (equal, apart) = pair_literals(left, right, &solved);
                items.push(Item {
                    choice: None,
                    cases: pair_cases(&equal, apart, 0),
                });
            }
        }
        items.extend(
            branch
                .units
                .iter()
                .enumerate()
                .filter_map(|(position, unit)| literal_cases(position, unit, &solved, 0))
                .map(|cases| Item { choice: None, cases }),
        );
        items
    }

    fn within(&mut self, mut branch: Branch, level: u8, join_items: bool, trials: &mut usize) -> Option<bool> {
        'saturated: loop {
            if self.settle(&mut branch) {
                return Some(true);
            }
            if level == 0 {
                return Some(false);
            }
            for item in self.items(&branch, join_items) {
                let mut open = Vec::new();
                for case in item.cases {
                    *trials = trials.checked_sub(1)?;
                    let mut next = Self::case_branch(&branch, case);
                    if let Some(index) = item.choice {
                        next.decided[index] = true;
                    }
                    if !self.within(Self::copy(&next), level - 1, join_items, trials)? {
                        open.push(next);
                        // Two cases left: the item is not decided yet.
                        if open.len() > 1 {
                            break;
                        }
                    }
                }
                match open.len() {
                    0 => return Some(true),
                    1 => {
                        branch = open.pop()?;
                        continue 'saturated;
                    }
                    _ => {}
                }
            }
            return Some(false);
        }
    }

    fn copy(branch: &Branch) -> Branch {
        Branch {
            units: branch.units.clone(),
            decided: branch.decided.clone(),
            fired: branch.fired.clone(),
            reached: branch.reached.clone(),
        }
    }
}
