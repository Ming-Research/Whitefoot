//! Experiment E1 (`research/investigations/derivation-ceiling`): what one
//! problem's root holds open, and the value interval the theory step gives
//! without a split. Instrument code of an unmerged experiment branch.

use std::collections::{BTreeMap, BTreeSet};

use std::cell::Cell;

use super::{
    AtomId, AtomKind, Capacity, Inequality, Linear, Literal, Problem, Relation, Run,
    Tags, Unit, Verdict, combine_bounds, exclusion_cases, substituted, up_to_sign,
};

/// The chosen rule's view of a problem's choices: which are a join's (each
/// alternative begins with `selector == arm`), the values that make each
/// near, and the literals that reach no value (join bounds, type ranges).
#[derive(Clone, Debug, Default)]
pub(crate) struct E1Joins {
    pub(crate) join: Vec<bool>,
    pub(crate) keys: Vec<Vec<AtomId>>,
    pub(crate) nonseed: BTreeSet<Literal>,
}

thread_local! {
    static COUNTING: Cell<bool> = const { Cell::new(false) };
    static THEORY: Cell<(u64, u64, u64)> = const { Cell::new((0, 0, 0)) };
}

/// Turns the theory step's counters on or off on this thread.
pub(crate) fn set_theory_counting(on: bool) {
    COUNTING.with(|counting| counting.set(on));
}

/// Calls, literals and terms handed to the theory step on this thread.
pub(crate) fn theory_counts() -> (u64, u64, u64) {
    THEORY.with(Cell::get)
}

pub(super) fn theory_call(units: &[Unit]) {
    if !COUNTING.with(Cell::get) {
        return;
    }
    let terms: usize = units
        .iter()
        .map(|unit| unit.literal.left.terms.len() + unit.literal.right.terms.len())
        .sum();
    THEORY.with(|theory| {
        let (calls, literals, total) = theory.get();
        theory.set((calls + 1, literals + units.len() as u64, total + terms as u64));
    });
}

impl Run {
    pub(super) fn e1_probe(&self, depth: usize) {
        let cell = if depth == 0 { &self.probes_root } else { &self.probes_below };
        cell.set(cell.get() + 1);
    }

    pub(super) fn e1_decided(&self) {
        self.decided.set(self.decided.get() + 1);
    }

    pub(super) fn e1_split(&self, kind: usize) {
        self.splits[kind].set(self.splits[kind].get() + 1);
    }
}

/// One problem's structural counts and search work.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct E1Measure {
    pub(crate) refuted_at_root: bool,
    /// Open items at the saturated root.
    pub(crate) n1: usize,
    /// Open items at the root connected to the goal's atoms.
    pub(crate) n3: usize,
    pub(crate) max_cases: usize,
    /// Product of the root open items' case counts, saturating.
    pub(crate) product: u128,
    pub(crate) nodes: usize,
    pub(crate) max_depth: usize,
    pub(crate) probes_root: usize,
    pub(crate) probes_below: usize,
    pub(crate) decided: usize,
    /// Splits by kind: choice, read pair, exclusion or inclusion, disequality.
    pub(crate) splits: [usize; 4],
    /// Theory-step calls, literals and terms of this judgment.
    pub(crate) theory: (u64, u64, u64),
    /// Join choices undecided after the root's saturation, and near there.
    pub(crate) open_joins: usize,
    pub(crate) near_joins: usize,
    /// The reference's verdict (refuted) on the same problem, when judged.
    pub(crate) reference: Option<bool>,
    pub(crate) reference_nodes: usize,
    pub(crate) reference_nanos: u128,
    pub(crate) reference_capped: bool,
}

/// The reference's node cap: version 1's cap on the full case analysis.
const REFERENCE_LIMIT: usize = 1 << 20;

struct Item {
    cases: usize,
    atoms: Vec<AtomId>,
}

fn literal_atoms(literal: &Literal, out: &mut Vec<AtomId>) {
    out.extend(literal.left.terms.iter().map(|(atom, _)| *atom));
    out.extend(literal.right.terms.iter().map(|(atom, _)| *atom));
}

struct Components(Vec<usize>);

impl Components {
    fn new(size: usize) -> Self {
        Self((0..size).collect())
    }
    fn find(&mut self, mut atom: usize) -> usize {
        while self.0[atom] != atom {
            self.0[atom] = self.0[self.0[atom]];
            atom = self.0[atom];
        }
        atom
    }
    fn union_all(&mut self, atoms: &[AtomId]) {
        let Some(first) = atoms.first() else {
            return;
        };
        let root = self.find(*first as usize);
        for atom in &atoms[1..] {
            let other = self.find(*atom as usize);
            if other != root {
                self.0[other] = root;
            }
        }
    }
}

impl Problem {
    /// Whether the chosen rule never splits choice `index`.
    pub(super) fn e1_frozen(&self, index: usize) -> bool {
        self.e1.as_ref().is_some_and(|joins| joins.join[index])
    }

    /// Whether choice `index` takes part, given the reached values.
    pub(super) fn e1_near(&self, index: usize, reached: &BTreeSet<AtomId>) -> bool {
        let Some(joins) = &self.e1 else {
            return true;
        };
        !joins.join[index] || joins.keys[index].iter().any(|atom| reached.contains(atom))
    }

    /// The values a node's literals reach, for the chosen rule; `None` for
    /// today's judgment.
    pub(super) fn e1_reached(&self, units: &[Unit]) -> Option<BTreeSet<AtomId>> {
        let joins = self.e1.as_ref()?;
        let mut reached = BTreeSet::new();
        let mut add = |literal: &Literal| {
            reached.extend(literal.left.terms.iter().map(|(atom, _)| *atom));
            reached.extend(literal.right.terms.iter().map(|(atom, _)| *atom));
        };
        for unit in units {
            if !joins.nonseed.contains(&unit.literal) {
                add(&unit.literal);
            }
        }
        for rule in &self.rules {
            for literal in rule.guards.iter().chain(&rule.conclusions) {
                add(literal);
            }
        }
        for (index, choice) in self.choices.iter().enumerate() {
            if !joins.join[index] {
                for literal in choice.iter().flatten() {
                    add(literal);
                }
            }
        }
        Some(reached)
    }

    /// The verdict with the compiler's search, the counts the experiment
    /// records, and the reference's verdict on `reference`, the same
    /// problem judged today's way.
    pub(crate) fn e1_judge(
        &self,
        goal: &BTreeSet<AtomId>,
        reference: Option<&Problem>,
    ) -> Result<(Verdict, E1Measure), Capacity> {
        let run = Run::backjumping();
        set_theory_counting(true);
        let before = theory_counts();
        let verdict = self.judge_in(&run);
        let after = theory_counts();
        set_theory_counting(false);
        let verdict = verdict?;
        let mut measure = E1Measure {
            nodes: run.nodes.get(),
            max_depth: run.max_depth.get(),
            probes_root: run.probes_root.get(),
            probes_below: run.probes_below.get(),
            decided: run.decided.get(),
            splits: [
                run.splits[0].get(),
                run.splits[1].get(),
                run.splits[2].get(),
                run.splits[3].get(),
            ],
            theory: (after.0 - before.0, after.1 - before.1, after.2 - before.2),
            ..E1Measure::default()
        };
        match self.e1_root()? {
            None => measure.refuted_at_root = true,
            Some((units, decided)) => {
                if let Some(joins) = &self.e1 {
                    let reached = self.e1_reached(&units).unwrap_or_default();
                    for (index, done) in decided.iter().enumerate() {
                        if joins.join[index] && !done {
                            measure.open_joins += 1;
                            if self.e1_near(index, &reached) {
                                measure.near_joins += 1;
                            }
                        }
                    }
                }
                let items = self.e1_open_items(&units)?;
                let mut components = Components::new(self.atoms.len());
                self.e1_connect(&mut components);
                let goal_roots: BTreeSet<usize> = goal
                    .iter()
                    .filter(|atom| (**atom as usize) < self.atoms.len())
                    .map(|atom| components.find(*atom as usize))
                    .collect();
                measure.n1 = items.len();
                measure.product = 1;
                for item in &items {
                    measure.max_cases = measure.max_cases.max(item.cases);
                    measure.product = measure.product.saturating_mul(item.cases as u128);
                    if item
                        .atoms
                        .iter()
                        .any(|atom| goal_roots.contains(&components.find(*atom as usize)))
                    {
                        measure.n3 += 1;
                    }
                }
            }
        }
        if let Some(reference) = reference {
            let start = std::time::Instant::now();
            let reference_run = Run {
                limit: REFERENCE_LIMIT,
                ..Run::backjumping()
            };
            let answer = reference.judge_in(&reference_run)?;
            // A reference stopped at its node cap has no verdict.
            measure.reference = (!reference_run.exhausted.get()).then_some(answer == Verdict::Refuted);
            measure.reference_capped = reference_run.exhausted.get();
            measure.reference_nodes = reference_run.nodes.get();
            measure.reference_nanos = start.elapsed().as_nanos();
        }
        Ok((verdict, measure))
    }

    /// The root after saturation, as `search` saturates it at depth 0, with
    /// the choices decided there, or `None` when it is refuted there.
    fn e1_root(&self) -> Result<Option<(Vec<Unit>, Vec<bool>)>, Capacity> {
        let run = Run::backjumping();
        let mut units: Vec<Unit> = self
            .units
            .iter()
            .map(|literal| Unit::given(literal.clone()))
            .collect();
        let mut decided = vec![false; self.choices.len()];
        let mut fired = vec![false; self.rules.len()];
        if self
            .saturate(&mut units, &mut decided, &mut fired, 0, &run)?
            .is_some()
        {
            return Ok(None);
        }
        Ok(Some((units, decided)))
    }

    /// Whether the theory step alone refutes the units, with no choice
    /// probed and nothing split: the bounds alone.
    pub(crate) fn e1_units_refuted(&self) -> Result<bool, Capacity> {
        let units: Vec<Unit> = self
            .units
            .iter()
            .map(|literal| Unit::given(literal.clone()))
            .collect();
        Ok(self.contradiction(&units)?.is_some())
    }

    /// The root's open items: undecided choices, unsettled read pairs,
    /// unfixed exclusions and inclusions, unfixed disequalities.
    fn e1_open_items(&self, units: &[Unit]) -> Result<Vec<Item>, Capacity> {
        let mut items = Vec::new();
        // A choice is decided at the root when exactly one alternative is
        // consistent with the units; an open one has two or more.
        for choice in &self.choices {
            let mut open = 0;
            let mut atoms = Vec::new();
            for alternative in choice {
                for literal in alternative {
                    literal_atoms(literal, &mut atoms);
                }
                let mut with = units.to_vec();
                with.extend(Unit::resting_on(alternative, &Tags::default()));
                if self.contradiction(&with)?.is_none() {
                    open += 1;
                }
            }
            if open >= 2 {
                items.push(Item { cases: open, atoms });
            }
        }
        let solved = self.solve(units)?;
        // Read pairs.
        let mut by_place: BTreeMap<u32, Vec<(Vec<Linear>, AtomId)>> = BTreeMap::new();
        for (index, kind) in self.atoms.iter().enumerate() {
            let AtomKind::Read { place, indices } = kind else {
                continue;
            };
            let mut reduced = Vec::with_capacity(indices.len());
            for value in indices {
                reduced.push(
                    substituted(value, &solved.solution)
                        .ok_or(Capacity::Arithmetic)?
                        .0,
                );
            }
            let classes = by_place.entry(*place).or_default();
            if !classes.iter().any(|(tuple, _)| *tuple == reduced) {
                classes.push((reduced, index as AtomId));
            }
        }
        let mut separated = BTreeSet::new();
        for unit in units {
            let literal = &unit.literal;
            if matches!(
                literal.relation,
                Relation::NotEqual | Relation::Less | Relation::Greater
            ) {
                let (difference, _) = literal
                    .left
                    .minus(&literal.right)
                    .and_then(|difference| substituted(&difference, &solved.solution))
                    .ok_or(Capacity::Arithmetic)?;
                separated.insert(up_to_sign(difference).ok_or(Capacity::Arithmetic)?);
            }
        }
        for classes in by_place.values() {
            for (position, (first, first_atom)) in classes.iter().enumerate() {
                for (second, second_atom) in &classes[position + 1..] {
                    if first.len() != second.len() {
                        continue;
                    }
                    let mut differing = 0;
                    let mut settled = false;
                    for (left, right) in first.iter().zip(second) {
                        if left == right {
                            continue;
                        }
                        let difference = left.minus(right).ok_or(Capacity::Arithmetic)?;
                        if difference.is_constant()
                            || separated
                                .contains(&up_to_sign(difference).ok_or(Capacity::Arithmetic)?)
                        {
                            settled = true;
                            break;
                        }
                        differing += 1;
                    }
                    if !settled && differing > 0 {
                        items.push(Item {
                            cases: differing + 1,
                            atoms: vec![*first_atom, *second_atom],
                        });
                    }
                }
            }
        }
        for unit in units {
            let literal = &unit.literal;
            match literal.relation {
                Relation::Excluded | Relation::Included => {
                    let (value, _) = substituted(&literal.left, &solved.solution)
                        .ok_or(Capacity::Arithmetic)?;
                    if value.is_constant() {
                        continue;
                    }
                    let cases = if literal.relation == Relation::Excluded {
                        exclusion_cases(literal.left.clone(), literal.members()).len()
                    } else {
                        literal.members().len()
                    };
                    let mut atoms = Vec::new();
                    literal_atoms(literal, &mut atoms);
                    items.push(Item { cases, atoms });
                }
                Relation::NotEqual => {
                    let (difference, _) = literal
                        .left
                        .minus(&literal.right)
                        .and_then(|difference| substituted(&difference, &solved.solution))
                        .ok_or(Capacity::Arithmetic)?;
                    if difference.is_constant() {
                        continue;
                    }
                    let mut atoms = Vec::new();
                    literal_atoms(literal, &mut atoms);
                    items.push(Item { cases: 2, atoms });
                }
                _ => {}
            }
        }
        Ok(items)
    }

    /// Atoms that share a literal, a choice, a rule or an index tuple are
    /// connected.
    fn e1_connect(&self, components: &mut Components) {
        let mut atoms = Vec::new();
        for literal in &self.units {
            atoms.clear();
            literal_atoms(literal, &mut atoms);
            components.union_all(&atoms);
        }
        for choice in &self.choices {
            atoms.clear();
            for literal in choice.iter().flatten() {
                literal_atoms(literal, &mut atoms);
            }
            components.union_all(&atoms);
        }
        for rule in &self.rules {
            atoms.clear();
            for literal in rule.guards.iter().chain(&rule.conclusions) {
                literal_atoms(literal, &mut atoms);
            }
            components.union_all(&atoms);
        }
        for (index, kind) in self.atoms.iter().enumerate() {
            atoms.clear();
            atoms.push(index as AtomId);
            match kind {
                AtomKind::Read { indices, .. } => {
                    for value in indices {
                        atoms.extend(value.terms.iter().map(|(atom, _)| *atom));
                    }
                }
                AtomKind::SegmentLength { segment, .. } => {
                    atoms.extend(segment.terms.iter().map(|(atom, _)| *atom));
                }
                AtomKind::Plain => continue,
            }
            components.union_all(&atoms);
        }
    }
}

/// The tightest constant bounds the theory step gives `target` over the
/// problem's units, with no split: equalities solved over the integers,
/// each inequality tightened, and Fourier-Motzkin projection onto the
/// target.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Projected {
    /// The units are contradictory.
    Contradictory,
    Bounds(Option<i128>, Option<i128>),
}

pub(crate) fn project(problem: &Problem, target: &Linear) -> Result<Projected, Capacity> {
    let units: Vec<Unit> = problem
        .units
        .iter()
        .map(|literal| Unit::given(literal.clone()))
        .collect();
    let solved = problem.solve(&units)?;
    if solved.contradiction.is_some() {
        return Ok(Projected::Contradictory);
    }
    let (target, _) = substituted(target, &solved.solution).ok_or(Capacity::Arithmetic)?;
    if target.is_constant() {
        return Ok(Projected::Bounds(
            Some(target.constant),
            Some(target.constant),
        ));
    }
    let keep = solved.fresh;
    let mut current: BTreeMap<Inequality, Tags> = BTreeMap::new();
    for unit in &units {
        let literal = &unit.literal;
        let (left, _) = substituted(&literal.left, &solved.solution).ok_or(Capacity::Arithmetic)?;
        let (right, _) =
            substituted(&literal.right, &solved.solution).ok_or(Capacity::Arithmetic)?;
        let inequality = match literal.relation {
            Relation::LessEqual => Inequality::at_most(&left, &right),
            Relation::GreaterEqual => Inequality::at_most(&right, &left),
            Relation::Less => Inequality::below(&left, &right),
            Relation::Greater => Inequality::below(&right, &left),
            Relation::NotEqual => {
                let difference = left.minus(&right).ok_or(Capacity::Arithmetic)?;
                if difference.is_constant() && difference.constant == 0 {
                    return Ok(Projected::Contradictory);
                }
                continue;
            }
            Relation::Excluded | Relation::Included => {
                if left.is_constant()
                    && (literal.members().binary_search(&left.constant).is_ok()
                        == (literal.relation == Relation::Excluded))
                {
                    return Ok(Projected::Contradictory);
                }
                continue;
            }
            Relation::Equal => continue,
        }
        .ok_or(Capacity::Arithmetic)?;
        if inequality.contradictory() {
            return Ok(Projected::Contradictory);
        }
        if !inequality.trivial() {
            current.entry(inequality).or_default();
        }
    }
    let tee = Linear::atom(keep);
    for inequality in [
        Inequality::at_most(&tee, &target),
        Inequality::at_most(&target, &tee),
    ] {
        current
            .entry(inequality.ok_or(Capacity::Arithmetic)?)
            .or_default();
    }
    loop {
        let mut counts: BTreeMap<AtomId, (usize, usize)> = BTreeMap::new();
        for inequality in current.keys() {
            for (atom, coefficient) in &inequality.0.terms {
                if *atom == keep {
                    continue;
                }
                let entry = counts.entry(*atom).or_default();
                if *coefficient > 0 {
                    entry.0 += 1;
                } else {
                    entry.1 += 1;
                }
            }
        }
        let Some(atom) = counts
            .iter()
            .min_by_key(|(atom, (upper, lower))| (upper * lower, **atom))
            .map(|(atom, _)| *atom)
        else {
            break;
        };
        let mut upper = Vec::new();
        let mut lower = Vec::new();
        let mut next = BTreeMap::new();
        for (inequality, why) in current {
            let weight = inequality.0.coefficient(atom);
            if weight > 0 {
                upper.push((weight, inequality, why));
            } else if weight < 0 {
                lower.push((
                    weight.checked_neg().ok_or(Capacity::Arithmetic)?,
                    inequality,
                    why,
                ));
            } else {
                next.entry(inequality).or_insert(why);
            }
        }
        if combine_bounds(&upper, &lower, &mut next)?.is_some() {
            return Ok(Projected::Contradictory);
        }
        current = next;
    }
    let mut low: Option<i128> = None;
    let mut high: Option<i128> = None;
    for inequality in current.keys() {
        // `weight * t + constant <= 0`.
        let [(atom, weight)] = inequality.0.terms.as_slice() else {
            continue;
        };
        if *atom != keep {
            continue;
        }
        let constant = inequality.0.constant;
        let Some(bound) = constant.checked_neg() else {
            continue;
        };
        if *weight > 0 {
            let value = bound.div_euclid(*weight);
            high = Some(high.map_or(value, |old| old.min(value)));
        } else {
            let magnitude = weight.checked_neg().ok_or(Capacity::Arithmetic)?;
            // `-m t <= -constant`, so `t >= constant / m`, rounded up.
            let value = -((-constant).div_euclid(magnitude));
            low = Some(low.map_or(value, |old| old.max(value)));
        }
    }
    if let (Some(low), Some(high)) = (low, high)
        && low > high
    {
        return Ok(Projected::Contradictory);
    }
    Ok(Projected::Bounds(low, high))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn problem(atoms: usize, units: Vec<Literal>) -> Problem {
        Problem {
            atoms: vec![AtomKind::Plain; atoms],
            units,
            ..Problem::default()
        }
    }

    fn unit(left: Linear, relation: Relation, right: Linear) -> Literal {
        Literal::new(left, relation, right)
    }

    #[test]
    fn e1_projection_gives_the_tightest_unsplit_bounds() {
        // x >= 3, x <= 2y, y <= 5: x in [3, 10].
        let x = Linear::atom(0);
        let y = Linear::atom(1);
        let units = vec![
            unit(x.clone(), Relation::GreaterEqual, Linear::constant(3)),
            unit(
                x.clone(),
                Relation::LessEqual,
                y.scaled(2).expect("small coefficient"),
            ),
            unit(y.clone(), Relation::LessEqual, Linear::constant(5)),
        ];
        let projected = project(&problem(2, units.clone()), &x).expect("projects");
        assert_eq!(projected, Projected::Bounds(Some(3), Some(10)));
        // 2x == y + 1 with y in [0, 6]: x in [1, 3], over the integers.
        let units = vec![
            unit(
                x.scaled(2).expect("small"),
                Relation::Equal,
                y.plus_constant(1).expect("small"),
            ),
            unit(y.clone(), Relation::GreaterEqual, Linear::constant(0)),
            unit(y.clone(), Relation::LessEqual, Linear::constant(6)),
        ];
        let projected = project(&problem(2, units), &x).expect("projects");
        assert_eq!(projected, Projected::Bounds(Some(1), Some(3)));
        // x < 1 and x > 1 together are contradictory.
        let units = vec![
            unit(x.clone(), Relation::Less, Linear::constant(1)),
            unit(x.clone(), Relation::Greater, Linear::constant(1)),
        ];
        assert_eq!(
            project(&problem(1, units), &x).expect("projects"),
            Projected::Contradictory
        );
    }

    #[test]
    fn e1_root_counts_open_items_and_zero_for_a_refuted_root() {
        // x != y with both free: one open disequality, two cases.
        let x = Linear::atom(0);
        let y = Linear::atom(1);
        let open = problem(2, vec![unit(x.clone(), Relation::NotEqual, y.clone())]);
        let goal: BTreeSet<AtomId> = [0].into_iter().collect();
        let (_, measure) = open.e1_judge(&goal, None).expect("judges");
        assert!(!measure.refuted_at_root);
        assert_eq!((measure.n1, measure.n3, measure.max_cases), (1, 1, 2));
        // x != 2 and 2x == 4: the theory refutes the root; no item counts.
        let refuted = problem(
            1,
            vec![
                unit(x.clone(), Relation::NotEqual, Linear::constant(2)),
                unit(x.scaled(2).expect("small"), Relation::Equal, Linear::constant(4)),
            ],
        );
        let (verdict, measure) = refuted.e1_judge(&goal, None).expect("judges");
        assert_eq!(verdict, Verdict::Refuted);
        assert!(measure.refuted_at_root);
        assert_eq!(measure.n1, 0);
        // An item not connected to the goal counts in N1 but not N3.
        let z = Linear::atom(2);
        let w = Linear::atom(3);
        let apart = problem(
            4,
            vec![
                unit(x.clone(), Relation::NotEqual, y.clone()),
                unit(z, Relation::NotEqual, w),
            ],
        );
        let (_, measure) = apart.e1_judge(&goal, None).expect("judges");
        assert_eq!((measure.n1, measure.n3), (2, 1));
    }

    /// Choices 0 and 1 are joins: each sets `(y_i, z_i)` to `(0, 1)` or
    /// `(1, 0)`. The unit states `y1 + z1 + y2 + z2 >= 3`, true of no case,
    /// while each alternative alone leaves it satisfiable.
    fn two_joins() -> Problem {
        let atom = |index| Linear::atom(index);
        let sum = atom(0)
            .plus(&atom(1))
            .and_then(|sum| sum.plus(&atom(2)))
            .and_then(|sum| sum.plus(&atom(3)))
            .expect("small");
        let set = |y, z, low: i128| {
            vec![
                unit(atom(y), Relation::Equal, Linear::constant(low)),
                unit(atom(z), Relation::Equal, Linear::constant(1 - low)),
            ]
        };
        Problem {
            atoms: vec![AtomKind::Plain; 4],
            units: vec![unit(sum, Relation::GreaterEqual, Linear::constant(3))],
            choices: vec![
                vec![set(0, 1, 0), set(0, 1, 1)],
                vec![set(2, 3, 0), set(2, 3, 1)],
            ],
            ..Problem::default()
        }
    }

    #[test]
    fn e1_chosen_rule_probes_joins_and_never_splits_them() {
        let goal: BTreeSet<AtomId> = [0, 1, 2, 3].into_iter().collect();
        let today = two_joins();
        assert_eq!(today.judge().expect("judges"), Verdict::Refuted);
        let mut chosen = two_joins();
        chosen.e1 = Some(std::sync::Arc::new(E1Joins {
            join: vec![true, true],
            keys: vec![vec![0, 1], vec![2, 3]],
            nonseed: BTreeSet::new(),
        }));
        let (verdict, measure) = chosen.e1_judge(&goal, Some(&today)).expect("judges");
        assert_eq!(verdict, Verdict::Open);
        assert_eq!(measure.reference, Some(true));
        assert_eq!(measure.splits[0], 0, "no join choice is split");
        assert!(measure.probes_root >= 4, "each alternative is probed");
        assert_eq!((measure.open_joins, measure.near_joins), (2, 2));
    }

    #[test]
    fn e1_a_join_takes_part_only_once_near() {
        // The join defines `w`; its only alternative contradicts `z >= 5`.
        let z = Linear::atom(0);
        let w = Linear::atom(1);
        let mut problem = Problem {
            atoms: vec![AtomKind::Plain; 2],
            units: vec![unit(z.clone(), Relation::GreaterEqual, Linear::constant(5))],
            choices: vec![vec![vec![
                unit(w.clone(), Relation::Equal, Linear::constant(0)),
                unit(z.clone(), Relation::LessEqual, Linear::constant(3)),
            ]]],
            ..Problem::default()
        };
        let joins = E1Joins {
            join: vec![true],
            keys: vec![vec![1]],
            nonseed: BTreeSet::new(),
        };
        problem.e1 = Some(std::sync::Arc::new(joins.clone()));
        assert_eq!(problem.judge().expect("judges"), Verdict::Open, "w is not reached");
        // A literal naming `w` reaches it; a join bound naming it does not.
        let bound = unit(w.clone(), Relation::LessEqual, Linear::constant(9));
        problem.units.push(bound.clone());
        problem.e1 = Some(std::sync::Arc::new(E1Joins {
            nonseed: [bound].into_iter().collect(),
            ..joins.clone()
        }));
        assert_eq!(problem.judge().expect("judges"), Verdict::Open, "only a bound names w");
        problem.e1 = Some(std::sync::Arc::new(joins));
        assert_eq!(problem.judge().expect("judges"), Verdict::Refuted, "w is reached");
    }
}
