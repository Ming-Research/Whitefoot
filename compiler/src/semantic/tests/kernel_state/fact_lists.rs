//! [STATE-2, STATE-4, PAR-1] the facts at each point of generated functions
//! are those whole lists give, and forming them goes through no fact a join's
//! arms share.

use std::collections::HashSet;
use std::fmt::Write as _;

use super::{parameter_value, with_state_of};
use crate::ir::IrBlockId;
use crate::semantic::kernel::state::conditions::ConditionId;
use crate::semantic::kernel::state::fact_chain::FactChain;
use crate::semantic::kernel::state::facts::reference::{Listed, Lists, by_paths};
use crate::semantic::kernel::state::facts::{Fact, Selected, counted};
use crate::semantic::kernel::state::values::ValueId;
use crate::semantic::kernel::state::{Point, State};

struct Stream(u64);

impl Stream {
    fn below(&mut self, below: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((self.0 >> 33) as usize) % below
    }
}

/// Branches, and loops left from the loops inside them.
#[derive(Default)]
struct Maker {
    text: String,
    conditions: usize,
    loops: usize,
}

impl Maker {
    /// A condition the ones around it, each on another parameter, leave open.
    fn condition(&mut self, depth: usize) -> String {
        self.conditions += 1;
        format!("n{depth} == {}_u64", self.conditions)
    }

    fn statements(
        &mut self,
        random: &mut Stream,
        depth: usize,
        within: usize,
        open: &mut Vec<usize>,
    ) {
        let pad = "  ".repeat(within);
        for _ in 0..1 + random.below(3) {
            let condition = self.condition(depth);
            match random.below(6) {
                0 | 1 if depth > 0 => {
                    let _ = writeln!(self.text, "{pad}if {condition} {{");
                    self.statements(random, depth - 1, within + 1, open);
                    if random.below(2) == 0 {
                        // An `else` of one `if` alone is written `else if` [GRAM-6].
                        let _ = writeln!(
                            self.text,
                            "{pad}}} else {{\n{pad}  let e{} = n0;",
                            self.conditions
                        );
                        self.statements(random, depth - 1, within + 1, open);
                    }
                    let _ = writeln!(self.text, "{pad}}}");
                }
                2 | 3 if depth > 0 => {
                    self.loops += 1;
                    let name = self.loops;
                    let _ = writeln!(self.text, "{pad}loop @e{name} {{");
                    open.push(name);
                    self.statements(random, depth - 1, within + 1, open);
                    open.pop();
                    let _ = writeln!(self.text, "{pad}  break @e{name};\n{pad}}}");
                }
                4 if !open.is_empty() => {
                    let name = open[random.below(open.len())];
                    let _ = writeln!(
                        self.text,
                        "{pad}if {condition} {{\n{pad}  break @e{name};\n{pad}}}"
                    );
                }
                _ => {
                    let _ = writeln!(
                        self.text,
                        "{pad}if {condition} {{\n{pad}  let k{} = n0;\n{pad}}}",
                        self.conditions
                    );
                }
            }
        }
    }
}

fn end(state: &State<'_>, block: usize) -> Point {
    state.end(IrBlockId(u32::try_from(block).expect("a block")))
}

fn start(block: usize) -> Point {
    Point::at(block, 0).expect("a point")
}

/// The facts themselves in the order they are first listed.
fn first(listed: &[Listed]) -> Vec<&Fact> {
    let mut out = Vec::new();
    for one in listed {
        if !out.contains(&&one.fact) {
            out.push(&one.fact);
        }
    }
    out
}

fn deepest(state: &State<'_>, facts: &FactChain) -> usize {
    fn depth(state: &State<'_>, condition: ConditionId) -> usize {
        let condition = state.condition(condition).expect("a condition");
        1 + condition
            .alternatives
            .iter()
            .filter_map(|(_, further)| Some(depth(state, (*further)?)))
            .max()
            .unwrap_or(0)
    }
    let under = facts.iter().filter_map(|fact| match fact {
        Fact::Guarded { condition, .. } => Some(depth(state, *condition)),
        _ => None,
    });
    under.max().unwrap_or(0)
}

/// [STATE-2, STATE-4, PAR-1] the facts where each block of a generated
/// function begins and ends, some added after others were formed, are those
/// whole lists give, in the order in which each is first listed and under the
/// same arms; and so they are where a statement begins with the facts from
/// before the one it is overlapped with.
#[test]
fn the_facts_at_every_point_are_those_whole_lists_give() {
    let mut random = Stream(0x1853_0001);
    let (mut merged, mut deep, mut bridged, mut left_out) = (0, 0, 0, 0);
    for program in 0..60 {
        let mut maker = Maker::default();
        maker.statements(&mut random, 3, 1, &mut Vec::new());
        let items = format!(
            "fn lists(n0: u64, n1: u64, n2: u64, n3: u64, a0: u64, a1: u64, a2: u64, a3: u64, a4: u64) -> result: unit pure {{\n{}  return unit;\n}}\n",
            maker.text
        );
        with_state_of(&items, "lists", |kept, state| {
            let named = (0..5)
                .map(|at| parameter_value(kept, state, &format!("a{at}")))
                .collect::<Vec<ValueId>>();
            let blocks = state.order().to_vec();
            if program % 2 == 0 {
                // The blocks every path to the last one passes.
                let mut passed = vec![*blocks.last().expect("a block")];
                while let Some(before) = state.fork(start(passed[passed.len() - 1]).block) {
                    passed.push(before.index());
                }
                passed.reverse();
                if passed.len() >= 3 {
                    let begins = 1 + random.below(passed.len() - 2);
                    let ends = begins + 1 + random.below(passed.len() - begins - 1);
                    let begins_at = start(passed[begins]);
                    let number = state.withhold(start(passed[random.below(begins)]), begins_at);
                    state.rejoin(&[(begins_at.block, number)], start(passed[ends]));
                    bridged += 1;
                }
            }
            for step in 0..4 * blocks.len() {
                let fact = Fact::Selection {
                    value: named[random.below(named.len())],
                    selected: Selected::Integer(i128::from(random.below(12) == 0)),
                };
                let block = blocks[random.below(blocks.len())];
                let edges = state.arm_edges(start(block).block);
                if step % 3 == 0 && !edges.is_empty() {
                    state
                        .add_on_edge(edges[random.below(edges.len())], fact)
                        .expect("an edge");
                } else {
                    let index = random.below(end(state, block).index + 1);
                    state.add(
                        Point {
                            index,
                            ..start(block)
                        },
                        fact,
                    );
                }
                if step % 2 == 0 {
                    let block = blocks[random.below(blocks.len())];
                    state.facts_at(end(state, block)).expect("facts");
                }
            }
            let mut points = Vec::new();
            for block in blocks {
                for point in [start(block), end(state, block)] {
                    let facts = state.facts_at(point).expect("facts");
                    let found = by_paths(state, &facts).expect("the conditions are the state's");
                    merged += usize::from(facts.len() < found.len());
                    deep += usize::from(deepest(state, &facts) > 2);
                    points.push((point, found));
                }
                left_out += usize::from(!state.left_out(start(block).block).is_empty());
            }
            let mut lists = Lists::new(state);
            for (point, found) in points {
                let expected = lists.at(point).expect("the lists");
                let shown = || {
                    format!("at {point:?} of\n{items}\nfound {found:#?}\nexpected {expected:#?}")
                };
                assert_eq!(found.len(), expected.len(), "{}", shown());
                assert_eq!(
                    found.iter().collect::<HashSet<_>>(),
                    expected.iter().collect::<HashSet<_>>(),
                    "{}",
                    shown()
                );
                assert_eq!(first(&found), first(&expected), "{}", shown());
            }
        });
    }
    assert!(
        merged > 20 && deep > 20 && bridged > 15 && left_out > 5,
        "{merged} points with paths of one fact in one entry, {deep} deeper than two joins, {bridged} functions with overlapped statements, {left_out} joins that leave an arm out"
    );
}

/// [STATE-2, STATE-4] a row of `forks` branches, `many` facts added where
/// each begins and one in its arm: the facts of the arms gone through at the
/// joins, and those added in blocks gone through, however often what holds
/// there is asked.
fn formed(forks: usize, many: usize) -> [usize; 2] {
    let body = (1..=forks)
        .map(|fork| format!("  if n == {fork}_u64 {{\n    let k{fork} = n;\n  }}\n"))
        .collect::<String>();
    let items =
        format!("fn row(n: u64, a: u64) -> result: unit pure {{\n{body}  return unit;\n}}\n");
    let mut work = [0; 2];
    with_state_of(&items, "row", |kept, state| {
        let a = parameter_value(kept, state, "a");
        let mut next = 0;
        let mut add = |state: &mut State<'_>, block: usize| {
            next += 1;
            let selected = Selected::Other(vec![next]);
            state.add(start(block), Fact::Selection { value: a, selected });
        };
        for block in state.order().to_vec() {
            let joins = state.arm_edges(start(block).block).len() != 1;
            for _ in 0..if joins { many } else { 1 } {
                add(state, block);
            }
        }
        counted::take();
        for _ in 0..3 {
            for block in state.order().to_vec() {
                state.facts_at(start(block)).expect("facts");
                state.facts_at(end(state, block)).expect("facts");
            }
        }
        let [joined, placed, _] = counted::take();
        work = [joined, placed];
    });
    work
}

/// [STATE-2, STATE-4] a join goes through what its arms added after their
/// fork, not what was added in the fork's own block or before it; and each
/// fact added in a block is placed once.
#[test]
fn a_join_goes_through_only_what_its_arms_added() {
    let ([few, few_placed], [many, many_placed]) = (formed(8, 5), formed(8, 40));
    eprintln!("joined {few} and {many}, placed {few_placed} and {many_placed}");
    assert!(few > 0, "the arms add facts");
    assert_eq!(
        few, many,
        "the facts gone through at the joins rest on those of the forks' blocks"
    );
    assert_eq!(
        many_placed - few_placed,
        9 * 35,
        "each added fact is placed once"
    );
    let [longer, _] = formed(16, 40);
    assert!(longer <= 3 * many, "{longer} at 16 forks, {many} at 8");
}
