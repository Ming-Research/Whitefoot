//! [PAR-1] which layers of a certified loop's body may overlap together with
//! its iterations.
//!
//! An iteration of the loop runs a permitted loop inside it, and a run of
//! statements, in no order, so where such a layer overlaps too, an access
//! inside it may happen before what an earlier iteration or an earlier member
//! establishes holds. The certificate is therefore judged again with those
//! facts withheld: a withheld loop's accesses are recorded in one walk of its
//! body that assumes no header invariant, and each member of a withheld run
//! from a state in which no call of an earlier member has told what it
//! ensures. In both, only what the walk proves again holds, as in one
//! execution of a certified loop's body. The walk's state goes on with every
//! fact: after the layer has ended, all of them hold.
//!
//! An answer only takes permission away. A proof that reaches a structural
//! ceiling is one the certificate does without.

use super::super::super::model::CheckedLoopInvariant;
use super::*;

/// What one certificate is asked: how much of the layers inside its loop it
/// holds beside, all of them withheld at once.
#[derive(Clone, Debug)]
pub(crate) struct Question {
    pub(crate) certified: CheckedLoopId,
    /// Loops inside whose iterations overlap, which the certificate is known
    /// to hold beside.
    pub(crate) held: Vec<WithheldLoop>,
    /// The loops asked about.
    pub(crate) loops: Vec<WithheldLoop>,
    /// The runs asked about: each member by its statement's node, in order.
    pub(crate) runs: Vec<Vec<NodePath>>,
    /// How many times the certificate may still be judged. A layer then keeps
    /// its permission only where a judgment before left nothing open in it.
    pub(crate) most: usize,
}

/// One permitted loop with a header invariant.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct WithheldLoop {
    pub(crate) id: CheckedLoopId,
    pub(crate) node: NodePath,
}

/// What one certificate does not hold beside, each with whether a judgment
/// showed that the certificate needs what it establishes. Without one, the
/// judgments ran out or could not tell which layer it needs.
#[derive(Clone, Debug, Default)]
pub(crate) struct Answer {
    /// The loops asked about whose iterations may not overlap.
    pub(crate) loops: BTreeMap<CheckedLoopId, bool>,
    /// The members of runs asked about that may not overlap one before them.
    pub(crate) members: BTreeMap<NodePath, bool>,
    /// How many times the certificate was judged.
    pub(crate) judged: usize,
}

/// The layers withheld in one judgment.
#[derive(Clone, Default, Eq, PartialEq)]
struct Layers {
    loops: Vec<WithheldLoop>,
    runs: Vec<Vec<NodePath>>,
}

impl Layers {
    fn with(&self, other: &Self) -> Self {
        let mut both = self.clone();
        both.loops.extend(other.loops.iter().cloned());
        both.runs.extend(other.runs.iter().cloned());
        both
    }

    /// Whether both hold the same layers, in any order.
    fn same(&self, other: &Self) -> bool {
        self.loops.len() == other.loops.len()
            && self.runs.len() == other.runs.len()
            && self.loops.iter().all(|layer| other.loops.contains(layer))
            && self.runs.iter().all(|run| other.runs.contains(run))
    }

    /// Whether each pair left `open` has an access in one of the layers.
    fn explain(&self, open: &[[NodePath; 2]]) -> bool {
        !open.is_empty()
            && open.iter().all(|pair| {
                pair.iter().any(|node| {
                    self.loops.iter().any(|layer| inside(&layer.node, node))
                        || self
                            .runs
                            .iter()
                            .any(|run| run.iter().skip(1).any(|member| inside(member, node)))
                })
            })
    }

    /// Takes out the layers no pair left `open` has an access in.
    fn take_untouched(&mut self, open: &[[NodePath; 2]]) -> Self {
        let (touched, free) = std::mem::take(&mut self.loops)
            .into_iter()
            .partition(|layer| touches(open, &layer.node));
        self.loops = touched;
        let (touched, runs) = std::mem::take(&mut self.runs)
            .into_iter()
            .partition(|run| run.iter().skip(1).any(|member| touches(open, member)));
        self.runs = touched;
        Self { loops: free, runs }
    }
}

/// What the walk is asked, and what it withholds now: nothing, except where a
/// certificate is asked.
#[derive(Default)]
pub(super) struct Together {
    pub(super) questions: Vec<Question>,
    pub(super) answers: BTreeMap<CheckedLoopId, Answer>,
    layers: Layers,
    /// Whether the walk advances the state over an earlier member of a
    /// withheld run, whose calls do not tell what they ensure.
    pub(super) silent: bool,
}

fn inside(outer: &NodePath, node: &NodePath) -> bool {
    node.components().starts_with(outer.components())
}

fn touches(open: &[[NodePath; 2]], layer: &NodePath) -> bool {
    open.iter().flatten().any(|node| inside(layer, node))
}

/// The layers asked about, outer ones first: every layer comes after those it
/// lies in.
fn levels(question: &Question) -> Vec<Layers> {
    let mut levels = BTreeMap::<usize, Layers>::new();
    for layer in &question.loops {
        let around = question
            .loops
            .iter()
            .filter(|outer| outer.id != layer.id && inside(&outer.node, &layer.node))
            .count();
        levels.entry(around).or_default().loops.push(layer.clone());
    }
    for run in &question.runs {
        let around = question
            .runs
            .iter()
            .filter(|outer| {
                *outer != run
                    && run.first().is_some_and(|first| {
                        outer
                            .iter()
                            .any(|member| member != first && inside(member, first))
                    })
            })
            .count();
        levels.entry(around).or_default().runs.push(run.clone());
    }
    levels.into_values().collect()
}

/// What yields in one level: a loop, or a member of a run, which then begins a
/// run of its own.
enum Yields {
    Loop(CheckedLoopId),
    Member(NodePath),
}

impl Yields {
    fn put(&self, judged: bool, answer: &mut Answer) {
        match self {
            Self::Loop(id) => answer.loops.insert(*id, judged),
            Self::Member(member) => answer.members.insert(member.clone(), judged),
        };
    }

    fn take(&self, answer: &mut Answer) {
        match self {
            Self::Loop(id) => answer.loops.remove(id),
            Self::Member(member) => answer.members.remove(member),
        };
    }
}

impl Layers {
    /// What the pairs left `open` may need to yield: whatever an access of one
    /// lies in, or everything where `open` is none.
    fn needed(&self, open: Option<&[[NodePath; 2]]>) -> Vec<Yields> {
        let needs = |layer: &NodePath| open.is_none_or(|open| touches(open, layer));
        let loops = self
            .loops
            .iter()
            .filter(|layer| needs(&layer.node))
            .map(|layer| Yields::Loop(layer.id));
        let members = self
            .runs
            .iter()
            .flat_map(|run| run.iter().skip(1))
            .filter(|member| needs(member))
            .map(|member| Yields::Member(member.clone()));
        loops.chain(members).collect()
    }

    /// The layers that still overlap once what `answer` names has yielded.
    fn beside(&self, answer: &Answer) -> Self {
        let mut runs = Vec::new();
        for run in &self.runs {
            let mut left: Vec<NodePath> = Vec::new();
            for member in run {
                if answer.members.contains_key(member) {
                    runs.push(std::mem::take(&mut left));
                }
                left.push(member.clone());
            }
            runs.push(left);
        }
        runs.retain(|run| run.len() >= 2);
        Self {
            loops: self
                .loops
                .iter()
                .filter(|layer| !answer.loops.contains_key(&layer.id))
                .cloned()
                .collect(),
            runs,
        }
    }
}

impl Walker<'_> {
    /// Walks the function once more and answers `questions` about its
    /// certified loops. A certificate the walk does not reach has no answer.
    pub(in super::super) fn ask(
        &mut self,
        questions: Vec<Question>,
    ) -> BTreeMap<CheckedLoopId, Answer> {
        self.together.questions = questions;
        self.run();
        std::mem::take(&mut self.together.answers)
    }

    /// Answers the question asked of a certified loop where its walk begins.
    ///
    /// All layers are withheld at once first. If the certificate does not hold
    /// then, a layer no open pair has an access in is not what it needs, and
    /// keeps its permission. The others are withheld level by level, outer
    /// ones first, so that where two cannot both overlap the outer keeps its
    /// permission. What yields gives its accesses back every fact withheld
    /// from them, and an access outside it loses none, so what held in a
    /// judgment still holds after. Where more than one thing yields in a
    /// level, each is tried again with the others still yielding, and keeps
    /// its overlap where the certificate then holds.
    pub(super) fn answer(&mut self, certificate: &Certificate<'_>) {
        let Some(at) = self
            .together
            .questions
            .iter()
            .position(|question| question.certified == certificate.id)
        else {
            return;
        };
        let question = self.together.questions[at].clone();
        let mut answer = Answer::default();
        let mut held = Layers {
            loops: question.held.clone(),
            runs: Vec::new(),
        };
        let mut levels = levels(&question);
        let asked = levels
            .iter()
            .fold(Layers::default(), |asked, level| asked.with(level));
        let all = held.with(&asked);
        let mut left = question.most;
        // The pairs a judgment leaves open, none where the certificate holds.
        let mut ask = |walker: &mut Self, layers: &Layers| {
            left = left.checked_sub(1)?;
            Some(walker.open_beside(certificate, layers))
        };
        let together = ask(self, &all);
        let holds = |judged: &Option<Option<Vec<_>>>| matches!(judged, Some(None));
        if holds(&together) {
            levels.clear();
        }
        let first = together
            .as_ref()
            .and_then(|open| open.as_deref())
            .filter(|open| asked.explain(open));
        if let Some(open) = first {
            for level in &mut levels {
                held = held.with(&level.take_untouched(open));
            }
            levels.retain(|level| *level != Layers::default());
        }
        for level in levels {
            let asked = held.with(&level);
            let judged = if asked.same(&all) {
                together.clone()
            } else {
                ask(self, &asked)
            };
            let (yields, shown) = match &judged {
                Some(None) => (Vec::new(), true),
                Some(Some(open)) => {
                    let explained = level.explain(open);
                    let single = level.loops.len() + level.runs.len() == 1;
                    (
                        level.needed(explained.then_some(open.as_slice())),
                        explained || single,
                    )
                }
                // No judgment is left. One before still tells which layers
                // the certificate does without.
                None => (level.needed(first), false),
            };
            for layer in &yields {
                layer.put(shown, &mut answer);
            }
            // The certificate may need only some of them to yield.
            if yields.len() >= 2 {
                for layer in &yields {
                    layer.take(&mut answer);
                    let judged = ask(self, &held.with(&level.beside(&answer)));
                    if !holds(&judged) {
                        layer.put(judged.is_some(), &mut answer);
                    }
                }
            }
            held = held.with(&level.beside(&answer));
        }
        answer.judged = question.most - left;
        self.together.questions[at].most = left;
        // One loop can be walked under several object-identity cases, and
        // each has to hold.
        let given = self.together.answers.entry(question.certified).or_default();
        for (id, judged) in answer.loops {
            *given.loops.entry(id).or_default() |= judged;
        }
        for (member, judged) in answer.members {
            *given.members.entry(member).or_default() |= judged;
        }
        given.judged += answer.judged;
    }

    /// Judges a certificate with the facts of `layers` withheld: the pairs it
    /// leaves open, or `None` where it holds.
    fn open_beside(
        &mut self,
        certificate: &Certificate<'_>,
        layers: &Layers,
    ) -> Option<Vec<[NodePath; 2]>> {
        self.together.layers = layers.clone();
        let separated = self.separate(certificate, true);
        self.together.layers = Layers::default();
        (separated.failure.is_some() || separated.beyond_arithmetic).then_some(separated.open)
    }

    /// Whether a loop's accesses are recorded in a walk of their own, after
    /// the one that finds the state it leaves: a withheld loop's, and any
    /// loop's whose invariants are proved again, so that no round it takes to
    /// find them records a withheld layer inside again.
    pub(super) fn records_apart(&self, id: CheckedLoopId) -> bool {
        self.recording.is_some()
            && self.together.layers != Layers::default()
            && (self.alone == Alone::Proved || self.withholds(id))
    }

    fn withholds(&self, id: CheckedLoopId) -> bool {
        self.together
            .layers
            .loops
            .iter()
            .any(|layer| layer.id == id)
    }

    pub(super) fn walk_recorded_apart(
        &mut self,
        inner: &Inner<'_>,
        affine: &[CheckedLoopInvariant],
        invariants: Vec<CheckedRangeClause>,
    ) -> (Round, Vec<CheckedLoopInvariant>, Vec<CheckedRangeClause>) {
        let looped = self.cite.clone();
        let recording = self.recording.take();
        let settled = self.walk_settled(inner, affine, invariants);
        self.recording = recording;
        self.cite = looped;
        self.recorded_only(|walker| {
            if !walker.withholds(inner.id) {
                walker.round(inner, &settled.1, &settled.2);
            } else if walker.alone == Alone::Proved {
                walker.round(inner, &[], &[]);
            } else {
                // A walk that assumes the invariants may miss a write one
                // without them reaches.
                walker.alone = Alone::Proved;
                let binder = inner.counted.map(|(binder, ..)| binder);
                let modified = walker.modified(inner.entry, inner.body, binder);
                let inner = Inner {
                    entry: inner.entry,
                    modified: &modified,
                    id: inner.id,
                    counted: inner.counted,
                    body: inner.body,
                };
                walker.round(&inner, &[], &[]);
            }
        });
        settled
    }

    /// Runs `walk` for the accesses it records: what else it leaves is
    /// forgotten, the invariants it could not prove included.
    fn recorded_only(&mut self, walk: impl FnOnce(&mut Self)) {
        let recorded = self.recorded();
        let dropped = self.again.dropped.clone();
        let alone = self.alone;
        walk(self);
        self.alone = alone;
        self.again.dropped = dropped;
        self.leave_since(&recorded);
    }

    /// How many statements the withheld run `statement` begins has.
    pub(super) fn overlapped_run_at(&self, statement: &CheckedStatement) -> Option<usize> {
        self.together
            .layers
            .runs
            .iter()
            .find(|run| run.first() == Some(statement.statement_path()))
            .map(Vec::len)
    }

    /// Records the accesses of a withheld run, each member's from a state that
    /// holds what the members before it did and nothing their calls ensure.
    /// The first member of one that begins with the last of another, where
    /// `first_recorded`, has its accesses recorded there.
    pub(super) fn overlapped_run(
        &mut self,
        state: &State,
        members: &[CheckedStatement],
        first_recorded: bool,
    ) {
        self.recorded_only(|walker| {
            let mut state = state.clone();
            for (index, member) in members.iter().enumerate() {
                if index > 0 || !first_recorded {
                    let _ = walker.statement(state.clone(), member);
                }
                if index + 1 == members.len() {
                    return;
                }
                let recording = walker.recording.take();
                let functions = walker.functions;
                if super::super::ensures_something(member, |callee| {
                    functions.get(callee.0 as usize).copied()
                }) {
                    // What ordinary entailment read, and what an invariant of
                    // this member says, may rest on what its calls ensure.
                    walker.alone = Alone::Proved;
                    walker.together.silent = true;
                }
                let after = walker.statement(state, member);
                walker.together.silent = false;
                walker.recording = recording;
                let Some(after) = after else {
                    return;
                };
                state = after;
            }
        });
    }
}

#[cfg(test)]
mod tests {
    use super::super::alone::tests::{asked, nest};
    use crate::semantic::permission::JUDGMENTS;

    /// A certified loop with `depth` loops nested in it, each reading an
    /// element only its own invariant keeps in the outer iteration's four.
    fn needed(depth: usize) -> String {
        let mut open = String::new();
        let mut close = String::new();
        for level in 1..=depth {
            let indent = "  ".repeat(level + 1);
            open.push_str(&format!(
                "{indent}for (
{indent}  j{level} in 0_u64..steps,
{indent}  invariant few{level}: j{level} <= 3_u64
{indent}) {{
{indent}  let p{level} = base +wrap j{level};
{indent}  if p{level} < out^.len {{
{indent}    let v{level} = out^[p{level}];
{indent}  }}
{indent}  if 3_u64 <= j{level} {{
{indent}    loop @spin{level} {{
{indent}      let idle{level} = 0_u64;
{indent}    }}
{indent}  }}
"
            ));
            close = format!("{indent}}}\n{close}");
        }
        format!(
            "fn spread(count: u64, steps: u64, out: &[u64]) -> result: u64 writes(out) contract {{
  requires count <= 1000_u64;
}} {{
  for (
    k in 0_u64..count,
    apart(a, b) {{
    }}
  ) {{
    let base = k * 4_u64;
    if base < out^.len {{
      set out^[base] = k;
    }}
{open}{close}  }}
  return 0_u64;
}}

fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}
"
        )
    }

    /// Every loop inside may overlap, and the first judgment holds. Each loop
    /// is walked once for the state it leaves and once for its accesses, and
    /// only the walk for its accesses records the loops inside it.
    #[test]
    fn asking_walks_a_loop_once_more_per_loop_around_it() {
        for depth in [2, 4, 6] {
            let executions = asked(&nest(depth, true));
            assert_eq!(executions.len(), 2, "depth {depth}: one judgment");
            for execution in executions {
                assert_eq!(
                    execution,
                    (1..=depth).map(|level| level + 1).collect::<Vec<_>>(),
                    "depth {depth}"
                );
            }
        }
    }

    /// The number of judgments does not grow with the nesting past a bound.
    #[test]
    fn a_certificate_is_judged_again_a_bounded_number_of_times() {
        let judged = |depth| asked(&needed(depth)).len() / 2;
        assert_eq!(judged(1), 1);
        assert_eq!(judged(2), 3);
        assert_eq!(judged(5), judged(6));
        assert!(judged(6) <= JUDGMENTS);
    }

    #[test]
    fn a_certificate_with_nothing_to_withhold_is_not_judged_again() {
        let bare = needed(1).replace("      invariant few1: j1 <= 3_u64\n", "");
        let bare = bare.replace(
            "    for (\n      j1 in 0_u64..steps,\n    ) {",
            "    for (j1 in 0_u64..3_u64) {",
        );
        let bare = bare.replace(
            "      if 3_u64 <= j1 {
        loop @spin1 {
          let idle1 = 0_u64;
        }
      }
",
            "",
        );
        assert!(bare.contains("for (j1 in") && !bare.contains("spin1"));
        assert_eq!(asked(&bare), Vec::<Vec<usize>>::new());
        assert_eq!(asked(&nest(2, false)), Vec::<Vec<usize>>::new());
    }
}
