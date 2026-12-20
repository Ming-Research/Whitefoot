//! Research probe for the carried invariant comparison (#1106). prepare.sh
//! stages it as a child of the compiler's invariant module in a throwaway
//! copy of the sources, with probe.patch; the repository's compiler has no
//! such module.
//!
//! While a test has started it on its thread, the probe keeps each carried
//! set the walk computes: the line of the boundary function that asked, the
//! point the walk was at, the root type, the prefixes the walk took and its
//! ordered list. It also gives the owned-part graph of a root type in the
//! shape of the model's `CarryInputs`: each type instance reached, its
//! steps in order with their targets, and the invariants it declares.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::fmt::Write;
use std::panic::Location;

use super::super::relation::{Formed, Step};
use super::super::sources::contracts::ContractTable;
use super::super::sources::Goal;
use super::super::sources::derivation::Judged;
use super::super::state::{Point, StateFailure, Types};
use super::{Carried, own_bound_variables, owned_parts};
use crate::semantic::model::{CheckedNominalKind, CheckedReleaseClass, CheckedType, NominalId};

/// One carried set the walk computed.
pub(crate) struct Call {
    pub(crate) questions: Vec<Question>,
    pub(crate) slot: Option<u32>,
    pub(crate) guard: Option<Point>,
    /// The line in the compiler's source of the function that asked.
    pub(crate) line: u32,
    pub(crate) file: &'static str,
    /// The point the walk was at, where it had reached one.
    pub(crate) point: Option<Point>,
    pub(crate) root: CheckedType,
    /// The parts the walk visited, the root's included.
    pub(crate) prefixes: usize,
    /// Each carried invariant: its path, its declaring type and its place
    /// among that type's invariants.
    pub(crate) items: Vec<(Vec<Step>, NominalId, Option<usize>)>,
}

#[derive(Debug, Eq, PartialEq)]
pub(crate) struct Question {
    pub(crate) sequence: usize,
    pub(crate) item: usize,
    pub(crate) at: Point,
    pub(crate) goal: Goal,
    pub(crate) draft: bool,
    pub(crate) answered: bool,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) enum Arm {
    #[default]
    Original,
    Reverse,
    Cached,
    Grouped,
}

/// Negative control on the actual replay input, before One can decline it.
pub(crate) fn alter_clause(goal: &mut Goal) {
    let super::super::sources::Claim::Clause { clause, roots, .. } = &mut goal.claim else { return };
    if arm() != Arm::Reverse {
        return;
    }
    let Ok(change) = std::env::var("CARRY_ALTER_CLAUSE") else { return };
    match change.as_str() {
        "guard" => clause.guards.push(super::super::relation::Relation::False),
        "root" => { assert!(!roots.is_empty()); roots.clear(); }
        _ => panic!("unknown change"),
    }
    eprintln!("altered replay clause {change}");
}

#[derive(Default)]
struct Probe {
    selected: Option<(usize, usize)>,
    sequence: usize,
    slot: Option<u32>,
    guard: Option<Point>,
    point: Option<Point>,
    calls: Vec<Call>,
    arm: Arm,
    lists: HashMap<CheckedType, Vec<Carried>>,
    judgments: Vec<(Point, Goal, Judged)>,
    hits: usize,
    lifts: Option<Lifts>,
}

#[derive(Default)]
struct Lifts {
    consumer: Option<&'static str>,
    duplicate_claim: bool,
    report_progress: bool,
    total: usize,
    // In order of first invocation, keyed by consumer and instruction.
    sites: Vec<(&'static str, Point, usize, usize)>,
}

thread_local! {
    static PROBE: RefCell<Option<Probe>> = const { RefCell::new(None) };
}

/// Starts keeping carried sets on this thread.
pub(crate) fn start() {
    start_arm(Arm::Original);
}

pub(crate) fn start_arm(arm: Arm) {
    let fresh = Probe { arm, ..Probe::default() };
    PROBE.with(|probe| assert!(probe.replace(Some(fresh)).is_none(), "the probe was already started"));
}

/// Opt in for the original calibration walk only. The duplicate control
/// discards the result of one additional call at the first claim.
pub(crate) fn start_lifts(duplicate_claim: bool) {
    start();
    PROBE.with(|slot| {
        slot.borrow_mut().as_mut().unwrap().lifts = Some(Lifts {
            duplicate_claim,
            report_progress: std::env::var_os("CARRY_PROGRESS").is_some(),
            ..Lifts::default()
        });
    });
}

pub(crate) fn consumer(role: &'static str) -> bool {
    PROBE.with(|slot| {
        let mut probe = slot.borrow_mut();
        let Some(lifts) = probe.as_mut().and_then(|p| p.lifts.as_mut()) else {
            return false;
        };
        lifts.consumer = Some(role);
        role == "claim" && std::mem::take(&mut lifts.duplicate_claim)
    })
}

/// Executed at lift entry, before inspecting the formation result.
pub(crate) fn lift_enter(direct: bool) {
    PROBE.with(|slot| {
        let mut probe = slot.borrow_mut();
        let Some(Probe { point, lifts: Some(lifts), .. }) = probe.as_mut() else {
            return;
        };
        let at = point.expect("lift outside the walk");
        let role = lifts.consumer.expect("untagged lift");
        lifts.total += 1;
        let index = lifts.sites.iter().position(|s| (s.0, s.1) == (role, at)).unwrap_or_else(|| {
            lifts.sites.push((role, at, 0, 0));
            lifts.sites.len() - 1
        });
        if direct {
            lifts.sites[index].2 += 1;
        } else {
            lifts.sites[index].3 += 1;
        }
        // Identify the last consumer reached even when the original walk
        // does not return. Only the final report supplies a complete count.
        let count = lifts.sites[index].2 + lifts.sites[index].3;
        if lifts.report_progress && count.is_power_of_two() {
            eprintln!("lift entered {role} at [{},{}] count={count}", at.block.index(), at.index);
        }
    });
}

pub(crate) fn lift_report() -> String {
    PROBE.with(|slot| {
        let probe = slot.borrow();
        let lifts = probe.as_ref().unwrap().lifts.as_ref().expect("lift counting started");
        let sites: Vec<_> = lifts.sites.iter().map(|(role, at, direct, nonempty)| {
            format!(r#"["{role}",[{},{}],{direct},{nonempty}]"#, at.block.index(), at.index)
        }).collect();
        format!(r#"{{"total":{},"sites":[{}]}}"#, lifts.total, sites.join(","))
    })
}

/// Stops keeping and gives what was kept.
pub(crate) fn finish() -> Vec<Call> {
    PROBE.with(|probe| probe.take().expect("the probe started").calls)
}

pub(crate) fn hits() -> usize {
    PROBE.with(|probe| probe.borrow().as_ref().unwrap().hits)
}

pub(crate) fn arm() -> Arm {
    PROBE.with(|probe| probe.borrow().as_ref().map_or(Arm::Original, |probe| probe.arm))
}

// One cache per walk of one form. Its types and contract table stay fixed.
pub(crate) fn cached(ty: CheckedType) -> Option<Vec<Carried>> {
    PROBE.with(|slot| {
        let mut probe = slot.borrow_mut();
        let probe = probe.as_mut()?;
        let list = probe.lists.get(&ty)?;
        probe.hits += 1;
        Some(list.clone())
    })
}

// A batch of draft obligations at one boundary publishes no facts
// between goals. Start over even when the next batch has the same point.
pub(crate) fn begin_batch() {
    PROBE.with(|probe| {
        if let Some(probe) = probe.borrow_mut().as_mut() {
            probe.judgments.clear();
        }
    });
}

pub(crate) fn grouped(
    at: Point,
    goal: &Goal,
    judge: impl FnOnce() -> Result<Option<Judged>, StateFailure>,
) -> Result<Option<Judged>, StateFailure> {
    let found = PROBE.with(|slot| {
        let mut probe = slot.borrow_mut();
        let probe = probe.as_mut()?;
        let (_, _, answer) = probe.judgments.iter().find(|(point, existing, _)| *point == at && existing == goal)?;
        probe.hits += 1;
        Some(answer.clone())
    });
    if found.is_some() {
        return Ok(found);
    }
    let result = judge()?;
    if let Some(answer) = &result {
        PROBE.with(|slot| slot.borrow_mut().as_mut().unwrap().judgments.push((at, goal.clone(), answer.clone())));
    }
    Ok(result)
}

/// The walk is at `point`.
pub(crate) fn at(point: Point) {
    PROBE.with(|probe| {
        if let Some(probe) = probe.borrow_mut().as_mut() {
            probe.point = Some(point);
            probe.guard = None;
            probe.selected = None;
        }
    });
}

/// A record walks all the roots at the boundary it guards. Keep the
/// record point and that boundary's point separately.
pub(crate) fn guard(point: Point) {
    PROBE.with(|probe| {
        if let Some(probe) = probe.borrow_mut().as_mut() {
            probe.guard = Some(point);
        }
    });
}

/// A parameter keeps its original ordinal even if earlier slots were
/// skipped. Results, constructed values and held content have no ordinal.
pub(crate) fn subject(root: &super::super::relation::Root) {
    use super::super::relation::Root;
    PROBE.with(|probe| {
        if let Some(probe) = probe.borrow_mut().as_mut() {
            probe.slot = match root {
                Root::Parameter(slot) => Some(*slot),
                Root::Result(0) => None,
                _ => panic!("unknown carried subject {root:?}"),
            };
        }
    });
}

// The walk concatenates the most recent lists in boundary order. Count
// backwards from their end, including positions already claimed by records.
pub(crate) fn select(width: usize, position: usize, owed: &super::boundary::Owed) {
    PROBE.with(|slot| {
        let mut probe = slot.borrow_mut();
        let Some(probe) = probe.as_mut() else { return };
        let mut left = width - position;
        for (index, call) in probe.calls.iter().enumerate().rev() {
            if left <= call.items.len() {
                let item = call.items.len() - left;
                assert_eq!(call.point, probe.point);
                assert_eq!(&call.items[item].0, &owed.carried.path);
                assert_eq!(call.items[item].1, owed.carried.declaring);
                probe.selected = Some((index, item));
                return;
            }
            left -= call.items.len();
        }
        panic!("missing carried set");
    });
}

// Save the actual input to the derivation before the walk turns None
// into Unsupported::RangeClause. Record goals can also carry assumptions.
pub(crate) fn question(at: Point, goal: &Goal, answered: bool, draft: bool) {
    PROBE.with(|slot| {
        let mut probe = slot.borrow_mut();
        let Some(probe) = probe.as_mut() else { return };
        let Some((index, item)) = probe.selected.take() else {
            assert!(!draft, "carried draft without its path");
            return;
        };
        probe.calls[index].questions.push(Question {
            sequence: probe.sequence, item, at, goal: goal.clone(), draft, answered,
        });
        probe.sequence += 1;
    });
}

/// Keeps one carried set, where the probe is started.
pub(crate) fn record(location: &'static Location<'static>, root: CheckedType, table: &ContractTable, carried: &[Carried], prefixes: usize) {
    PROBE.with(|probe| {
        let mut probe = probe.borrow_mut();
        let Some(probe) = probe.as_mut() else {
            return;
        };
        if probe.arm == Arm::Cached && prefixes > 0 {
            probe.lists.insert(root, carried.to_vec());
        }
        let items = carried
            .iter()
            .map(|item| {
                let rank = table
                    .invariants(item.declaring)
                    .iter()
                    .position(|declared| declared.node == item.invariant.node && declared.spelling == item.invariant.spelling);
                (item.path.clone(), item.declaring, rank)
            })
            .collect();
        probe.calls.push(Call {
            questions: Vec::new(),
            slot: probe.slot.take(),
            guard: probe.guard,
            line: location.line(),
            file: location.file(),
            point: probe.point,
            root,
            prefixes,
            items,
        });
    });
}

/// The place of each step of `path` among the owned-part steps of the type
/// it leaves, from `root`; `None` where a step is not one of them.
pub(crate) fn ordinals(root: CheckedType, path: &[Step], types: Types<'_>) -> Option<Vec<usize>> {
    let mut current = root;
    let mut subscripts = 0;
    let mut places = Vec::new();
    for step in path {
        let parts = owned_parts(current, subscripts, types);
        let place = parts.iter().position(|(part, _)| part == step)?;
        places.push(place);
        current = parts[place].1;
        subscripts += usize::from(matches!(step, Step::Index(_)));
    }
    Some(places)
}

/// The types of one input, each instance reached from a recorded root by
/// owned-part steps, numbered as they are first reached.
#[derive(Default)]
pub(crate) struct Graphs {
    ids: HashMap<CheckedType, usize>,
    rows: Vec<Option<String>>,
    /// Types described again for another function whose description
    /// differed from the first.
    pub(crate) conflicts: Vec<String>,
    described: HashSet<CheckedType>,
}

impl Graphs {
    /// Starts the types of another function's form: each type is described
    /// again once for it and compared with its first description.
    pub(crate) fn next_form(&mut self) {
        self.described.clear();
    }

    /// The number of `ty`, describing it and every type below it.
    pub(crate) fn intern(&mut self, root: CheckedType, types: Types<'_>, table: &ContractTable) -> usize {
        let id = self.id(root);
        let mut pending = vec![root];
        while let Some(ty) = pending.pop() {
            if !self.described.insert(ty) {
                continue;
            }
            let (row, below) = self.describe(ty, types, table);
            let number = self.id(ty);
            match &self.rows[number] {
                Some(first) if *first != row => self.conflicts.push(format!("{number}: {first} / {row}")),
                Some(_) => {}
                None => self.rows[number] = Some(row),
            }
            pending.extend(below);
        }
        id
    }

    fn id(&mut self, ty: CheckedType) -> usize {
        let next = self.ids.len();
        let id = *self.ids.entry(ty).or_insert(next);
        if id == self.rows.len() {
            self.rows.push(None);
        }
        id
    }

    fn describe(&mut self, ty: CheckedType, types: Types<'_>, table: &ContractTable) -> (String, Vec<CheckedType>) {
        let nominal = match ty {
            CheckedType::Nominal(nominal) => types.nominals.get(nominal.0 as usize),
            _ => None,
        };
        let (key, kind) = match nominal {
            Some(declared) => (
                format!("{}#{}", declared.name, declared.id.0),
                match &declared.kind {
                    CheckedNominalKind::Struct { .. } => "struct",
                    CheckedNominalKind::Enum { .. } => "enum",
                    CheckedNominalKind::Box { release: CheckedReleaseClass::General, .. } => "box",
                    CheckedNominalKind::Box { .. } => "frozen",
                    CheckedNominalKind::Opaque => "opaque",
                    CheckedNominalKind::Shared { .. } => "shared",
                },
            ),
            None => (format!("{ty:?}"), "structural"),
        };
        let labels: Vec<String> = match nominal.map(|declared| &declared.kind) {
            Some(CheckedNominalKind::Struct { fields }) => fields.iter().map(|field| format!("field {}", field.name)).collect(),
            Some(CheckedNominalKind::Enum { variants }) => variants
                .iter()
                .flat_map(|variant| variant.fields.iter().map(move |field| format!("payload {}.{}", variant.name, field.name)))
                .collect(),
            Some(CheckedNominalKind::Box { .. }) => vec!["inner".to_owned()],
            _ => vec!["index".to_owned()],
        };
        let parts = owned_parts(ty, 0, types);
        let mut row = String::new();
        let mut below = Vec::new();
        write!(row, "{{\"key\":{},\"nominal\":{},\"shape\":\"{kind}\",\"steps\":[", quoted(&key), nominal.is_some()).unwrap();
        for (place, (step, target)) in parts.iter().enumerate() {
            let step_kind = match step {
                Step::Index(_) => "index",
                Step::Payload { .. } => "payload",
                Step::Field(_) if kind == "box" => "inner",
                _ => "field",
            };
            let to = self.id(*target);
            let label = labels.get(place).cloned().unwrap_or_else(|| step_kind.to_owned());
            if place > 0 {
                row.push(',');
            }
            write!(row, "{{\"k\":{place},\"kind\":\"{step_kind}\",\"label\":{},\"to\":{to}}}", quoted(&label)).unwrap();
            below.push(*target);
        }
        row.push_str("],\"declares\":[");
        if let CheckedType::Nominal(nominal) = ty {
            for (rank, invariant) in table.invariants(nominal).iter().enumerate() {
                let formed = match &invariant.formed {
                    Ok(Formed::Plain(_)) => "plain",
                    Ok(Formed::Forall(_)) => "forall",
                    Err(_) => "error",
                };
                if rank > 0 {
                    row.push(',');
                }
                write!(
                    row,
                    "{{\"rank\":{rank},\"own\":{},\"formed\":\"{formed}\",\"spelling\":{}}}",
                    own_bound_variables(invariant),
                    quoted(&invariant.spelling)
                )
                .unwrap();
            }
        }
        row.push_str("]}");
        (row, below)
    }

    /// Every type described, in number order, as JSON objects.
    pub(crate) fn rows(&self, inventory: &crate::semantic::check::carry::Inventory) -> Vec<String> {
        let mut terms = vec![None; self.rows.len()];
        for (&ty, &id) in &self.ids {
            terms[id] = inventory.term(ty);
        }
        self.rows
            .iter()
            .enumerate()
            .map(|(id, row)| {
                let row = row.as_deref().unwrap_or("{\"key\":\"undescribed\",\"nominal\":false,\"shape\":\"none\",\"steps\":[],\"declares\":[]}");
                let key = terms[id].map_or_else(|| "null".to_owned(), |k| k.to_string());
                format!("{{\"id\":{id},\"term\":{key},{}", &row[1..])
            })
            .collect()
    }
}

/// `text` as a JSON string.
pub(crate) fn quoted(text: &str) -> String {
    let mut quoted = String::with_capacity(text.len() + 2);
    quoted.push('"');
    for character in text.chars() {
        match character {
            '"' => quoted.push_str("\\\""),
            '\\' => quoted.push_str("\\\\"),
            '\n' => quoted.push_str("\\n"),
            '\t' => quoted.push_str("\\t"),
            other if (other as u32) < 0x20 => write!(quoted, "\\u{:04x}", other as u32).unwrap(),
            other => quoted.push(other),
        }
    }
    quoted.push('"');
    quoted
}
