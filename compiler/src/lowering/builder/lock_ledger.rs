//! Developer observations of the lock requests actually emitted by lowering.
//! `on every path` means every path in the emitted atomic-body control-flow
//! graph reaches a request before leaving or cycling; no constant or proof
//! feasibility is inferred. `on some paths` requires a conditional bypass.
//! Requests are recorded before the taken-word test: that internal test skips
//! only a group already held, and runtime suspension resumes acquisition.
//! `never` means no request is reachable in this graph. SHARE-2 requires the
//! guard or block to name every target, and proof-only names do not satisfy
//! that rule, so this is not a way to admit unused targets.

use crate::{IrBlockId, IrTerminator, SourceDescription};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

#[derive(Clone, Debug)]
pub(in crate::lowering) struct AtomicLedger {
    site: SourceDescription,
    groups: Vec<GroupLedger>,
    pub(in crate::lowering) body_entry: Option<IrBlockId>,
    pub(in crate::lowering) exits: HashSet<IrBlockId>,
}

#[derive(Clone, Debug)]
struct GroupLedger {
    names: String,
    state: String,
    requests: Vec<TakeSite>,
}

#[derive(Clone, Debug)]
struct TakeSite {
    block: IrBlockId,
    source: SourceDescription,
    before_guard: bool,
    taken_with: Option<usize>,
}

impl AtomicLedger {
    pub(in crate::lowering) fn new(site: SourceDescription) -> Self {
        Self {
            site,
            groups: Vec::new(),
            body_entry: None,
            exits: HashSet::new(),
        }
    }

    pub(in crate::lowering) fn push_group(&mut self, names: String, state: String) {
        self.groups.push(GroupLedger {
            names,
            state,
            requests: Vec::new(),
        });
    }

    pub(in crate::lowering) fn request(
        &mut self,
        index: usize,
        block: IrBlockId,
        direct: &BTreeMap<usize, SourceDescription>,
        before_guard: bool,
    ) {
        // This is the same ordered prefix that take_groups_through emits.
        let trigger = direct.range(index..).next();
        let source = trigger
            .map(|(_, source)| source.clone())
            .unwrap_or_else(|| self.site.clone());
        let taken_with = trigger
            .map(|(group, _)| *group)
            .filter(|group| *group != index);
        self.groups[index].requests.push(TakeSite {
            block,
            source,
            before_guard,
            taken_with,
        });
    }

    /// Gives every block the ledger names its place in a new order.
    pub(in crate::lowering) fn renumber(&mut self, renumber: impl Fn(IrBlockId) -> IrBlockId) {
        for group in &mut self.groups {
            for request in &mut group.requests {
                request.block = renumber(request.block);
            }
        }
        self.body_entry = self.body_entry.map(&renumber);
        self.exits = self.exits.iter().map(|block| renumber(*block)).collect();
    }

    /// One line for each group, read over the blocks `terminator` gives,
    /// of `count` blocks.
    pub(in crate::lowering) fn render<'b>(
        &self,
        function: &str,
        count: usize,
        terminator: impl Fn(IrBlockId) -> Option<&'b IrTerminator>,
    ) -> Vec<SourceDescription> {
        self.groups
            .iter()
            .map(|group| {
                let eager = group.requests.iter().position(|site| site.before_guard);
                let (classification, first) = if let Some(index) = eager {
                    ("before the guard", vec![index])
                } else {
                    let paths = self.first_requests(group, count, &terminator);
                    let classification = if paths.first.is_empty() {
                        "never"
                    } else if paths.bypass && paths.conditional {
                        "on some paths"
                    } else {
                        "on every path"
                    };
                    (classification, paths.first)
                };
                let mut line = SourceDescription::literal(format!("LOCK {function}  "));
                line.append(&self.site);
                line.push_text(format!(
                    "  targets({}): {}  {classification}",
                    group.names, group.state,
                ));
                if !first.is_empty() {
                    let uses = first
                        .iter()
                        .map(|index| {
                            let source = &group.requests[*index].source;
                            (source.identity(), source)
                        })
                        .collect::<BTreeMap<_, _>>();
                    line.push_text("; first use ");
                    for (index, source) in uses.into_values().enumerate() {
                        if index != 0 {
                            line.push_text(" | ");
                        }
                        line.append(source);
                    }
                    let causes = first
                        .iter()
                        .filter_map(|index| {
                            let site = &group.requests[*index];
                            site.taken_with.map(|later| {
                                let mut cause = SourceDescription::literal(format!(
                                    "targets({}) at ",
                                    self.groups[later].names,
                                ));
                                cause.append(&site.source);
                                (cause.identity(), cause)
                            })
                        })
                        .collect::<BTreeMap<_, _>>();
                    if !causes.is_empty() {
                        line.push_text("; taken with ");
                        for (index, cause) in causes.into_values().enumerate() {
                            if index != 0 {
                                line.push_text(" | ");
                            }
                            line.append(&cause);
                        }
                    }
                }
                line
            })
            .collect()
    }

    fn first_requests<'b>(
        &self,
        group: &GroupLedger,
        count: usize,
        terminator: &impl Fn(IrBlockId) -> Option<&'b IrTerminator>,
    ) -> Paths {
        let mut paths = Paths::default();
        let Some(entry) = self.body_entry else {
            return paths;
        };
        // Iterative depth-first traversal detects a path that can cycle
        // forever before its first request, as well as an early leaving edge.
        let mut requests_by_block: HashMap<IrBlockId, Vec<usize>> = HashMap::new();
        for (index, site) in group.requests.iter().enumerate() {
            if !site.before_guard {
                requests_by_block.entry(site.block).or_default().push(index);
            }
        }
        let mut colors = vec![0u8; count];
        let mut pending = vec![(entry, false)];
        let mut first = BTreeSet::new();
        while let Some((block, leaving)) = pending.pop() {
            let index = block.index();
            if leaving {
                colors[index] = 2;
                continue;
            }
            if colors[index] == 1 {
                paths.bypass = true;
                continue;
            }
            if colors[index] == 2 {
                continue;
            }
            if let Some(requests) = requests_by_block.get(&block) {
                first.extend(requests.iter().copied());
                colors[index] = 2;
                continue;
            }
            if self.exits.contains(&block) {
                paths.bypass = true;
                colors[index] = 2;
                continue;
            }
            colors[index] = 1;
            pending.push((block, true));
            let mut successors = match terminator(block) {
                Some(IrTerminator::Jump { target, .. }) => {
                    pending.push((*target, false));
                    continue;
                }
                Some(IrTerminator::Match { targets, .. }) => targets
                    .iter()
                    .map(|target| target.block())
                    .collect::<Vec<_>>(),
                Some(IrTerminator::IntegerMatch {
                    targets, default, ..
                }) => targets
                    .iter()
                    .map(|target| target.block())
                    .chain(default.iter().copied())
                    .collect::<Vec<_>>(),
                Some(IrTerminator::Return { .. } | IrTerminator::Unreachable) | None => {
                    paths.bypass = true;
                    continue;
                }
            };
            successors.sort_by_key(|target| target.index());
            successors.dedup();
            paths.conditional |= successors.len() > 1;
            paths.bypass |= successors.is_empty();
            pending.extend(successors.into_iter().rev().map(|target| (target, false)));
        }
        paths.first = first.into_iter().collect();
        paths
    }
}

#[derive(Default)]
struct Paths {
    first: Vec<usize>,
    bypass: bool,
    conditional: bool,
}
