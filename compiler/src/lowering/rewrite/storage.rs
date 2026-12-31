//! Where each root of a function keeps its contents, chosen once from the
//! attached phase, before any loop is outlined: the function and each chunk
//! and wake callback outlined from it share its roots and keep each root the
//! same way, so a binding is held alike in all of them.
//!
//! A root the function owns is kept in a slot of the frame when an access
//! anywhere in the function reaches it in place
//! ([`crate::IrAnalysisInstruction::place_in_place`]), and held as values
//! otherwise. What an incoming reference or a reference variable names, and
//! a constant, is storage the function does not own.

use std::collections::HashSet;

use crate::semantic::{BindingId, CheckedFunction, CheckedPlaceRoot};
use crate::{IrFunction, IrInstruction, IrRootKey};

/// How a root's contents are held.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Storage {
    /// As SSA values: each content is the value last committed.
    Value,
    /// In a slot of the frame whose address the binding carries, because
    /// an access reaches the root in place.
    Address,
    /// In storage the function does not own as values.
    Memory,
}

/// The storage of each root of one function, by root id.
#[derive(Clone, Debug)]
pub(crate) struct Storages {
    by_root: Vec<Storage>,
    /// The bindings whose roots are kept in a slot.
    slots: HashSet<BindingId>,
}

impl Storages {
    /// The storage of each root of `function`, an attached-phase body of
    /// `checked`, whose parameters say which bindings come in by reference.
    pub(crate) fn of(function: &IrFunction, checked: &CheckedFunction) -> Self {
        let roots = &function.analysis.roots;
        let mut in_place = vec![false; roots.len()];
        for instruction in function.blocks.iter().flat_map(|block| &block.instructions) {
            if let IrInstruction::Analysis(instruction) = instruction
                && let Some(place) = instruction.place_in_place()
                && let Some(place) = function.analysis.places.get(place.index())
                && let Some(reached) = in_place.get_mut(place.base.index())
            {
                *reached = true;
            }
        }
        // A holder's own storage root stands for what its paths name, which
        // the function does not own.
        let unowned = roots
            .iter()
            .filter_map(|root| match root.key {
                IrRootKey::Holder(binding) => Some(binding),
                IrRootKey::Storage(_) => None,
            })
            .chain(
                checked
                    .parameters
                    .iter()
                    .filter(|parameter| parameter.mode.is_reference())
                    .map(|parameter| parameter.binding),
            )
            .collect::<HashSet<_>>();
        let mut slots = HashSet::new();
        let by_root = roots
            .iter()
            .zip(in_place)
            .map(|(root, in_place)| match root.key {
                IrRootKey::Holder(_) => Storage::Value,
                IrRootKey::Storage(CheckedPlaceRoot::Binding(binding))
                    if unowned.contains(&binding) =>
                {
                    Storage::Memory
                }
                IrRootKey::Storage(CheckedPlaceRoot::Binding(binding)) if in_place => {
                    slots.insert(binding);
                    Storage::Address
                }
                IrRootKey::Storage(CheckedPlaceRoot::Binding(_)) => Storage::Value,
                IrRootKey::Storage(CheckedPlaceRoot::Constant(_)) => Storage::Memory,
            })
            .collect();
        Self { by_root, slots }
    }

    /// The storage of each root, by root id.
    pub(crate) fn by_root(&self) -> Vec<Storage> {
        self.by_root.clone()
    }

    /// The bindings whose roots are kept in a slot.
    pub(crate) const fn slots(&self) -> &HashSet<BindingId> {
        &self.slots
    }
}
