//! The key sets a reference depends on [SHARE-2]: those a map's entries were
//! selected by on the way to the reference, from the reference's own value,
//! as its places are (`targets`). Every use of a reference finds its entries
//! through them, so a statement that names the reference reads them [PAR-1].

use std::collections::HashSet;

use super::accesses::{Access, AccessKind, Accessed};
use super::table::Subscripts;
use super::targets::{From, Naming, Offset, Origin, Raw};
use super::values::{Node, ValueId};
use super::{Point, State, StateFailure};
use crate::ir::{IrAnalysisInstruction, IrInstruction, IrPlaceId, IrRootId, IrRootKey, IrValueId};
use crate::semantic::model::{CheckedType, IntegerType};

/// What a walk back from one reference has found.
#[derive(Default)]
struct Found {
    /// The subscripts that name the key sets, in the order they were found.
    sets: Vec<IrValueId>,
    /// Whether a selection may have been by a key set nothing here names.
    unknown: bool,
    /// The references still to walk.
    pending: Vec<ValueId>,
}

impl State<'_> {
    /// Adds a read of each key set the reference variable `place` is reached
    /// through depends on at `point`, and an unresolved read, which overlaps
    /// every place, where one of them is not known. A place reached through
    /// no reference variable adds none.
    pub(super) fn dependency_accesses(
        &mut self,
        place: IrPlaceId,
        point: Point,
        subscripts: Subscripts,
        accesses: &mut Vec<Access>,
    ) -> Result<(), StateFailure> {
        // Only a loop's write set asks with no subscripts, and it keeps no
        // read; without a key set in the function nothing is selected by one.
        let form = self.form;
        if matches!(subscripts, Subscripts::Unspecified)
            || !form.analysis.types.contains(&CheckedType::KeySet)
        {
            return Ok(());
        }
        let base = form
            .analysis
            .places
            .get(place.index())
            .ok_or_else(|| StateFailure(format!("place {} is not in the function", place.index())))?
            .base;
        if !matches!(form.analysis.roots[base.index()].key, IrRootKey::Holder(_)) {
            return Ok(());
        }
        let mut found = Found::default();
        match self.content_at(base, point) {
            Some(content) => found.pending.push(self.class(content)?),
            None => found.unknown = true,
        }
        self.walk_dependencies(&mut found)?;
        for set in found.sets {
            let placed = match self.naming_of(set)? {
                Some(naming) => self.named_node(&naming, subscripts)?,
                None => None,
            };
            match placed {
                Some(placed) => {
                    self.placed_accesses(AccessKind::Read, &placed, None, accesses);
                }
                None => found.unknown = true,
            }
        }
        if found.unknown {
            accesses.push(Access {
                kind: AccessKind::Read,
                place: Accessed::Unresolved { within: None },
                argument: None,
            });
        }
        Ok(())
    }

    /// Follows each pending reference to where it was formed, over every arm
    /// of a join, and each key set found to the references it is itself
    /// reached through, whose dependencies the entries inherit [SHARE-2].
    fn walk_dependencies(&mut self, found: &mut Found) -> Result<(), StateFailure> {
        let mut visited = HashSet::new();
        while let Some(value) = found.pending.pop() {
            if !visited.insert(value) {
                continue;
            }
            match self.origin(value)? {
                Some(Origin::Storage(_)) => {}
                Some(Origin::Formed(naming)) => self.formation_dependencies(&naming, found)?,
                Some(Origin::Joined { arms, .. }) => found.pending.extend(arms),
                Some(Origin::Described { places, .. }) => {
                    for (root, path) in places {
                        self.described_dependencies(root, &path, found)?;
                    }
                }
                None => match self.held_key(value) {
                    Some(Some(key)) => self.note_key(key, found)?,
                    Some(None) => {}
                    None => found.unknown = true,
                },
            }
        }
        Ok(())
    }

    /// The key sets the steps of one formation select by, and the reference
    /// it was formed through.
    fn formation_dependencies(
        &mut self,
        naming: &Naming,
        found: &mut Found,
    ) -> Result<(), StateFailure> {
        for step in &naming.below {
            if let Raw::Index(offset) = *step {
                self.note_offset(offset, found)?;
            }
        }
        if let From::Reference(through) = naming.from {
            found.pending.push(through);
        }
        Ok(())
    }

    /// The key sets a place a loop header describes was selected by. A map is
    /// only ever a whole state [TYPE-9], so its key is the first step below a
    /// root that is one, and unknown steps there may hide it.
    fn described_dependencies(
        &mut self,
        root: IrRootId,
        path: &[Raw],
        found: &mut Found,
    ) -> Result<(), StateFailure> {
        for step in path {
            if let Raw::Index(offset) = *step {
                self.note_offset(offset, found)?;
            }
        }
        if matches!(path.first(), Some(Raw::Tail(_)))
            && self
                .root_named(root)?
                .is_some_and(|named| self.types.is_map(named))
        {
            found.unknown = true;
        }
        Ok(())
    }

    fn note_offset(&mut self, offset: Offset, found: &mut Found) -> Result<(), StateFailure> {
        match offset {
            Offset::Ir(value) => self.note_key(value, found),
            // One iteration's subscript names no value the function defines:
            // an integer selects by no key set, and anything else may.
            Offset::Carried(value) => {
                let ty = self.values.named(value).and_then(super::types::Named::ty);
                found.unknown |= ty != Some(CheckedType::Integer(IntegerType::U64));
                Ok(())
            }
        }
    }

    /// Notes the subscript `key` where it is a key set. Every other subscript
    /// is an integer or a key's bytes, on which no reference depends.
    fn note_key(&mut self, key: IrValueId, found: &mut Found) -> Result<(), StateFailure> {
        match self.value_type(key) {
            Some(CheckedType::KeySet) => {}
            Some(_) => return Ok(()),
            None => {
                found.unknown = true;
                return Ok(());
            }
        }
        if found.sets.contains(&key) {
            return Ok(());
        }
        found.sets.push(key);
        match self.naming_of(key)? {
            Some(naming) => self.formation_dependencies(&naming, found),
            None => Ok(()),
        }
    }

    /// The key of the atomic target whose reference `value` is, `Some(None)`
    /// for a target with none; `None` where `value` is no such reference.
    fn held_key(&self, value: ValueId) -> Option<Option<IrValueId>> {
        let Node::Fresh { content, path } = self.values.node(value) else {
            return None;
        };
        if !path.is_empty() {
            return None;
        }
        let Some(super::graph::Def::Instruction { block, index }) =
            self.graph.defs.get(content.index()).copied().flatten()
        else {
            return None;
        };
        match &self.form.blocks[block].instructions[index] {
            IrInstruction::Analysis(IrAnalysisInstruction::Hold { key, .. }) => Some(*key),
            _ => None,
        }
    }
}
