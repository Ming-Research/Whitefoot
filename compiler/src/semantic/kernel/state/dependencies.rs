//! The key sets a reference depends on [SHARE-2]: those a map's entries were
//! selected by on the way to the reference, from the reference's own value,
//! as its places are (`targets`). Every use of a reference finds its entries
//! through them, so a statement that names the reference reads them [PAR-1].

use super::accesses::{Access, AccessKind, Accessed};
use super::sides::Through;
use super::table::Subscripts;
use super::{Point, State, StateFailure};
use crate::ir::{IrPlaceId, IrRootKey};
use crate::semantic::model::CheckedType;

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
        // The one derivation of the key sets a reference follows, as EFF-5
        // and REF-2 ask it.
        let sets = match self.content_at(base, point) {
            Some(content) => {
                let reference = self.class(content)?;
                self.key_sets(reference)?.map(|sets| (reference, sets))
            }
            None => None,
        };
        let read = |place, through| Access {
            kind: AccessKind::Read,
            place,
            argument: None,
            through,
        };
        match sets {
            Some((reference, sets)) => {
                for node in sets.nodes {
                    let roots = self.places.roots(node);
                    accesses.push(read(
                        Accessed::Places { node, roots },
                        Through::KeySets(reference),
                    ));
                }
            }
            None => accesses.push(read(Accessed::Unresolved { within: None }, Through::Itself)),
        }
        Ok(())
    }
}
