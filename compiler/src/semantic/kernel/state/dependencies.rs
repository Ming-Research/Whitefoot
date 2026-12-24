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
                self.key_set_nodes(reference)?
            }
            None => None,
        };
        let unknown = |place| Access {
            kind: AccessKind::Read,
            place,
            argument: None,
            through: Through::Itself,
        };
        match sets {
            Some(nodes) => {
                for node in nodes {
                    let roots = self.places.roots(node);
                    accesses.push(unknown(Accessed::Places { node, roots }));
                }
            }
            None => accesses.push(unknown(Accessed::Unresolved { within: None })),
        }
        Ok(())
    }
}
