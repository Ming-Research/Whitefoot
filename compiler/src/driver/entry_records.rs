//! [MOD-9] The source records an emitted entry module was built from, and
//! when an edited record leaves that module as it was.
//!
//! An entry's module is lowered from every record of its composition. Of those
//! bytes, only the text of `doc` strings reaches neither lowering nor the
//! module [FORM-1, FORM-4]: a `doc` entry ends its line [FORM-2], so rewording
//! one moves no line or column that the module quotes. The record of a module
//! therefore carries a table of the records it was built from, each by its
//! module, role and logical path, the digest of its bytes and the digest of
//! its text with every `doc` string emptied. A build whose records all have
//! their recorded bytes reuses the module with no module verdict, since only
//! a build that composed was recorded. A build with an edited record reuses it
//! only once every module verdict holds, and then only when each edited
//! record's text without its `doc` strings is the recorded one, so a
//! documentation string no longer well formed [FORM-7] is rejected by the
//! verdict of its module before any recorded module stands in for the build.
//!
//! The text without `doc` strings is derived where a record's derivation
//! already exists, when its module's syntax is admitted, and kept in the cache
//! under the digest of the record's bytes, so that a check and a build, in any
//! order, find the same digest without deriving a record again.

use std::collections::HashMap;

use super::{BuildCache, Fields, content_digest, reads};
use crate::syntax::views::SyntaxView;
use crate::{CanonicalSyntaxUnit, ModuleGraph, ModuleId, ModuleRecord, SourceInput, SourceRole};

/// The cache family of the text of a record without its `doc` strings, by the
/// digest of the record's bytes.
pub(super) const RECORD_MEANINGS: &str = "record-meanings";

/// The first field of an encoded table.
const TABLE_VERSION: &[u8] = b"entry-module-records 1";

/// One record of a composition as a build reads it: where it lies and the
/// digest of its bytes. The name a diagnostic prints for it follows the
/// invocation's spelling of its path, so it is no part of the record's
/// identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Read {
    module: String,
    role: &'static str,
    path: String,
    exact: [u8; 32],
}

/// The records of one composition in the order its check reads them, which
/// the emitted module's symbols and type names follow.
pub(super) fn read(graph: &ModuleGraph, selected: &[SourceInput<'_>]) -> Vec<Read> {
    selected
        .iter()
        .map(|input| Read {
            module: graph
                .modules()
                .get(input.module().index())
                .map_or_else(String::new, ModuleRecord::qualified_name),
            role: match input.role() {
                SourceRole::Interface => "interface",
                SourceRole::Implementation => "implementation",
            },
            path: input.logical_path().to_owned(),
            exact: content_digest(input.bytes()),
        })
        .collect()
}

/// One record a module was built from.
#[derive(Clone, Debug, Eq, PartialEq)]
struct Entry {
    module: String,
    role: String,
    path: String,
    exact: [u8; 32],
    /// The digest of the record's text without its `doc` strings, when it was
    /// known: a record without one stands in a build only as it was written.
    meaning: Option<[u8; 32]>,
}

/// How the records of a build stand to the records of a recorded module.
#[derive(Debug, Eq, PartialEq)]
pub(super) enum Comparison {
    /// Every record is the recorded one, byte for byte.
    Same,
    /// The records lie as recorded and these differ in their bytes, by their
    /// place in the composition; the recorded module may stand in for the
    /// build when each means what the recorded one did.
    Changed(Vec<usize>),
    /// The composition has other records, or the recorded module stands only
    /// for the bytes it was built from.
    Different,
}

/// The records a module was built from.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct RecordTable {
    records: Vec<Entry>,
    /// The module quotes text that depends on the bytes of its records, as a
    /// comment of the rejected executable caller does.
    exact_only: bool,
}

impl RecordTable {
    /// The table of a build that read `current`, which lie as `selected`. A
    /// record the `earlier` table holds with the same bytes keeps its
    /// recorded text without `doc` strings, and another takes the one the
    /// `cache` holds for its bytes.
    pub(super) fn build(
        current: &[Read],
        selected: &[SourceInput<'_>],
        earlier: Option<&Self>,
        cache: Option<&BuildCache>,
        exact_only: bool,
    ) -> Self {
        let known = earlier
            .map(|table| {
                table
                    .records
                    .iter()
                    .map(|entry| {
                        (
                            (
                                entry.module.as_str(),
                                entry.role.as_str(),
                                entry.path.as_str(),
                            ),
                            entry,
                        )
                    })
                    .collect::<HashMap<_, _>>()
            })
            .unwrap_or_default();
        let records = current
            .iter()
            .zip(selected)
            .map(|(read, input)| {
                let meaning = known
                    .get(&(read.module.as_str(), read.role, read.path.as_str()))
                    .filter(|entry| entry.exact == read.exact)
                    .and_then(|entry| entry.meaning)
                    .or_else(|| cache.and_then(|cache| recorded_meaning(cache, input.bytes())));
                Entry {
                    module: read.module.clone(),
                    role: read.role.to_owned(),
                    path: read.path.clone(),
                    exact: read.exact,
                    meaning,
                }
            })
            .collect();
        Self {
            records,
            exact_only,
        }
    }

    /// How `current` stands to the recorded records.
    pub(super) fn compare(&self, current: &[Read]) -> Comparison {
        if self.records.len() != current.len() {
            return Comparison::Different;
        }
        let mut changed = Vec::new();
        for (index, (entry, read)) in self.records.iter().zip(current).enumerate() {
            if entry.module != read.module || entry.role != read.role || entry.path != read.path {
                return Comparison::Different;
            }
            if entry.exact != read.exact {
                changed.push(index);
            }
        }
        if changed.is_empty() {
            Comparison::Same
        } else if self.exact_only {
            Comparison::Different
        } else {
            Comparison::Changed(changed)
        }
    }

    /// Whether each `changed` record has the text without `doc` strings that
    /// the recorded record had, by the digest the `cache` holds for its bytes.
    pub(super) fn means_the_same(
        &self,
        changed: &[usize],
        selected: &[SourceInput<'_>],
        cache: &BuildCache,
    ) -> bool {
        changed.iter().all(|&index| {
            let recorded = self.records.get(index).and_then(|entry| entry.meaning);
            let current = selected
                .get(index)
                .and_then(|input| recorded_meaning(cache, input.bytes()));
            recorded.is_some() && recorded == current
        })
    }

    fn encode(&self) -> Vec<u8> {
        let mut fields = Fields::default();
        let flag: &[u8] = if self.exact_only {
            b"exact-only"
        } else {
            b"meaning"
        };
        fields
            .push(TABLE_VERSION)
            .push(flag)
            .push(self.records.len().to_string().as_bytes());
        for entry in &self.records {
            fields
                .push(entry.module.as_bytes())
                .push(entry.role.as_bytes())
                .push(entry.path.as_bytes())
                .push(&entry.exact)
                .push(entry.meaning.as_ref().map_or(&[][..], |digest| &digest[..]));
        }
        fields.into_bytes()
    }

    fn decode(bytes: &[u8]) -> Option<Self> {
        let mut fields = Fields::parse(bytes)?.into_iter();
        if fields.next()? != TABLE_VERSION {
            return None;
        }
        let exact_only = match fields.next()? {
            b"exact-only" => true,
            b"meaning" => false,
            _ => return None,
        };
        let count: usize = std::str::from_utf8(fields.next()?).ok()?.parse().ok()?;
        let text = |field: &[u8]| std::str::from_utf8(field).ok().map(str::to_owned);
        let mut records = Vec::new();
        for _ in 0..count {
            let module = text(fields.next()?)?;
            let role = text(fields.next()?)?;
            let path = text(fields.next()?)?;
            let exact = <[u8; 32]>::try_from(fields.next()?).ok()?;
            let meaning = match fields.next()? {
                [] => None,
                digest => Some(<[u8; 32]>::try_from(digest).ok()?),
            };
            records.push(Entry {
                module,
                role,
                path,
                exact,
                meaning,
            });
        }
        fields.next().is_none().then_some(Self {
            records,
            exact_only,
        })
    }
}

/// An emitted module's record: the table of the records it was built from,
/// then the module.
pub(super) struct Recorded {
    table: RecordTable,
    payload: Vec<u8>,
    module_at: usize,
}

impl Recorded {
    /// The bytes of a payload that come before the module: the table's length
    /// and the table.
    fn head(table: &RecordTable) -> Vec<u8> {
        let table = table.encode();
        let mut head = Vec::with_capacity(8 + table.len());
        head.extend_from_slice(&(table.len() as u64).to_le_bytes());
        head.extend_from_slice(&table);
        head
    }

    /// Publishes `module`, the module's encoding, in `slot` of the cache as
    /// built from the records of `table`. The module is written from where it
    /// lies, since it is the largest part of the record.
    ///
    /// # Errors
    /// Returns the I/O error that prevented the publication.
    pub(super) fn store(
        cache: &BuildCache,
        slot: &[u8],
        material: &[u8],
        table: &RecordTable,
        module: &[u8],
    ) -> std::io::Result<()> {
        cache.store_slot_parts(
            super::ENTRY_MODULES,
            slot,
            material,
            &[&Self::head(table), module],
        )
    }

    /// The payload that records `module` as built from the records of `table`.
    #[cfg(test)]
    pub(super) fn encode(table: &RecordTable, module: &[u8]) -> Vec<u8> {
        let mut payload = Self::head(table);
        payload.extend_from_slice(module);
        payload
    }

    /// The record a cache payload holds, when it is one.
    pub(super) fn decode(payload: Vec<u8>) -> Option<Self> {
        let length = u64::from_le_bytes(payload.get(..8)?.try_into().ok()?);
        let module_at = 8_usize.checked_add(usize::try_from(length).ok()?)?;
        let table = RecordTable::decode(payload.get(8..module_at)?)?;
        Some(Self {
            table,
            payload,
            module_at,
        })
    }

    pub(super) const fn table(&self) -> &RecordTable {
        &self.table
    }

    /// The module's encoding.
    pub(super) fn module_bytes(&self) -> &[u8] {
        self.payload.get(self.module_at..).unwrap_or_default()
    }

    /// The recorded module bound to the sources of this invocation, when
    /// every source it quotes is among them.
    pub(super) fn module(
        &self,
        selected: &[SourceInput<'_>],
        modules: &[ModuleRecord],
    ) -> Option<crate::backend::emitter::LlvmModule> {
        let mut module = crate::backend::emitter::LlvmModule::decode(self.module_bytes())?;
        module.rebind_sources(selected, Some(modules))?;
        Some(module)
    }
}

/// The key material of the record of one record's text without `doc` strings.
fn meaning_material(bytes: &[u8]) -> Vec<u8> {
    let mut material = b"record-meaning 1\n".to_vec();
    material.extend_from_slice(&content_digest(bytes));
    material
}

/// The digest of a record's text without `doc` strings that the `cache` holds
/// for the record's bytes.
pub(super) fn recorded_meaning(cache: &BuildCache, bytes: &[u8]) -> Option<[u8; 32]> {
    <[u8; 32]>::try_from(
        cache
            .load(RECORD_MEANINGS, &meaning_material(bytes))?
            .as_slice(),
    )
    .ok()
}

/// Keeps in the `cache` the digest of each record of `target` without its
/// `doc` strings, from the derivation `unit` admitted for the module's check.
/// A failed publication costs only a later build's reuse.
pub(super) fn remember_meanings(cache: &BuildCache, target: ModuleId, unit: &CanonicalSyntaxUnit) {
    let Ok(view) = SyntaxView::new(unit) else {
        return;
    };
    let Ok(docs) = view.documentation_extents() else {
        return;
    };
    for (source, file) in unit.classified_bundle().source_bundle().iter() {
        if file.prelude().is_some() || file.module() != target {
            continue;
        }
        let mut ranges = docs
            .iter()
            .filter(|doc| doc.source() == source)
            .filter_map(|doc| {
                Some((
                    usize::try_from(doc.start().value()).ok()?,
                    usize::try_from(doc.end().value()).ok()?,
                ))
            })
            .collect::<Vec<_>>();
        ranges.sort_unstable();
        let digest = reads::meaning_digest(file.bytes(), &ranges);
        let material = meaning_material(file.bytes());
        if cache.load(RECORD_MEANINGS, &material).as_deref() != Some(&digest[..]) {
            let _ = cache.store(RECORD_MEANINGS, &material, &digest);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        Comparison, Entry, RECORD_MEANINGS, Read, RecordTable, Recorded, meaning_material,
        recorded_meaning,
    };
    use crate::SourceInput;
    use crate::driver::BuildCache;

    fn digest(seed: u8) -> [u8; 32] {
        [seed; 32]
    }

    fn entry(path: &str, exact: u8, meaning: Option<u8>) -> Entry {
        Entry {
            module: "pkg".to_owned(),
            role: "implementation".to_owned(),
            path: path.to_owned(),
            exact: digest(exact),
            meaning: meaning.map(digest),
        }
    }

    fn read(path: &str, exact: u8) -> Read {
        Read {
            module: "pkg".to_owned(),
            role: "implementation",
            path: path.to_owned(),
            exact: digest(exact),
        }
    }

    fn table(exact_only: bool) -> RecordTable {
        RecordTable {
            records: vec![
                entry("a.wf", 1, Some(11)),
                entry("b.wf", 2, None),
                entry("c.wf", 3, Some(13)),
            ],
            exact_only,
        }
    }

    fn cache(name: &str) -> (std::path::PathBuf, BuildCache) {
        let path = std::env::temp_dir().join(format!(
            "whitefoot-entry-records-{}-{name}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&path);
        let cache = BuildCache::open(&path, [7; 32]).expect("the cache opens");
        (path, cache)
    }

    /// A table is read back as it was written, and a payload that is cut,
    /// from another version or not a record is none.
    #[test]
    fn a_record_is_read_back_whole_or_not_at_all() {
        for exact_only in [false, true] {
            let table = table(exact_only);
            assert_eq!(RecordTable::decode(&table.encode()), Some(table.clone()));
            let payload = Recorded::encode(&table, b"module bytes");
            let recorded = Recorded::decode(payload.clone()).expect("the record decodes");
            assert_eq!(recorded.table(), &table);
            assert_eq!(recorded.module_bytes(), b"module bytes");
            for length in 0..payload.len() - b"module bytes".len() {
                assert!(
                    Recorded::decode(payload[..length].to_vec()).is_none(),
                    "a payload cut at {length}"
                );
            }
        }
        let mut other_version = table(false).encode();
        other_version[8] ^= 1;
        assert_eq!(RecordTable::decode(&other_version), None);
        assert!(Recorded::decode(b"not a record".to_vec()).is_none());
        assert!(Recorded::decode(Vec::new()).is_none());
    }

    /// Records with their recorded bytes are the same build; an edited one is
    /// to be compared by what it means; another composition, order or place is
    /// different; and a module that stands only for its bytes is the same or
    /// different, never to be compared by meaning.
    #[test]
    fn a_build_is_the_same_changed_or_different() {
        let table = table(false);
        let same = [read("a.wf", 1), read("b.wf", 2), read("c.wf", 3)];
        assert_eq!(table.compare(&same), Comparison::Same);
        let edited = [read("a.wf", 9), read("b.wf", 2), read("c.wf", 8)];
        assert_eq!(table.compare(&edited), Comparison::Changed(vec![0, 2]));
        assert_eq!(
            table.compare(&same[..2]),
            Comparison::Different,
            "a record fewer"
        );
        let mut more = same.to_vec();
        more.push(read("d.wf", 4));
        assert_eq!(table.compare(&more), Comparison::Different, "a record more");
        let reordered = [read("b.wf", 2), read("a.wf", 1), read("c.wf", 3)];
        assert_eq!(table.compare(&reordered), Comparison::Different);
        let mut moved = same.to_vec();
        moved[1].module = "pkg::other".to_owned();
        assert_eq!(
            table.compare(&moved),
            Comparison::Different,
            "another module"
        );
        let mut interface = same.to_vec();
        interface[2].role = "interface";
        assert_eq!(
            table.compare(&interface),
            Comparison::Different,
            "another role"
        );
        let exact_only = super::RecordTable {
            exact_only: true,
            ..table
        };
        assert_eq!(exact_only.compare(&same), Comparison::Same);
        assert_eq!(exact_only.compare(&edited), Comparison::Different);
    }

    /// An edited record stands for the recorded one only when both have a
    /// digest of their text without `doc` strings and the digests are equal.
    #[test]
    fn an_edited_record_must_mean_what_the_recorded_one_meant() {
        let (path, cache) = cache("means");
        let table = table(false);
        let selected = [
            SourceInput::new("a.wf", b"first, reworded"),
            SourceInput::new("b.wf", b"second, edited"),
            SourceInput::new("c.wf", b"third, reworded"),
        ];
        let remember = |bytes: &[u8], meaning: u8| {
            cache
                .store(RECORD_MEANINGS, &meaning_material(bytes), &digest(meaning))
                .expect("the digest is kept");
        };
        assert!(
            !table.means_the_same(&[0], &selected, &cache),
            "no digest is kept for the new bytes"
        );
        remember(b"first, reworded", 11);
        assert!(table.means_the_same(&[0], &selected, &cache));
        remember(b"third, reworded", 14);
        assert!(
            !table.means_the_same(&[0, 2], &selected, &cache),
            "another meaning"
        );
        remember(b"third, reworded", 13);
        assert!(table.means_the_same(&[0, 2], &selected, &cache));
        remember(b"second, edited", 12);
        assert!(
            !table.means_the_same(&[1], &selected, &cache),
            "the recorded record has no digest"
        );
        assert!(table.means_the_same(&[], &selected, &cache));
        let _ = std::fs::remove_dir_all(path);
    }

    /// A table keeps the digest of an unchanged record, takes the cache's for
    /// a new one, and leaves a record neither knows without one.
    #[test]
    fn a_new_table_takes_each_digest_from_the_earlier_table_or_the_cache() {
        let (path, cache) = cache("build");
        let earlier = table(false);
        let selected = [
            SourceInput::new("a.wf", b"first"),
            SourceInput::new("b.wf", b"second, edited"),
            SourceInput::new("d.wf", b"fourth"),
        ];
        cache
            .store(
                RECORD_MEANINGS,
                &meaning_material(b"second, edited"),
                &digest(22),
            )
            .expect("the digest is kept");
        let current = [read("a.wf", 1), read("b.wf", 7), read("d.wf", 4)];
        let built = RecordTable::build(&current, &selected, Some(&earlier), Some(&cache), true);
        assert!(built.exact_only);
        let meanings = built
            .records
            .iter()
            .map(|entry| entry.meaning)
            .collect::<Vec<_>>();
        assert_eq!(
            meanings,
            vec![Some(digest(11)), Some(digest(22)), None],
            "kept, taken from the cache, unknown"
        );
        let untouched = RecordTable::build(&current, &selected, None, None, false);
        assert!(
            untouched
                .records
                .iter()
                .all(|entry| entry.meaning.is_none())
        );
        assert_eq!(recorded_meaning(&cache, b"fourth"), None);
        let _ = std::fs::remove_dir_all(path);
    }
}
