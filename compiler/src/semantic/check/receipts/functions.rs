//! [MOD-8] what the judgment keeps of a function for a later check:
//! that it was accepted and whether its entry is reachable, how its body
//! accumulates the referent of a parameter [PAR-4], and what of it may
//! overlap [PAR-1, PAR-2].
//!
//! A function is judged from its own checked body and obligations, its part
//! of the contract table, the callee rows and contracts of the functions it
//! names and the types and constants it names, and from no other function's
//! body. The key of its proof is the text of exactly that, closed under
//! naming and spelled as every receipt's key is. How its body accumulates a
//! parameter's referent depends on the same inputs, and on such answers about
//! the functions it calls. Its permissions depend on those inputs and answers,
//! and on what each named function's boundary reaches and each named type
//! holds. An answer about another body is in no key: a record lists each it
//! was formed from, and stands while each is the present one, so an edit of a
//! callee's body that leaves its answers as they were judges no caller again.
//! Each key has one record, the last one made: two programs that share a
//! function's text and differ in such an answer replace each other's.
//!
//! A check of one module lowers nothing and reads and writes only the proof
//! records.

use sha2::{Digest, Sha256};

use super::permissions::{KeptPermissions, RecordNames, decoded, encoded};
use super::{
    IdKind, ItemSpellings, ProofReceipts, SpellingTable, StableText, analyzed_rendering,
    claims_rendering,
};
use crate::DeclarationId;
use crate::semantic::calls::EntailmentCallee;
use crate::semantic::check::analysis_inputs::Shared;
use crate::semantic::check::{CheckStop, CheckedFunctionInventory, Checker, TypeContext};
use crate::semantic::kernel::permission::Boundary;
use crate::semantic::kernel::permission::accumulate::{AnswerRecords, KeptAnswer, Question};
use crate::semantic::model::{CheckedNominal, CheckedType, FunctionId, NominalId};
use crate::semantic::overlap::storage::CalleeBoundary;

/// What the permissions read of a lowered inventory beside its judgment.
pub(in crate::semantic::check) struct Reach<'r> {
    /// What each function's boundary reaches, by its id.
    pub(in crate::semantic::check) boundaries: Vec<Boundary>,
    /// Whether a value of each nominal type is or holds a handle.
    pub(in crate::semantic::check) handles: Vec<bool>,
    pub(in crate::semantic::check) rows: &'r [CalleeBoundary],
    pub(in crate::semantic::check) executable: &'r [FunctionId],
}

/// The keys of one function with a body; `None` where something it reads has
/// no stable spelling.
#[derive(Default)]
struct FunctionKeys {
    /// The proof's, while no record of it was found.
    proof: Option<Vec<u8>>,
    /// The digest of the proof's key, which the keys of the answers about its
    /// body start from.
    body: Option<[u8; 32]>,
    permission: Option<Vec<u8>>,
}

/// The records of one inventory: their keys, formed before anything of it is
/// judged, and which functions an earlier check settled.
pub(in crate::semantic::check) struct FunctionReceipts<'s> {
    store: &'s dyn ProofReceipts,
    items: ItemSpellings,
    /// By function id; `None` for a function with no body or outside the
    /// program.
    keys: Vec<Option<FunctionKeys>>,
    /// Whether the entry of each function an earlier check accepted is
    /// unreachable, by its id.
    settled: Vec<Option<bool>>,
}

/// The tables the keys of one inventory are formed from.
struct Tables<'k> {
    functions: &'k [CheckedFunctionInventory],
    callees: &'k [EntailmentCallee],
    shared: &'k Shared,
    reach: Option<&'k Reach<'k>>,
    items: &'k ItemSpellings,
}

const PROOF: &[u8] = b"proof 2\n";

fn digest(text: &[u8]) -> [u8; 32] {
    Sha256::digest(text).into()
}

/// The key of a record of `kind` about what `of` is the digest of.
fn record_key(kind: &str, of: &[u8; 32]) -> Vec<u8> {
    let mut key = kind.as_bytes().to_vec();
    key.push(b'\n');
    key.extend_from_slice(of);
    key
}

/// The text of a call's view of `callee`. The writes its body exhibits shape
/// only the words of a rejection's repair [DIAG-1].
fn row_text(callee: &EntailmentCallee) -> String {
    let EntailmentCallee {
        storage_row,
        given_result,
        parameter_declarations,
        parameter_modes,
        parameter_types,
        parameter_writes,
        parameter_reads,
        parameter_exhibited_writes: _,
    } = callee;
    format!(
        "{storage_row:?} {given_result:?}\n{parameter_declarations:?}\n\
         {parameter_modes:?}\n{parameter_types:?}\n{parameter_writes:?}\n{parameter_reads:?}"
    )
}

impl Checker<'_, '_> {
    /// The records of `functions` in `store`, of those `judged` marks.
    /// `reach` is given where the inventory is lowered.
    pub(in crate::semantic::check) fn function_receipts<'s>(
        &self,
        store: &'s dyn ProofReceipts,
        functions: &[CheckedFunctionInventory],
        callees: &[EntailmentCallee],
        (shared, reach): (&Shared, Option<&Reach<'_>>),
        judged: impl Fn(usize) -> bool,
    ) -> Result<FunctionReceipts<'s>, CheckStop> {
        let items = self.types.declarations.receipt_items()?;
        let mut lowered = vec![false; functions.len()];
        for id in reach.into_iter().flat_map(|reach| reach.executable) {
            if let Some(lowered) = lowered.get_mut(id.0 as usize) {
                *lowered = true;
            }
        }
        let tables = Tables {
            functions,
            callees,
            shared,
            reach,
            items: &items,
        };
        let mut keys = Vec::with_capacity(functions.len());
        let mut settled = vec![None; functions.len()];
        for (index, checked) in functions.iter().enumerate() {
            if checked.function.body.is_none() || !judged(index) {
                keys.push(None);
                continue;
            }
            let mut formed = self.function_keys(&tables, index, lowered[index]);
            settled[index] = formed
                .proof
                .as_ref()
                .and_then(|key| store.load(key))
                .and_then(|record| match record.strip_prefix(PROOF)? {
                    [0] => Some(false),
                    [1] => Some(true),
                    _ => None,
                });
            if settled[index].is_some() {
                formed.proof = None;
            } else {
                store.missed(formed.proof.is_some());
            }
            keys.push(Some(formed));
        }
        Ok(FunctionReceipts {
            store,
            items,
            keys,
            settled,
        })
    }

    fn function_keys(&self, tables: &Tables<'_>, index: usize, lowered: bool) -> FunctionKeys {
        let mut text = StableText::default();
        if self.proof_text(tables, index, &mut text).is_none() {
            return FunctionKeys::default();
        }
        let proof = text.text.clone().into_bytes();
        crate::semantic::places::sets::counted::keyed(proof.len());
        let body = digest(&proof);
        let proved = text.named.len();
        let permission = tables
            .reach
            .filter(|_| lowered)
            .and_then(|reach| self.permission_text(tables, reach, index, proved, &mut text))
            .map(|()| record_key("permission 2", &digest(text.text.as_bytes())));
        FunctionKeys {
            proof: Some(proof),
            body: Some(body),
            permission,
        }
    }

    /// Writes what the judgment of `functions[index]` reads.
    fn proof_text(&self, tables: &Tables<'_>, index: usize, text: &mut StableText) -> Option<()> {
        let CheckedFunctionInventory {
            function,
            binding_names,
        } = tables.functions.get(index)?;
        text.label("function");
        let rendering = analyzed_rendering(function);
        #[cfg(test)]
        if function.body.iter().flatten().any(|statement| {
            matches!(
                statement,
                crate::semantic::model::CheckedStatement::Atomic { .. }
            )
        }) {
            crate::semantic::instance_work::add(|c| c.receipt_bytes += rendering.len());
        }
        self.push_goal(tables, &rendering, text)?;
        text.label("bindings");
        self.push_goal(tables, &format!("{binding_names:?}"), text)?;
        text.label("contracts");
        self.push_goal(
            tables,
            &tables.shared.contracts.body_text(function.id),
            text,
        )?;
        text.label("row");
        self.push_goal(tables, &row_text(tables.callees.get(index)?), text)?;
        text.label(&format!(
            "supplied {:?} judged at its template {:?}",
            tables.shared.supplied.get(index)?,
            !tables.shared.judge_conditions.get(index)?
        ));
        let mut expanded = 0;
        while let Some(&(kind, value)) = text.named_since(expanded).first() {
            expanded += 1;
            self.expand_goal(tables, index, (kind, usize::try_from(value).ok()?), text)?;
        }
        Some(())
    }

    /// Continues the text of the proof's key, which names the first `proved`
    /// identities, with what the permissions of `functions[index]` read
    /// besides.
    fn permission_text(
        &self,
        tables: &Tables<'_>,
        reach: &Reach<'_>,
        index: usize,
        proved: usize,
        text: &mut StableText,
    ) -> Option<()> {
        self.push_reach(tables, reach, IdKind::Function, index, text)?;
        let mut read = 0;
        while let Some(&(kind, value)) = text.named_since(read).first() {
            read += 1;
            let position = usize::try_from(value).ok()?;
            if read > proved {
                self.expand_goal(tables, index, (kind, position), text)?;
            }
            if (kind, position) != (IdKind::Function, index) {
                self.push_reach(tables, reach, kind, position, text)?;
            }
        }
        Some(())
    }

    /// Writes what the boundary of the function, or a value of the type, at
    /// `position` reaches; nothing for any other kind.
    fn push_reach(
        &self,
        tables: &Tables<'_>,
        reach: &Reach<'_>,
        kind: IdKind,
        position: usize,
        text: &mut StableText,
    ) -> Option<()> {
        let written = match kind {
            IdKind::Function => format!(
                "{:?}\n{:?}",
                reach.boundaries.get(position)?,
                reach.rows.get(position)?
            ),
            IdKind::Nominal => format!("handle {:?}", reach.handles.get(position)?),
            _ => return Some(()),
        };
        text.label("reaches");
        self.push_goal(tables, &written, text)
    }

    /// Writes what the judgment of `functions[index]` reads of the entity
    /// `named` by its kind and its position in its table.
    fn expand_goal(
        &self,
        tables: &Tables<'_>,
        index: usize,
        (kind, position): (IdKind, usize),
        text: &mut StableText,
    ) -> Option<()> {
        let contracts = &tables.shared.contracts;
        let id = u32::try_from(position).ok()?;
        let written = match kind {
            // Its own contract and row are written above.
            IdKind::Function if position == index => return Some(()),
            IdKind::Function => format!(
                "callee\n{}\n{}\n{}\nsupplied {:?}",
                claims_rendering(&tables.functions.get(position)?.function),
                row_text(tables.callees.get(position)?),
                contracts.declared_text(FunctionId(id)),
                tables.shared.supplied.get(position)?,
            ),
            IdKind::FormalContract => format!(
                "formal\n{}",
                contracts.declared_text(contracts.formal(position)?)
            ),
            IdKind::Nominal => {
                let CheckedNominal {
                    // The spelling of the type names both.
                    id: _,
                    name: _,
                    kind,
                    linear,
                    nocopy,
                    result_list,
                } = self.types.nominals.get(position)?;
                format!(
                    "nominal\n{kind:?}\n{linear:?} {nocopy:?} {result_list:?}\n{}",
                    contracts.invariants_text(NominalId(id))
                )
            }
            IdKind::Declaration => {
                let declaration = DeclarationId::from_index(position)?;
                match self.types.constants.get(&declaration) {
                    Some(constant) => self.types.receipt_constant(constant.0 as usize)?,
                    None => format!(
                        "declaration\n{}",
                        contracts.invariant_names_text(declaration)
                    ),
                }
            }
            _ => match self.types.table_entry(kind, position)? {
                Some(entry) => entry,
                None => return Some(()),
            },
        };
        text.label("expansion");
        self.push_goal(tables, &written, text)
    }

    fn push_goal(&self, tables: &Tables<'_>, rendering: &str, text: &mut StableText) -> Option<()> {
        text.push(
            rendering,
            &mut |kind, value| self.receipt_spelling(kind, value),
            &mut |ordinal| tables.items.key.spelling(ordinal),
        )
    }
}

impl FunctionReceipts<'_> {
    /// Whether the entry of `functions[index]`, which an earlier check
    /// accepted, is unreachable; `None` where none did.
    pub(in crate::semantic::check) fn settled(&self, index: usize) -> Option<bool> {
        self.settled.get(index).copied().flatten()
    }

    /// Records that `functions[index]` was judged here and accepted.
    pub(in crate::semantic::check) fn accepted(&self, index: usize, uninhabited: bool) {
        if let Some(key) = self.keys_of(index).and_then(|keys| keys.proof.as_ref()) {
            let mut record = PROOF.to_vec();
            record.push(u8::from(uninhabited));
            self.store.store(key, &record);
        }
    }

    fn keys_of(&self, index: usize) -> Option<&FunctionKeys> {
        self.keys.get(index)?.as_ref()
    }
}

/// The permission records of one inventory, with the names that rebind them.
pub(in crate::semantic::check) struct PermissionRecords<'r> {
    receipts: &'r FunctionReceipts<'r>,
    names: RecordNames<'r>,
}

impl<'r> PermissionRecords<'r> {
    pub(in crate::semantic::check) fn new(
        receipts: &'r FunctionReceipts<'r>,
        types: &'r TypeContext<'_>,
        functions: &[CheckedFunctionInventory],
    ) -> Self {
        let symbols = functions
            .iter()
            .map(|checked| Some(checked.function.symbol.clone()));
        let nominals = types
            .nominals
            .iter()
            .map(|nominal| types.receipt_type(CheckedType::Nominal(nominal.id)));
        Self {
            receipts,
            names: RecordNames {
                items: &receipts.items,
                functions: SpellingTable::new(symbols.collect()),
                nominals: SpellingTable::new(nominals.collect()),
                elements: &types.elements,
            },
        }
    }

    /// The permissions an earlier check kept of `functions[index]`, with the
    /// answers they stand on.
    pub(in crate::semantic::check) fn permissions(&self, index: usize) -> Option<KeptPermissions> {
        let key = self.receipts.keys_of(index)?.permission.as_ref()?;
        decoded(&self.receipts.store.load(key)?, &self.names)
    }

    /// Records the permissions of `functions[index]`, judged here.
    pub(in crate::semantic::check) fn judged(&self, index: usize, kept: &KeptPermissions) {
        let key = self
            .receipts
            .keys_of(index)
            .and_then(|keys| keys.permission.as_ref());
        self.record(key, || encoded(kept, &self.names));
    }

    /// Records what was worked out here under `key`, where both have a stable
    /// spelling.
    fn record(&self, key: Option<&Vec<u8>>, record: impl FnOnce() -> Option<Vec<u8>>) {
        let store = self.receipts.store;
        store.missed(key.is_some());
        if let Some(key) = key
            && let Some(record) = record()
        {
            store.store(key, &record);
        }
    }

    /// The key of the answer to `question`.
    fn answer_key(&self, (callee, position): Question) -> Option<Vec<u8>> {
        let body = self.receipts.keys_of(callee as usize)?.body.as_ref()?;
        Some(record_key(&format!("accumulation 2\n{position}"), body))
    }
}

impl AnswerRecords for PermissionRecords<'_> {
    fn load(&self, question: Question) -> Option<KeptAnswer> {
        decoded(
            &self.receipts.store.load(&self.answer_key(question)?)?,
            &self.names,
        )
    }

    fn store(&self, question: Question, answer: &KeptAnswer) {
        // A function with no body has the one answer.
        if self.receipts.keys_of(question.0 as usize).is_some() {
            self.record(self.answer_key(question).as_ref(), || {
                encoded(answer, &self.names)
            });
        }
    }
}
