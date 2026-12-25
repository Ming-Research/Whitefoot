//! [MOD-8] the bytes of a proof receipt. Every node a receipt names is an
//! item's stable spelling and a path below it, so a receipt recorded by one
//! check is rebound to another check's dense node identities; each receipt
//! writes each item spelling it names once, in a table its paths index.

use std::collections::{BTreeMap, BTreeSet};

use crate::semantic::entailment::ProvedAffineIndexMap;
use crate::semantic::entailment::affine::{AffineForm, AffineTermId};
use crate::semantic::entailment::operation_facts::Interval;
use crate::semantic::model::{BindingId, CheckedLoopId};

/// What one verified analysis concluded that anything after it reads.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(in crate::semantic::check) struct ProofReceipt {
    /// The body's disposition at entry [ENT-5]: an uninhabited body
    /// publishes nothing and lowers to an unreachable terminator.
    pub(in crate::semantic::check) uninhabited: bool,
    /// [RANGE-2, ENT-3.S7] the operand intervals of each operation site.
    pub(in crate::semantic::check) operation_intervals:
        BTreeMap<ReceiptNodePath, Option<Vec<Interval>>>,
    /// [PAR-1, PAR-2] what the permission judgment reads of the analysis.
    pub(in crate::semantic::check) evidence: ReceiptEvidence,
}

/// A node as a receipt names it: its item's stable spelling and its path
/// below that item.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(in crate::semantic::check) struct ReceiptNodePath {
    pub(in crate::semantic::check) item: String,
    pub(in crate::semantic::check) components: Vec<u32>,
}

/// The permission evidence of an analysis [PAR-1, PAR-2], each node named by
/// its item-relative path.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(in crate::semantic::check) struct ReceiptEvidence {
    pub(in crate::semantic::check) bounds:
        BTreeMap<ReceiptNodePath, Vec<Vec<ProvedAffineIndexMap>>>,
    pub(in crate::semantic::check) range_formations:
        BTreeMap<ReceiptNodePath, Vec<Vec<ReceiptPartition>>>,
    pub(in crate::semantic::check) separations: Vec<bool>,
    /// [PAR-1] each statement's latest earlier statement its proofs rest on.
    pub(in crate::semantic::check) members: BTreeMap<ReceiptNodePath, ReceiptReliance>,
    /// [PAR-1] each planned separation's, in plan order.
    pub(in crate::semantic::check) separation_reliance: Vec<Option<ReceiptReliance>>,
    /// [PAR-1] each planned separation's in the blocks around its pair's, in
    /// plan order.
    pub(in crate::semantic::check) separation_enclosing: Vec<Vec<ReceiptReliance>>,
    /// [PAR-2] each counted loop's body obligation that rests on another
    /// iteration.
    pub(in crate::semantic::check) iterations: BTreeMap<ReceiptNodePath, ReceiptIteration>,
    /// [PAR-2] each planned separation's, by the loop whose iterations it
    /// rests on, in plan order.
    pub(in crate::semantic::check) separation_iterations:
        Vec<BTreeMap<ReceiptNodePath, ReceiptIteration>>,
}

/// What one proof rests on in an earlier statement [PAR-1].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::semantic::check) struct ReceiptReliance {
    pub(in crate::semantic::check) statement: ReceiptNodePath,
    pub(in crate::semantic::check) obligation: ReceiptNodePath,
    pub(in crate::semantic::check) fact: Option<ReceiptNodePath>,
}

/// What one body obligation rests on in another iteration [PAR-2].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::semantic::check) struct ReceiptIteration {
    pub(in crate::semantic::check) obligation: ReceiptNodePath,
    pub(in crate::semantic::check) fact: Option<ReceiptNodePath>,
}

impl ReceiptReliance {
    fn paths(&self) -> impl Iterator<Item = &ReceiptNodePath> {
        [&self.statement, &self.obligation]
            .into_iter()
            .chain(self.fact.as_ref())
    }
}

/// One proved range partition [PAR-2]. Its affine terms are the analysis's
/// own, which permission only compares with each other.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::semantic::check) struct ReceiptPartition {
    pub(in crate::semantic::check) loop_id: CheckedLoopId,
    pub(in crate::semantic::check) range: ReceiptCapture,
    pub(in crate::semantic::check) stride: AffineForm,
    pub(in crate::semantic::check) base: AffineForm,
}

/// A capture identity [REF-1], its source occurrences named as nodes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::semantic::check) enum ReceiptCapture {
    Source(ReceiptNodePath),
    ContractRead {
        call: ReceiptNodePath,
        position: u32,
    },
    LoopHeader {
        loop_id: CheckedLoopId,
        holder: BindingId,
        /// The function's own number for the position, as a binding's is.
        position: u32,
        endpoint: u32,
    },
    ValueDetermined,
    SpellingDetermined,
    Unknown,
    PageExtent(ReceiptNodePath),
}

impl ReceiptCapture {
    fn path(&self) -> Option<&ReceiptNodePath> {
        match self {
            Self::Source(path) | Self::PageExtent(path) | Self::ContractRead { call: path, .. } => {
                Some(path)
            }
            Self::LoopHeader { .. }
            | Self::ValueDetermined
            | Self::SpellingDetermined
            | Self::Unknown => None,
        }
    }
}

impl ProofReceipt {
    pub(in crate::semantic::check) const HEADER: &'static [u8] = b"proof-receipt 7\n";

    /// Every node path the receipt names.
    fn paths(&self) -> impl Iterator<Item = &ReceiptNodePath> {
        let ReceiptEvidence {
            bounds,
            range_formations,
            separations: _,
            members,
            separation_reliance,
            separation_enclosing,
            iterations,
            separation_iterations,
        } = &self.evidence;
        self.operation_intervals
            .keys()
            .chain(bounds.keys())
            .chain(range_formations.keys())
            .chain(
                range_formations
                    .values()
                    .flatten()
                    .flatten()
                    .filter_map(|partition| partition.range.path()),
            )
            .chain(members.keys())
            .chain(members.values().flat_map(ReceiptReliance::paths))
            .chain(
                separation_reliance
                    .iter()
                    .flatten()
                    .flat_map(ReceiptReliance::paths),
            )
            .chain(
                separation_enclosing
                    .iter()
                    .flatten()
                    .flat_map(ReceiptReliance::paths),
            )
            .chain(
                std::iter::once(iterations)
                    .chain(separation_iterations)
                    .flatten()
                    .flat_map(|(path, iteration)| {
                        [path, &iteration.obligation]
                            .into_iter()
                            .chain(iteration.fact.as_ref())
                    }),
            )
    }

    pub(in crate::semantic::check) fn encode(&self) -> Option<Vec<u8>> {
        let Self {
            uninhabited,
            operation_intervals,
            evidence:
                ReceiptEvidence {
                    bounds,
                    range_formations,
                    separations,
                    members,
                    separation_reliance,
                    separation_enclosing,
                    iterations,
                    separation_iterations,
                },
        } = self;
        let spellings = self
            .paths()
            .map(|path| path.item.as_str())
            .collect::<BTreeSet<_>>();
        let mut output = ReceiptWriter {
            bytes: Self::HEADER.to_vec(),
            items: BTreeMap::new(),
        };
        output.bytes.push(u8::from(*uninhabited));
        output.count(spellings.len())?;
        for (index, spelling) in spellings.into_iter().enumerate() {
            output.count(spelling.len())?;
            output.bytes.extend_from_slice(spelling.as_bytes());
            output
                .items
                .insert(spelling.to_owned(), u32::try_from(index).ok()?);
        }
        output.count(operation_intervals.len())?;
        for (path, intervals) in operation_intervals {
            output.path(path)?;
            match intervals {
                None => output.bytes.push(0),
                Some(intervals) => {
                    output.bytes.push(1);
                    output.count(intervals.len())?;
                    for interval in intervals {
                        output.i128(interval.low);
                        output.i128(interval.high);
                    }
                }
            }
        }
        output.count(bounds.len())?;
        for (path, outcomes) in bounds {
            output.path(path)?;
            output.count(outcomes.len())?;
            for maps in outcomes {
                output.count(maps.len())?;
                for ProvedAffineIndexMap {
                    loop_id,
                    coefficient,
                    constant,
                } in maps
                {
                    output.u32(loop_id.0);
                    output.i128(*coefficient);
                    output.i128(*constant);
                }
            }
        }
        output.count(range_formations.len())?;
        for (path, outcomes) in range_formations {
            output.path(path)?;
            output.count(outcomes.len())?;
            for partitions in outcomes {
                output.count(partitions.len())?;
                for ReceiptPartition {
                    loop_id,
                    range,
                    stride,
                    base,
                } in partitions
                {
                    output.u32(loop_id.0);
                    output.capture(range)?;
                    output.form(stride)?;
                    output.form(base)?;
                }
            }
        }
        output.count(separations.len())?;
        output
            .bytes
            .extend(separations.iter().map(|proved| u8::from(*proved)));
        output.count(members.len())?;
        for (path, reliance) in members {
            output.path(path)?;
            output.reliance(reliance)?;
        }
        output.count(separation_reliance.len())?;
        for reliance in separation_reliance {
            match reliance {
                None => output.bytes.push(0),
                Some(reliance) => {
                    output.bytes.push(1);
                    output.reliance(reliance)?;
                }
            }
        }
        output.count(separation_enclosing.len())?;
        for around in separation_enclosing {
            output.count(around.len())?;
            for reliance in around {
                output.reliance(reliance)?;
            }
        }
        output.iterations(iterations)?;
        output.count(separation_iterations.len())?;
        for iterations in separation_iterations {
            output.iterations(iterations)?;
        }
        Some(output.bytes)
    }

    pub(in crate::semantic::check) fn decode(bytes: &[u8]) -> Option<Self> {
        let mut input = ReceiptReader {
            bytes: bytes.strip_prefix(Self::HEADER)?,
            items: Vec::new(),
        };
        let uninhabited = input.flag()?;
        for _ in 0..input.u32()? {
            let length = usize::try_from(input.u32()?).ok()?;
            let spelling = std::str::from_utf8(input.take(length)?).ok()?.to_owned();
            input.items.push(spelling);
        }
        let mut operation_intervals = BTreeMap::new();
        for _ in 0..input.u32()? {
            let path = input.path()?;
            let intervals = if input.flag()? {
                let mut intervals = Vec::new();
                for _ in 0..input.u32()? {
                    let low = input.i128()?;
                    let high = input.i128()?;
                    if low > high {
                        return None;
                    }
                    intervals.push(Interval::new(low, high));
                }
                Some(intervals)
            } else {
                None
            };
            if operation_intervals.insert(path, intervals).is_some() {
                return None;
            }
        }
        let mut bounds = BTreeMap::new();
        for _ in 0..input.u32()? {
            let path = input.path()?;
            let mut outcomes = Vec::new();
            for _ in 0..input.u32()? {
                let mut maps = Vec::new();
                for _ in 0..input.u32()? {
                    maps.push(ProvedAffineIndexMap {
                        loop_id: CheckedLoopId(input.u32()?),
                        coefficient: input.i128()?,
                        constant: input.i128()?,
                    });
                }
                outcomes.push(maps);
            }
            if bounds.insert(path, outcomes).is_some() {
                return None;
            }
        }
        let mut range_formations = BTreeMap::new();
        for _ in 0..input.u32()? {
            let path = input.path()?;
            let mut outcomes = Vec::new();
            for _ in 0..input.u32()? {
                let mut partitions = Vec::new();
                for _ in 0..input.u32()? {
                    partitions.push(ReceiptPartition {
                        loop_id: CheckedLoopId(input.u32()?),
                        range: input.capture()?,
                        stride: input.form()?,
                        base: input.form()?,
                    });
                }
                outcomes.push(partitions);
            }
            if range_formations.insert(path, outcomes).is_some() {
                return None;
            }
        }
        let mut separations = Vec::new();
        for _ in 0..input.u32()? {
            separations.push(input.flag()?);
        }
        let mut members = BTreeMap::new();
        for _ in 0..input.u32()? {
            let path = input.path()?;
            if members.insert(path, input.reliance()?).is_some() {
                return None;
            }
        }
        let mut separation_reliance = Vec::new();
        for _ in 0..input.u32()? {
            separation_reliance.push(if input.flag()? {
                Some(input.reliance()?)
            } else {
                None
            });
        }
        let mut separation_enclosing = Vec::new();
        for _ in 0..input.u32()? {
            let mut around = Vec::new();
            for _ in 0..input.u32()? {
                around.push(input.reliance()?);
            }
            separation_enclosing.push(around);
        }
        let iterations = input.iterations()?;
        let mut separation_iterations = Vec::new();
        for _ in 0..input.u32()? {
            separation_iterations.push(input.iterations()?);
        }
        if !input.bytes.is_empty() {
            return None;
        }
        Some(Self {
            uninhabited,
            operation_intervals,
            evidence: ReceiptEvidence {
                bounds,
                range_formations,
                separations,
                members,
                separation_reliance,
                separation_enclosing,
                iterations,
                separation_iterations,
            },
        })
    }
}

struct ReceiptWriter {
    bytes: Vec<u8>,
    /// Each item spelling's index in the receipt's table.
    items: BTreeMap<String, u32>,
}

impl ReceiptWriter {
    fn u32(&mut self, value: u32) {
        self.bytes.extend_from_slice(&value.to_le_bytes());
    }

    fn count(&mut self, count: usize) -> Option<()> {
        self.u32(u32::try_from(count).ok()?);
        Some(())
    }

    fn i128(&mut self, value: i128) {
        self.bytes.extend_from_slice(&value.to_le_bytes());
    }

    fn path(&mut self, path: &ReceiptNodePath) -> Option<()> {
        let item = *self.items.get(&path.item)?;
        self.u32(item);
        self.count(path.components.len())?;
        for component in &path.components {
            self.u32(*component);
        }
        Some(())
    }

    fn optional_path(&mut self, path: Option<&ReceiptNodePath>) -> Option<()> {
        match path {
            None => self.bytes.push(0),
            Some(path) => {
                self.bytes.push(1);
                self.path(path)?;
            }
        }
        Some(())
    }

    fn reliance(&mut self, reliance: &ReceiptReliance) -> Option<()> {
        self.path(&reliance.statement)?;
        self.path(&reliance.obligation)?;
        self.optional_path(reliance.fact.as_ref())
    }

    fn iterations(
        &mut self,
        iterations: &BTreeMap<ReceiptNodePath, ReceiptIteration>,
    ) -> Option<()> {
        self.count(iterations.len())?;
        for (path, ReceiptIteration { obligation, fact }) in iterations {
            self.path(path)?;
            self.path(obligation)?;
            self.optional_path(fact.as_ref())?;
        }
        Some(())
    }

    fn capture(&mut self, capture: &ReceiptCapture) -> Option<()> {
        match capture {
            ReceiptCapture::Source(path) => {
                self.bytes.push(0);
                self.path(path)?;
            }
            ReceiptCapture::ContractRead { call, position } => {
                self.bytes.push(1);
                self.path(call)?;
                self.u32(*position);
            }
            ReceiptCapture::LoopHeader {
                loop_id,
                holder,
                position,
                endpoint,
            } => {
                self.bytes.push(2);
                self.u32(loop_id.0);
                self.u32(holder.0);
                self.u32(*position);
                self.u32(*endpoint);
            }
            ReceiptCapture::ValueDetermined => self.bytes.push(3),
            ReceiptCapture::SpellingDetermined => self.bytes.push(4),
            ReceiptCapture::Unknown => self.bytes.push(5),
            ReceiptCapture::PageExtent(path) => {
                self.bytes.push(6);
                self.path(path)?;
            }
        }
        Some(())
    }

    fn form(&mut self, form: &AffineForm) -> Option<()> {
        self.count(form.terms().len())?;
        for coefficient in form.terms() {
            self.u32(coefficient.term().index());
            self.i128(coefficient.coefficient());
        }
        self.i128(form.constant_value());
        Some(())
    }
}

struct ReceiptReader<'a> {
    bytes: &'a [u8],
    /// The receipt's table of item spellings.
    items: Vec<String>,
}

impl<'a> ReceiptReader<'a> {
    fn take(&mut self, count: usize) -> Option<&'a [u8]> {
        let bytes = self.bytes.get(..count)?;
        self.bytes = self.bytes.get(count..)?;
        Some(bytes)
    }

    fn u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.take(4)?.try_into().ok()?))
    }

    fn i128(&mut self) -> Option<i128> {
        Some(i128::from_le_bytes(self.take(16)?.try_into().ok()?))
    }

    fn flag(&mut self) -> Option<bool> {
        match self.take(1)?[0] {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
    }

    fn path(&mut self) -> Option<ReceiptNodePath> {
        let index = usize::try_from(self.u32()?).ok()?;
        let item = self.items.get(index)?.clone();
        let mut components = Vec::new();
        for _ in 0..self.u32()? {
            components.push(self.u32()?);
        }
        Some(ReceiptNodePath { item, components })
    }

    fn optional_path(&mut self) -> Option<Option<ReceiptNodePath>> {
        Some(if self.flag()? {
            Some(self.path()?)
        } else {
            None
        })
    }

    fn reliance(&mut self) -> Option<ReceiptReliance> {
        Some(ReceiptReliance {
            statement: self.path()?,
            obligation: self.path()?,
            fact: self.optional_path()?,
        })
    }

    fn iterations(&mut self) -> Option<BTreeMap<ReceiptNodePath, ReceiptIteration>> {
        let mut iterations = BTreeMap::new();
        for _ in 0..self.u32()? {
            let path = self.path()?;
            let iteration = ReceiptIteration {
                obligation: self.path()?,
                fact: self.optional_path()?,
            };
            if iterations.insert(path, iteration).is_some() {
                return None;
            }
        }
        Some(iterations)
    }

    fn capture(&mut self) -> Option<ReceiptCapture> {
        Some(match self.take(1)?[0] {
            0 => ReceiptCapture::Source(self.path()?),
            1 => ReceiptCapture::ContractRead {
                call: self.path()?,
                position: self.u32()?,
            },
            2 => ReceiptCapture::LoopHeader {
                loop_id: CheckedLoopId(self.u32()?),
                holder: BindingId(self.u32()?),
                position: self.u32()?,
                endpoint: self.u32()?,
            },
            3 => ReceiptCapture::ValueDetermined,
            4 => ReceiptCapture::SpellingDetermined,
            5 => ReceiptCapture::Unknown,
            6 => ReceiptCapture::PageExtent(self.path()?),
            _ => return None,
        })
    }

    fn form(&mut self) -> Option<AffineForm> {
        let mut terms = Vec::new();
        for _ in 0..self.u32()? {
            terms.push((AffineTermId::from_index(self.u32()?), self.i128()?));
        }
        AffineForm::from_parts(terms, self.i128()?)
    }
}

#[cfg(test)]
mod tests {
    use super::{
        ProofReceipt, ReceiptCapture, ReceiptEvidence, ReceiptIteration, ReceiptNodePath,
        ReceiptPartition, ReceiptReliance,
    };
    use crate::semantic::entailment::ProvedAffineIndexMap;
    use crate::semantic::entailment::affine::{AffineForm, AffineTermId};
    use crate::semantic::entailment::operation_facts::Interval;
    use crate::semantic::model::{BindingId, CheckedLoopId};
    use std::collections::BTreeMap;

    fn path(item: &str, components: &[u32]) -> ReceiptNodePath {
        ReceiptNodePath {
            item: item.to_owned(),
            components: components.to_vec(),
        }
    }

    /// A receipt holding one of each part, every capture form included.
    fn receipt() -> ProofReceipt {
        let stride = AffineForm::from_parts(
            vec![
                (AffineTermId::from_index(2), 3),
                (AffineTermId::from_index(5), -1),
            ],
            0,
        )
        .expect("a canonical form");
        let partition = |range| ReceiptPartition {
            loop_id: CheckedLoopId(1),
            range,
            stride: stride.clone(),
            base: AffineForm::constant(4),
        };
        ProofReceipt {
            uninhabited: false,
            operation_intervals: BTreeMap::from([
                (
                    path("operation item", &[2, 3]),
                    Some(vec![
                        Interval::new(i128::MIN, i128::MAX),
                        Interval::value(7),
                    ]),
                ),
                (path("contradictory item", &[4]), None),
            ]),
            evidence: ReceiptEvidence {
                bounds: BTreeMap::from([(
                    path("operation item", &[5]),
                    vec![
                        vec![ProvedAffineIndexMap {
                            loop_id: CheckedLoopId(1),
                            coefficient: 2,
                            constant: -1,
                        }],
                        Vec::new(),
                    ],
                )]),
                range_formations: BTreeMap::from([(
                    path("partition item", &[1]),
                    vec![vec![
                        partition(ReceiptCapture::Source(path("capture item", &[9]))),
                        partition(ReceiptCapture::ContractRead {
                            call: path("operation item", &[6]),
                            position: 1,
                        }),
                        partition(ReceiptCapture::LoopHeader {
                            loop_id: CheckedLoopId(1),
                            holder: BindingId(4),
                            position: 2,
                            endpoint: 1,
                        }),
                        partition(ReceiptCapture::ValueDetermined),
                        partition(ReceiptCapture::SpellingDetermined),
                        partition(ReceiptCapture::Unknown),
                        partition(ReceiptCapture::PageExtent(path("capture item", &[9, 1]))),
                    ]],
                )]),
                separations: vec![true, false],
                members: BTreeMap::from([(
                    path("operation item", &[7]),
                    ReceiptReliance {
                        statement: path("operation item", &[6]),
                        obligation: path("operation item", &[7, 2]),
                        fact: Some(path("operation item", &[6, 1])),
                    },
                )]),
                separation_reliance: vec![
                    None,
                    Some(ReceiptReliance {
                        statement: path("operation item", &[5]),
                        obligation: path("partition item", &[2]),
                        fact: None,
                    }),
                ],
                separation_enclosing: vec![
                    vec![ReceiptReliance {
                        statement: path("operation item", &[1]),
                        obligation: path("partition item", &[2]),
                        fact: Some(path("operation item", &[1, 3])),
                    }],
                    Vec::new(),
                ],
                iterations: BTreeMap::from([(
                    path("loop item", &[3]),
                    ReceiptIteration {
                        obligation: path("loop item", &[3, 4]),
                        fact: Some(path("loop item", &[3, 1])),
                    },
                )]),
                separation_iterations: vec![
                    BTreeMap::from([(
                        path("loop item", &[3]),
                        ReceiptIteration {
                            obligation: path("operation item", &[3, 5]),
                            fact: None,
                        },
                    )]),
                    BTreeMap::new(),
                ],
            },
        }
    }

    /// [MOD-8, RANGE-2, PAR-1, PAR-2] reuse retains exact intervals,
    /// contradictory points and the permission evidence, writes each item
    /// spelling once, and an old or incomplete receipt never supplies
    /// missing facts.
    #[test]
    fn a_receipt_round_trips_and_requires_its_complete_bytes() {
        let receipt = receipt();
        let bytes = receipt.encode().expect("the receipt fits its encoding");
        assert_eq!(ProofReceipt::decode(&bytes), Some(receipt));
        for spelling in ["operation item", "partition item", "capture item"] {
            assert_eq!(
                bytes
                    .windows(spelling.len())
                    .filter(|window| *window == spelling.as_bytes())
                    .count(),
                1,
                "{spelling} is written once"
            );
        }
        assert!(ProofReceipt::decode(b"proof-receipt 6\n\0\0\0\0\0").is_none());
        for end in 0..bytes.len() {
            assert!(ProofReceipt::decode(&bytes[..end]).is_none());
        }
        let mut invalid = bytes.clone();
        invalid[ProofReceipt::HEADER.len()] = 2;
        assert!(ProofReceipt::decode(&invalid).is_none());
        let mut invalid = bytes.clone();
        invalid.extend_from_slice(b"extra");
        assert!(ProofReceipt::decode(&invalid).is_none());
        // The first interval of `Interval::value(7)` written as [8, 7].
        let seven = [7_i128.to_le_bytes(), 7_i128.to_le_bytes()].concat();
        let at = bytes
            .windows(seven.len())
            .position(|window| window == seven)
            .expect("the point interval is written");
        let mut invalid = bytes.clone();
        invalid[at..at + 16].copy_from_slice(&8_i128.to_le_bytes());
        assert!(ProofReceipt::decode(&invalid).is_none());
    }

    /// A path whose item index is outside the receipt's table names no item.
    #[test]
    fn a_path_outside_the_item_table_is_refused() {
        let receipt = ProofReceipt {
            operation_intervals: BTreeMap::from([(path("only item", &[1]), None)]),
            ..ProofReceipt::default()
        };
        let bytes = receipt.encode().expect("the receipt fits its encoding");
        assert!(ProofReceipt::decode(&bytes).is_some());
        // Header, the disposition, the table (count, length, spelling), the
        // interval count; then the path's item index.
        let index = ProofReceipt::HEADER.len() + 1 + 4 + 4 + "only item".len() + 4;
        assert_eq!(bytes[index..index + 4], 0_u32.to_le_bytes());
        let mut invalid = bytes;
        invalid[index..index + 4].copy_from_slice(&1_u32.to_le_bytes());
        assert!(ProofReceipt::decode(&invalid).is_none());
    }

    /// An affine form that is not canonical, with a zero coefficient or terms
    /// out of order, is refused rather than compared as another form.
    #[test]
    fn a_noncanonical_affine_form_is_refused() {
        let term = AffineTermId::from_index;
        assert!(AffineForm::from_parts(vec![(term(1), 0)], 0).is_none());
        assert!(AffineForm::from_parts(vec![(term(2), 1), (term(1), 1)], 0).is_none());
        assert!(AffineForm::from_parts(vec![(term(1), 1), (term(1), 2)], 0).is_none());
        assert_eq!(
            AffineForm::from_parts(vec![(term(1), 1)], 0),
            Some(AffineForm::term(term(1)))
        );
    }
}
