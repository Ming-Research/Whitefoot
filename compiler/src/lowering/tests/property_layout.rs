//! [OP-9] the redesigned specification's Layout ceiling cells [TYPE-12]
//! against lowering's one computation of layout ceilings, the only one the
//! active compiler has: the checker computes none, so the comparison of
//! `driver::tests::property_table` cannot reach this column.
//!
//! Each program below is lowered once, and every type its IR holds, each
//! nominal and each element type, is resolved through the type property
//! table and compared with [`crate::lowering::layout_ceiling`]. The runs and
//! `Entries<V>` are referents with no stored layout; their cells rest on the
//! resolution's own tests against OP-9's text.

use std::collections::BTreeSet;

use super::with_ir;
use crate::semantic::kernel::property::{
    Capacity, Declared, Form, Kind, PreludeStruct, Resolver, TABLE, Types,
};
use crate::{
    IrLayoutMagnitude, IrNominal, IrNominalKind, IrReleaseClass, IrShared, IrType, IrWindowShape,
};

/// A lowered program's types, read as the property block reads a type.
struct IrView<'a> {
    nominals: &'a [IrNominal],
    elements: &'a [IrType],
}

impl Types for IrView<'_> {
    type Ty = IrType;

    fn kind(&self, ty: IrType) -> Option<Kind<IrType>> {
        let element = |element: crate::IrElement| self.elements.get(element.index()).copied();
        let prelude = |form, arguments, capacity| Kind::Prelude {
            form,
            arguments,
            capacity,
            entry: None,
        };
        Some(match ty {
            IrType::Unit => Kind::Unit,
            IrType::Bool => Kind::Enum {
                declared: Declared::default(),
                variants: 2,
                payloads: Vec::new(),
            },
            IrType::Integer { width, signed } => Kind::Integer {
                bits: width,
                signed,
            },
            IrType::Float { width } => Kind::Float { bits: width },
            IrType::Array { element: e, length } => prelude(
                PreludeStruct::Array,
                vec![element(e)?],
                Capacity::Constant(Some(length)),
            ),
            IrType::Buffer { element: e } => {
                prelude(PreludeStruct::Array, vec![element(e)?], Capacity::Runtime)
            }
            IrType::Segments { element: e } => prelude(
                PreludeStruct::Segments,
                vec![element(e)?],
                Capacity::Runtime,
            ),
            IrType::Window {
                shape,
                element: e,
                capacity,
            } => prelude(
                match shape {
                    IrWindowShape::Slots => PreludeStruct::Slots,
                    IrWindowShape::Ring => PreludeStruct::Ring,
                    IrWindowShape::Paged => PreludeStruct::Paged,
                },
                vec![element(e)?],
                capacity.map_or(Capacity::Runtime, |n| Capacity::Constant(Some(n))),
            ),
            IrType::KeySet => prelude(PreludeStruct::KeySet, Vec::new(), Capacity::Runtime),
            IrType::Entries { element: e } => Kind::Prelude {
                form: PreludeStruct::Entries,
                arguments: Vec::new(),
                capacity: Capacity::Runtime,
                entry: Some(element(e)?),
            },
            IrType::Nominal(id) => {
                let nominal = self.nominals.get(id.index())?;
                // A host struct appendix B names: its name, and its module in
                // its stable module-qualified spelling.
                let host = TABLE
                    .host_row_names
                    .iter()
                    .find(|(module, name)| {
                        *name == nominal.name
                            && nominal
                                .stable
                                .as_deref()
                                .is_some_and(|stable| stable.contains(module.as_str()))
                    })
                    .cloned();
                match &nominal.kind {
                    IrNominalKind::Struct { fields } => Kind::Struct {
                        declared: Declared {
                            host,
                            ..Declared::default()
                        },
                        fields: fields.iter().map(crate::IrField::ty).collect(),
                    },
                    IrNominalKind::Opaque => Kind::Struct {
                        declared: Declared {
                            opaque: true,
                            host,
                            ..Declared::default()
                        },
                        fields: Vec::new(),
                    },
                    IrNominalKind::Enum { variants } => Kind::Enum {
                        declared: Declared::default(),
                        variants: variants.len(),
                        payloads: variants
                            .iter()
                            .flat_map(|variant| variant.fields().iter().map(crate::IrField::ty))
                            .collect(),
                    },
                    IrNominalKind::Box { referent, release } => prelude(
                        match release {
                            IrReleaseClass::Frozen => PreludeStruct::Frozen,
                            IrReleaseClass::General => PreludeStruct::Box,
                        },
                        vec![*referent],
                        Capacity::Runtime,
                    ),
                    IrNominalKind::Shared {
                        state,
                        shape: IrShared::Map { entry },
                    } => Kind::Prelude {
                        form: PreludeStruct::ConcurrentHashMap,
                        arguments: vec![*state],
                        capacity: Capacity::Runtime,
                        entry: Some(*entry),
                    },
                    IrNominalKind::Shared {
                        state,
                        shape: IrShared::Object,
                    } => match nominal.name.as_str() {
                        "DecisionCell" => {
                            prelude(PreludeStruct::DecisionCell, Vec::new(), Capacity::Runtime)
                        }
                        "SharedRead" => {
                            prelude(PreludeStruct::SharedRead, vec![*state], Capacity::Runtime)
                        }
                        _ => prelude(PreludeStruct::Shared, vec![*state], Capacity::Runtime),
                    },
                }
            }
            // References, runs, captures and analysis-phase types are not
            // stored types [TYPE-8].
            IrType::Address(_)
            | IrType::Run { .. }
            | IrType::Range { .. }
            | IrType::EntriesReference { .. }
            | IrType::RuntimeBoxPayload { .. }
            | IrType::Checked(_) => return None,
        })
    }
}

/// Stored values of the widths, the classes and the constant-capacity
/// shapes, none of which the cases below need to form.
const FIXTURE: &str = "struct Pair {\n  small: u8;\n  wide: u64;\n}\n\nenum Three {\n  First();\n  Second();\n  Third();\n}\n\nenum Shape {\n  Dot();\n  Line(length: u32, weight: f32);\n}\n\nstruct Holder {\n  a: i8;\n  b: u16;\n  c: i32;\n  d: i64;\n  e: f64;\n  f: Bool;\n  g: Pair;\n  h: Three;\n  i: Shape;\n  j: Array<u16, 3>;\n  k: Slots<u32, 5>;\n  l: Ring<Pair, 2>;\n  m: Slots<Pair, 0>;\n  n: Array<u8, 0>;\n  o: Box<u64>;\n  p: Option<u64>;\n}\n\nfn main() -> status: std::process::ExitStatus pure {\n  let cells = box_slots_new::<Holder>(capacity: 0_u64);\n  free_empty(window: move cells);\n  return std::process::exit_status(code: 0_u8);\n}\n";

/// Conformance cases that store the shared handles, a map, a key set, a
/// frozen object, a decision cell and host handles, each a running program.
const CASES: [&str; 5] = [
    "share-pos-key-set-bytes-read-one-object.wf",
    "share1-pos-frozen-nested-release-heap.wf",
    "decision-cell-run-context-alias.wf",
    "pre2-pos-local-offset-reads-wall-clock.wf",
    "msr1-pos-declared-ring-measure-borrows-in-order.wf",
];

/// The rows whose ceiling a stored value of the active language shows; each
/// is met in one program above.
const STORED_FORMS: [Form; 21] = [
    Form::I8,
    Form::U8,
    Form::U16,
    Form::I32,
    Form::U32,
    Form::I64,
    Form::U64,
    Form::F32,
    Form::F64,
    Form::Struct,
    Form::Enum,
    Form::ArrayConstant,
    Form::SlotsConstant,
    Form::RingConstant,
    Form::Box,
    Form::Shared,
    Form::Frozen,
    Form::ConcurrentHashMap,
    Form::KeySet,
    Form::DecisionCell,
    Form::HostHandle,
];

/// [OP-9, TYPE-12] every stored type's Layout ceiling, as the table's cell
/// gives it under OP-9's sequence rule, is the ceiling lowering computes.
#[test]
fn layout_ceiling_cells_are_the_ceilings_lowering_computes() {
    let cases = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("the compiler package lives directly under the repository root")
        .join("tests/conformance/cases");
    let mut programs = vec![("fixture".to_owned(), FIXTURE.as_bytes().to_vec())];
    for case in CASES {
        programs.push((
            case.to_owned(),
            std::fs::read(cases.join(case)).expect("a named case reads"),
        ));
    }
    let mut met = BTreeSet::new();
    let mut unlike = Vec::new();
    for (name, source) in &programs {
        with_ir(source, |program| {
            let view = IrView {
                nominals: program.nominals(),
                elements: program.elements(),
            };
            let resolver = Resolver {
                table: &TABLE,
                types: &view,
            };
            for ty in program_types(program) {
                let Some(kind) = view.kind(ty) else {
                    continue;
                };
                let form = resolver.form(&kind);
                let lowered =
                    crate::lowering::layout_ceiling(program.nominals(), program.elements(), ty)
                        .and_then(|ceiling| match ceiling.size {
                            IrLayoutMagnitude::Finite(size) => Some((size, ceiling.align)),
                            IrLayoutMagnitude::AboveU64 => None,
                        });
                let table = resolver.layout_ceiling(ty);
                if lowered != table {
                    unlike.push(format!(
                        "{name}: {ty:?} ({form:?}): lowering {lowered:?}, the table {table:?}"
                    ));
                } else if table.is_some() {
                    met.insert(format!("{form:?}"));
                }
            }
        });
    }
    let missing = STORED_FORMS
        .iter()
        .map(|form| format!("{form:?}"))
        .filter(|form| !met.contains(form))
        .collect::<Vec<_>>();
    assert!(
        unlike.is_empty() && missing.is_empty(),
        "ceilings that differ:\n{}\nrows no program compared: {missing:?}; rows compared: {met:?}",
        unlike.join("\n")
    );
}

/// Every type a lowered program holds: each nominal, the types of its
/// fields, payloads, content, state and entries, each element type, and the
/// types each function's parameters and result take or address.
fn program_types(program: &crate::IrProgram) -> Vec<IrType> {
    let mut types = Vec::new();
    for nominal in program.nominals() {
        types.push(IrType::Nominal(nominal.id));
        match &nominal.kind {
            IrNominalKind::Struct { fields } => types.extend(fields.iter().map(crate::IrField::ty)),
            IrNominalKind::Enum { variants } => types.extend(
                variants
                    .iter()
                    .flat_map(|variant| variant.fields().iter().map(crate::IrField::ty)),
            ),
            IrNominalKind::Box { referent, .. } => types.push(*referent),
            IrNominalKind::Shared { state, shape } => {
                types.push(*state);
                if let IrShared::Map { entry } = shape {
                    types.push(*entry);
                }
            }
            IrNominalKind::Opaque => {}
        }
    }
    types.extend(program.elements().iter().copied());
    for function in program.functions() {
        types.extend(function.parameters.iter().map(|(_, ty)| *ty));
        types.push(function.result);
    }
    let mut seen = std::collections::HashSet::new();
    types
        .into_iter()
        .map(|ty| match ty {
            IrType::Address(addressed) => addressed.ty(),
            ty => ty,
        })
        .filter(|ty| seen.insert(*ty))
        .collect()
}
