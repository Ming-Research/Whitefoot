//! Full-row extraction locks for the [OP-17] operation table and for the
//! measures of the [TYPE-12] property table.
//!
//! The compiler encodes each operation's operand types, result type and
//! spelling, and each measure's class, as code. These locks compare them with
//! the specification's own cells, in both directions: the variant-to-spelling
//! maps are exhaustive matches with no wildcard arm, so a new compiler
//! operation cannot be added without naming its row, and a row whose spelling
//! matches no operation fails the coverage assertion. The windows' rows,
//! called through their records, are the prelude's.
//!
//! They do not establish that the operations compute the right values, which
//! the semantic and backend tests do, and they say nothing about the rows this
//! module deliberately does not model (see `UNMODELLED_ROW_SPELLINGS`).

use std::collections::{BTreeSet, HashSet};

use crate::semantic::model::{
    CheckedFloatOperation, CheckedIntegerErrorClass, CheckedIntegerOperation, CheckedMeasure,
    CheckedType, FloatType, IntegerType, MeasureCell, MeasuredKind,
};

/// The rows of the specification's tables whose header line starts with
/// `header`, in its order, each as its cells: the type table's rows of the
/// host's types are the appendix's.
fn table_rows(header: &str) -> Vec<Vec<&'static str>> {
    let marker = format!("\n{header}");
    let tables = crate::ACTIVE_KERNEL_SPEC_TEXT
        .split(marker.as_str())
        .skip(1);
    let rows = tables
        .flat_map(|after| {
            after
                .lines()
                .skip(1)
                .take_while(|line| line.starts_with('|'))
                .filter(|line| !line.starts_with("| ---"))
                .map(|line| line.trim_matches('|').split('|').map(str::trim).collect())
        })
        .collect::<Vec<_>>();
    assert!(!rows.is_empty(), "the specification has a table {header}");
    rows
}

/// One extracted row of the operation table.
#[derive(Debug, Eq, PartialEq)]
struct OpsRow {
    /// Every backticked spelling of the Operation cell, in written order.
    ops: Vec<String>,
    /// The operand types, as the Operand types cell's list writes them.
    parameters: Vec<&'static str>,
    /// What the rest of that cell says of the types it names.
    domain: &'static str,
    result: &'static str,
}

/// The operation table's rows that no record of the prelude is called for.
fn ops_rows() -> Vec<OpsRow> {
    table_rows("| Operation | Operand types | Result type |")
        .into_iter()
        .filter(|cells| !cells[0].contains("called through its record"))
        .map(|cells| {
            let ops = cells[0]
                .split('`')
                .skip(1)
                .step_by(2)
                .map(str::to_owned)
                .collect::<Vec<_>>();
            assert!(!ops.is_empty(), "a row names at least one operation");
            let (list, domain) = cells[1]
                .strip_prefix('(')
                .and_then(|rest| rest.split_once(')'))
                .expect("a row lists its operand types");
            OpsRow {
                ops,
                parameters: if list.is_empty() {
                    Vec::new()
                } else {
                    list.split(", ").collect()
                },
                domain: domain.trim_start_matches(", "),
                result: cells[2],
            }
        })
        .collect()
}

/// Finds the one row that names `spelling`.
fn row_of<'rows>(rows: &'rows [OpsRow], spelling: &str) -> &'rows OpsRow {
    let mut found = rows
        .iter()
        .filter(|row| row.ops.iter().any(|op| op == spelling));
    let row = found
        .next()
        .unwrap_or_else(|| panic!("no operation table row names {spelling}"));
    assert!(
        found.next().is_none(),
        "{spelling} appears in more than one operation table row"
    );
    row
}

/// The [OP-7] spelling of each integer operation, from the compiler's own
/// exhaustive map.
///
/// The map moved to `CheckedIntegerOperation::spelling` when REL-3 began
/// rendering its goal in source terms: one map serves the diagnostic and this
/// lock, so a diagnostic can never print a spelling this test has not compared
/// with the specification table.
const fn integer_spelling(operation: CheckedIntegerOperation) -> &'static str {
    operation.spelling()
}

const INTEGER_OPERATIONS: [CheckedIntegerOperation; 54] = {
    use CheckedIntegerOperation as Op;
    [
        Op::AddWrap,
        Op::SubtractWrap,
        Op::MultiplyWrap,
        Op::AddExact,
        Op::SubtractExact,
        Op::MultiplyExact,
        Op::AddDefined,
        Op::SubtractDefined,
        Op::MultiplyDefined,
        Op::AddChecked,
        Op::SubtractChecked,
        Op::MultiplyChecked,
        Op::DivideExact,
        Op::RemainderExact,
        Op::DivideDefined,
        Op::RemainderDefined,
        Op::DivideChecked,
        Op::RemainderChecked,
        Op::AbsoluteWrap,
        Op::AbsoluteExact,
        Op::AbsoluteDefined,
        Op::AbsoluteChecked,
        Op::NegateWrap,
        Op::NegateExact,
        Op::NegateDefined,
        Op::NegateChecked,
        Op::BitAnd,
        Op::BitOr,
        Op::BitXor,
        Op::BitNot,
        Op::ShiftLeftWrap,
        Op::ShiftRightWrap,
        Op::ShiftLeftExact,
        Op::ShiftRightExact,
        Op::ShiftLeftDefined,
        Op::ShiftRightDefined,
        Op::RotateLeft,
        Op::RotateRight,
        Op::PopulationCount,
        Op::LeadingZeros,
        Op::TrailingZeros,
        Op::ByteSwap,
        Op::MultiplyHigh,
        Op::AddSaturating,
        Op::SubtractSaturating,
        Op::MultiplySaturating,
        Op::Minimum,
        Op::Maximum,
        Op::Equal,
        Op::NotEqual,
        Op::Less,
        Op::LessEqual,
        Op::Greater,
        Op::GreaterEqual,
    ]
};

/// The [OP-7] spelling of each float operation, from the compiler's own
/// exhaustive map.
const fn float_spelling(operation: CheckedFloatOperation) -> &'static str {
    operation.spelling()
}

const FLOAT_OPERATIONS: [CheckedFloatOperation; 24] = {
    use CheckedFloatOperation as Op;
    [
        Op::AddStrict,
        Op::SubtractStrict,
        Op::MultiplyStrict,
        Op::DivideStrict,
        Op::Equal,
        Op::Less,
        Op::LessEqual,
        Op::Greater,
        Op::GreaterEqual,
        Op::NotEqual,
        Op::Negate,
        Op::Absolute,
        Op::CopySign,
        Op::Minimum,
        Op::Maximum,
        Op::Floor,
        Op::Ceil,
        Op::Truncate,
        Op::RoundEven,
        Op::Remainder,
        Op::SquareRootStrict,
        Op::FusedMultiplyAddStrict,
        Op::Infinity,
        Op::Nan,
    ]
};

/// The four Bool rows. Their arity is decided at the call site rather than by
/// an accessor, so the lock covers their cells and arity only.
const BOOLEAN_SPELLINGS: [(&str, usize); 4] = [("band", 2), ("bor", 2), ("bxor", 2), ("bnot", 1)];

/// The table spellings no scalar-operation model covers.
///
/// Each is checked by its own rule's tests rather than by a scalar-operation
/// accessor: the conversions carry written type pairs, and the two tag
/// comparisons take one exact nominal tag-only enum rather than a numeric
/// domain. Listing them explicitly is what makes the coverage assertion below
/// two-sided — a new row is a failure unless someone decides which side it
/// belongs on.
///
/// v0.60 removed twelve of the sixteen rows this list used to carry. The
/// measure readers `len_of`, `cap_of` and `head_of` are retired:
/// a measure is a `psuffix` field selection on a measured place and is not a
/// call [OP-15, TYPE-10]. The views `slice_of` and `mut_slice_of` are retired
/// with views, a range reference being formed by `&x[lo..hi]` [REF-4]. The
/// constructions `box_new`, `arena_new`, `array_new` and `buffer_new`, and
/// the allocation-fit predicates `buffer_fits` and `buffer_vacant`, are
/// retired from the table: construction is the closed set of [PRE-1]
/// construction functions [OP-13], which are ordinary records and not
/// operation-table rows, and allocation is total so no source predicate
/// decides it [STOR-8].
const UNMODELLED_ROW_SPELLINGS: [&str; 6] = [
    "cvt",
    "cvt.checked",
    "cvt.defined",
    "cvt.wrap",
    "cvt.nearest",
    "reinterpret",
];

const ALL_INTEGER_TYPES: [IntegerType; 8] = [
    IntegerType::I8,
    IntegerType::I16,
    IntegerType::I32,
    IntegerType::I64,
    IntegerType::U8,
    IntegerType::U16,
    IntegerType::U32,
    IntegerType::U64,
];

/// Every table spelling is either modelled by a scalar operation or explicitly
/// excluded, and nothing is both.
#[test]
fn the_operation_table_and_the_compilers_operations_name_the_same_spellings() {
    let rows = ops_rows();
    let table: BTreeSet<String> = rows.iter().flat_map(|row| row.ops.clone()).collect();

    let mut modelled: BTreeSet<String> = BTreeSet::new();
    for operation in INTEGER_OPERATIONS {
        assert!(
            modelled.insert(integer_spelling(operation).to_owned()),
            "{operation:?} repeats a spelling"
        );
    }
    for operation in FLOAT_OPERATIONS {
        assert!(
            modelled.insert(float_spelling(operation).to_owned()),
            "{operation:?} repeats a spelling"
        );
    }
    for (spelling, _) in BOOLEAN_SPELLINGS {
        assert!(modelled.insert(spelling.to_owned()));
    }
    for spelling in UNMODELLED_ROW_SPELLINGS {
        assert!(
            modelled.insert(spelling.to_owned()),
            "{spelling} is both modelled and excluded"
        );
    }

    assert_eq!(
        table, modelled,
        "the table's Operation column and the compiler's operations disagree"
    );
}

/// The Operand types and Result type cells of every modelled row decide the
/// operand count, the argument types, and the result type.
#[test]
fn the_operand_and_result_cells_decide_arity_argument_types_and_results() {
    let rows = ops_rows();
    let mut checked_rows = 0;
    for operation in INTEGER_OPERATIONS {
        let spelling = integer_spelling(operation);
        let row = row_of(&rows, spelling);
        let parameters = &row.parameters;
        assert_eq!(
            parameters.len(),
            operation.operand_count(),
            "{spelling} is written {:?} but the compiler expects {} operands",
            row.parameters,
            operation.operand_count()
        );

        // The selected type stands in for the row's `T`. i32 is an arbitrary
        // member of every integer domain the table writes, so it exercises the
        // substitution without standing in for a domain judgment, which the
        // domain test below makes separately.
        let selected = CheckedType::Integer(IntegerType::I32);
        for (index, written) in parameters.iter().enumerate() {
            let expected = match *written {
                "T" => selected,
                "u32" => CheckedType::Integer(IntegerType::U32),
                other => panic!("{spelling} writes an unmodelled parameter type {other}"),
            };
            assert_eq!(
                operation.argument_type(selected, index),
                Some(expected),
                "{spelling} argument {index} is written {written}"
            );
        }
        assert_eq!(operation.argument_type(selected, parameters.len()), None);

        match row.result {
            "T" => assert_eq!(operation.scalar_result_type(selected), Some(selected)),
            "Bool" => assert_eq!(
                operation.scalar_result_type(selected),
                Some(CheckedType::Bool)
            ),
            "u32" => assert_eq!(
                operation.scalar_result_type(selected),
                Some(CheckedType::Integer(IntegerType::U32))
            ),
            written => {
                let error = written
                    .strip_prefix("Result<T, ")
                    .and_then(|rest| rest.strip_suffix('>'))
                    .unwrap_or_else(|| panic!("{spelling} writes an unmodelled result {written}"));
                // A `Result` row is exactly a row with no scalar result, and
                // its error type is the cell's own spelling.
                assert_eq!(
                    operation.scalar_result_type(selected),
                    None,
                    "{spelling} produces {written} yet reports a scalar result"
                );
                assert_eq!(
                    operation
                        .checked_error()
                        .map(CheckedIntegerErrorClass::spelling),
                    Some(error),
                    "{spelling} is written {written}"
                );
                checked_rows += 1;
            }
        }
        if !row.result.starts_with("Result<") {
            assert_eq!(
                operation.checked_error(),
                None,
                "{spelling} has a scalar result yet names a checked error"
            );
        }
    }
    // Seven checked integer operations: add, subtract, multiply, divide,
    // remainder, negate, absolute.
    assert_eq!(checked_rows, 7);

    for operation in FLOAT_OPERATIONS {
        let spelling = float_spelling(operation);
        let row = row_of(&rows, spelling);
        let parameters = &row.parameters;
        assert_eq!(
            parameters.len(),
            operation.operand_count(),
            "{spelling} is written {:?}",
            row.parameters
        );
        assert!(
            parameters.iter().all(|written| *written == "F"),
            "{spelling} writes a float operand that is not its type"
        );
        let selected = CheckedType::Float(FloatType::F64);
        let expected = match row.result {
            "F" => selected,
            "Bool" => CheckedType::Bool,
            written => panic!("{spelling} writes an unmodelled result {written}"),
        };
        assert_eq!(operation.result_type(selected), expected, "{spelling}");
    }

    for (spelling, arity) in BOOLEAN_SPELLINGS {
        let row = row_of(&rows, spelling);
        let parameters = &row.parameters;
        assert_eq!(parameters.len(), arity, "{spelling}");
        assert!(parameters.iter().all(|written| *written == "Bool"));
        assert_eq!(row.result, "Bool", "{spelling}");
    }
}

/// What a modelled integer row says of its type decides which operand types
/// the operation accepts.
///
/// The domain tokens are sampled at their boundaries rather than swept: `i8`
/// versus `i16` is the whole content of `width 16 or more`, and one signed and one
/// unsigned type is the whole content of `T signed integer`. Bool stands in for
/// every non-integer operand, which every integer row must refuse.
#[test]
fn the_operand_cell_decides_which_types_are_accepted() {
    let rows = ops_rows();
    let mut domains: HashSet<&str> = HashSet::new();
    for operation in INTEGER_OPERATIONS {
        let spelling = integer_spelling(operation);
        let row = row_of(&rows, spelling);
        // Equal/NotEqual here model only the integer path of OP-16;
        // structural domains are checked by the value-equality suite.
        let equality = matches!(
            operation,
            CheckedIntegerOperation::Equal | CheckedIntegerOperation::NotEqual
        );
        if equality {
            assert_eq!(row.domain, "T an equality type [OP-16]");
        } else {
            domains.insert(row.domain);
        }
        let accepted: Vec<IntegerType> = ALL_INTEGER_TYPES
            .into_iter()
            .filter(|integer| operation.accepts_operand_type(CheckedType::Integer(*integer)))
            .collect();
        let expected: Vec<IntegerType> = match row.domain {
            "T integer" | "T an equality type [OP-16]" => ALL_INTEGER_TYPES.to_vec(),
            "T signed integer" => ALL_INTEGER_TYPES
                .into_iter()
                .filter(|integer| integer.signed())
                .collect(),
            "T integer of width 16 or more" => ALL_INTEGER_TYPES
                .into_iter()
                .filter(|integer| integer.width() >= 16)
                .collect(),
            other => panic!("{spelling} writes an unmodelled domain {other}"),
        };
        assert_eq!(accepted, expected, "{spelling}'s domain is {}", row.domain);
        assert!(
            !operation.accepts_operand_type(CheckedType::Bool),
            "{spelling} accepts Bool, which no integer domain admits"
        );
    }
    // All three integer domain tokens are exercised; a table that collapsed to
    // one token would otherwise pass every assertion above.
    assert_eq!(domains.len(), 3);

    for operation in FLOAT_OPERATIONS {
        let spelling = float_spelling(operation);
        let row = row_of(&rows, spelling);
        // An operation of no operand is written with its type.
        let expected = if row.parameters.is_empty() {
            "written <F>, F float"
        } else {
            "F float"
        };
        assert_eq!(row.domain, expected, "{spelling}");
    }
    for (spelling, _) in BOOLEAN_SPELLINGS {
        assert_eq!(row_of(&rows, spelling).domain, "", "{spelling}");
    }
}

/// The measures the compiler reads are those the specification's property
/// table gives each type [TYPE-12], each of the class written there.
#[test]
fn the_property_table_and_the_compilers_measures_agree() {
    let kinds = [
        (MeasuredKind::ConstantArray, "`Array<T, N>`"),
        (MeasuredKind::RuntimeArray, "`Array<T>`"),
        (MeasuredKind::ConstantSlots, "`Slots<T, N>`"),
        (MeasuredKind::RuntimeSlots, "`Slots<T>`"),
        (MeasuredKind::ConstantRing, "`Ring<T, N>`"),
        (MeasuredKind::RuntimeRing, "`Ring<T>`"),
        (MeasuredKind::Segments, "`Segments<T>`"),
        (MeasuredKind::Paged, "`Paged<T>`"),
        (MeasuredKind::KeySet, "`KeySet`"),
        (MeasuredKind::Entries, "`Entries<V>`"),
        (MeasuredKind::Range, "the run a `&[T]` names"),
        (MeasuredKind::Range, "the run a `&Run<T>` names"),
    ];
    let measures = [
        CheckedMeasure::Length,
        CheckedMeasure::Capacity,
        CheckedMeasure::Head,
        CheckedMeasure::Bytes,
        CheckedMeasure::Pages,
    ];
    // Measures is the table's ninth column.
    let measured = table_rows("| Type form | Parts | Copy | Drop |")
        .into_iter()
        .map(|cells| (cells[0], cells[8]))
        .filter(|(_, cell)| *cell != "none")
        .collect::<Vec<_>>();
    assert_eq!(
        measured.iter().map(|(form, _)| *form).collect::<Vec<_>>(),
        kinds.iter().map(|(_, form)| *form).collect::<Vec<_>>(),
        "the forms the table gives measures, in its order"
    );
    for ((kind, form), (_, cell)) in kinds.into_iter().zip(measured) {
        let compiled = measures
            .into_iter()
            .filter_map(|measure| {
                let class = match measure.cell(kind) {
                    MeasureCell::Absent => return None,
                    MeasureCell::Bounded => "bounded",
                    MeasureCell::ExactConstant(_) | MeasureCell::ExactTypeConstant => "constant",
                    MeasureCell::ExactExtent | MeasureCell::ExactRuntime => "exact",
                };
                Some(match (kind, measure) {
                    (MeasuredKind::Range, CheckedMeasure::Length) => "run len".to_owned(),
                    (_, CheckedMeasure::Pages) => "page count".to_owned(),
                    _ => format!("{} {class}", measure.spelling()),
                })
            })
            .collect::<Vec<_>>();
        assert_eq!(compiled.join("; "), cell, "{form}");
    }
}
