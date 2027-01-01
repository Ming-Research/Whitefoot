//! Reads the type property table [TYPE-12] from the redesigned
//! specification's text, for the build script and for the compiler's tests.
//!
//! The build script includes this file by path and writes [`generate`]'s
//! output, the table as Rust data, into its output directory; the property
//! block includes that output. Nothing here is a copy of the table: the
//! vocabulary below is the set of values and forms whose meanings the property
//! block implements, so a cell, a value of the table of values or a row this
//! vocabulary does not know, or a known value the table of values no longer
//! gives, stops the build with a message naming it.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

/// A column's header, the field of `Cells` it fills, the Rust enum of its
/// values, and each value's spelling with its variant.
type Column = (
    &'static str,
    &'static str,
    &'static str,
    &'static [(&'static str, &'static str)],
);

/// The property table's columns after Type form. `(N, N)` is the one value
/// with numbers.
const COLUMNS: &[Column] = &[
    (
        "Parts",
        "parts",
        "Parts",
        &[
            ("none", "None"),
            ("fields owned", "FieldsOwned"),
            ("payload fields owned", "PayloadFieldsOwned"),
            ("elements owned", "ElementsOwned"),
            ("content owned", "ContentOwned"),
            ("entries owned", "EntriesOwned"),
            ("state reached", "StateReached"),
            ("value reached", "ValueReached"),
            ("entries reached", "EntriesReached"),
            ("elements reached", "ElementsReached"),
            ("by argument", "ByArgument"),
        ],
    ),
    (
        "Copy",
        "copy",
        "Capability",
        &[
            ("yes", "Yes"),
            ("no", "No"),
            ("by parts", "ByParts"),
            ("by bound", "ByBound"),
            ("-", "NotApplicable"),
        ],
    ),
    (
        "Drop",
        "drop",
        "Droppable",
        &[
            ("yes", "Yes"),
            ("by parts", "ByParts"),
            ("as state", "AsState"),
            ("by bound", "ByBound"),
            ("-", "NotApplicable"),
        ],
    ),
    (
        "`==`",
        "equality",
        "Equality",
        &[
            ("yes", "Yes"),
            ("no", "No"),
            ("by parts", "ByParts"),
            ("by bound", "ByBound"),
            ("-", "NotApplicable"),
        ],
    ),
    (
        "Placement",
        "placement",
        "Placement",
        &[
            ("any", "Any"),
            ("any but const item", "AnyButConstItem"),
            ("cell content", "CellContent"),
            ("by argument", "ByArgument"),
            ("none", "None"),
        ],
    ),
    (
        "Storage",
        "storage",
        "Storage",
        &[
            ("inline", "Inline"),
            ("cell", "Cell"),
            ("in a cell", "InACell"),
            ("in a cell, with pages", "InACellWithPages"),
            ("static at capacity 0", "StaticAtCapacityZero"),
            ("runtime", "Runtime"),
            ("by argument", "ByArgument"),
            ("-", "NotApplicable"),
        ],
    ),
    (
        "Subscript (slot map injective; contiguous)",
        "subscript",
        "Subscript",
        &[
            ("none", "None"),
            ("offset", "Offset"),
            ("entry offset", "EntryOffset"),
            ("key", "Key"),
            ("segment offset", "SegmentOffset"),
            ("page", "Page"),
            ("injective", "Injective"),
            ("contiguous", "Contiguous"),
        ],
    ),
    (
        "Measures",
        "measures",
        "Measure",
        &[
            ("none", "None"),
            ("len constant", "LenConstant"),
            ("len exact", "LenExact"),
            ("len bounded", "LenBounded"),
            ("cap constant", "CapConstant"),
            ("cap exact", "CapExact"),
            ("head bounded", "HeadBounded"),
            ("bytes bounded", "BytesBounded"),
            ("run len", "RunLen"),
            ("page count", "PageCount"),
        ],
    ),
    (
        "Release does work",
        "release",
        "Release",
        &[
            ("no", "No"),
            ("parts", "Parts"),
            ("parts, then cell", "PartsThenCell"),
            ("parts, then pages", "PartsThenPages"),
            ("parts, then storage", "PartsThenStorage"),
            ("storage", "Storage"),
            ("handle", "Handle"),
            ("by bound", "ByBound"),
            ("-", "NotApplicable"),
        ],
    ),
    (
        "Changes by itself",
        "changes",
        "Changes",
        &[
            ("yes", "Yes"),
            ("no", "No"),
            ("by host table", "ByHostTable"),
            ("by argument", "ByArgument"),
            ("-", "NotApplicable"),
        ],
    ),
    (
        "Settles once",
        "settles",
        "Settles",
        &[
            ("yes", "Yes"),
            ("no", "No"),
            ("by host table", "ByHostTable"),
            ("-", "NotApplicable"),
        ],
    ),
    (
        "Shared access (shared handle; one-word cell; host handle)",
        "shared_access",
        "SharedAccess",
        &[
            ("none", "None"),
            ("shared handle", "SharedHandle"),
            ("one-word cell", "OneWordCell"),
            ("host handle", "HostHandle"),
            ("by argument", "ByArgument"),
            ("-", "NotApplicable"),
        ],
    ),
    (
        "Layout ceiling",
        "layout",
        "Layout",
        &[
            ("(N, N)", "Pair"),
            ("fields in sequence", "FieldsInSequence"),
            ("tag then payloads", "TagThenPayloads"),
            ("elements repeated", "ElementsRepeated"),
            (
                "elements repeated, then a word",
                "ElementsRepeatedThenAWord",
            ),
            (
                "elements repeated, then two words",
                "ElementsRepeatedThenTwoWords",
            ),
            ("by argument", "ByArgument"),
            ("-", "NotApplicable"),
        ],
    ),
    (
        "Reference origin",
        "reference_origin",
        "ReferenceOrigin",
        &[("none", "None"), ("range", "Range"), ("run", "Run")],
    ),
];

/// The rows' type forms, each as its Type form cell writes it, a named form
/// in backticks or a class in words, with its variant of `Form`.
const FORMS: &[(&str, &str)] = &[
    ("`i8`", "I8"),
    ("`u8`", "U8"),
    ("`i16`", "I16"),
    ("`u16`", "U16"),
    ("`i32`", "I32"),
    ("`u32`", "U32"),
    ("`i64`", "I64"),
    ("`u64`", "U64"),
    ("`f32`", "F32"),
    ("`f64`", "F64"),
    ("`unit`", "Unit"),
    ("a struct that is not opaque", "Struct"),
    ("an enum", "Enum"),
    (
        "an opaque struct with fields that no row names",
        "FieldedOpaque",
    ),
    (
        "a fieldless opaque struct that no row names",
        "FieldlessOpaque",
    ),
    ("`Array<T, N>`", "ArrayConstant"),
    ("`Array<T>`", "Array"),
    ("`Slots<T, N>`", "SlotsConstant"),
    ("`Slots<T>`", "Slots"),
    ("`Ring<T, N>`", "RingConstant"),
    ("`Ring<T>`", "Ring"),
    ("`Segments<T>`", "Segments"),
    ("`Paged<T>`", "Paged"),
    ("`Box<T>`", "Box"),
    ("`Shared<T>`", "Shared"),
    ("`SharedRead<T>`", "SharedRead"),
    ("`Frozen<T>`", "Frozen"),
    ("`ConcurrentHashMap<V>`", "ConcurrentHashMap"),
    ("`KeySet`", "KeySet"),
    ("`Entries<V>`", "Entries"),
    ("`DecisionCell`", "DecisionCell"),
    ("the run a `&[T]` names", "SliceRun"),
    ("the run a `&Run<T>` names", "PagedRun"),
    ("a type parameter", "TypeParameter"),
];

/// The header every property table has, chapter 6's and appendix B's.
const HEADER: &str = "| Type form | Parts | Copy | Drop | `==` | Placement | Storage | Subscript (slot map injective; contiguous) | Measures | Release does work | Changes by itself | Settles once | Shared access (shared handle; one-word cell; host handle) | Layout ceiling | Reference origin |";

/// The header of TYPE-12's table of values.
const VALUES_HEADER: &str = "| Column | Value | Meaning |";

/// The header of each host module's table of its opaque structs' Changes by
/// itself and Settles once cells [PRE-2].
const HOST_CELLS_HEADER: &str = "| Opaque struct | Changes by itself | Settles once |";

/// The table as Rust source: a function `generated() -> Table` over the
/// property block's types, from the core `spec` and its appendix file
/// `appendix`. Every fault is collected and reported at once.
pub(crate) fn generate(spec: &str, appendix: &str) -> Result<String, Vec<String>> {
    let mut faults = Vec::new();
    let values = table_of_values(spec, &mut faults);
    let rows = property_rows(spec, &values, &mut faults);
    let host = host_row(appendix, &values, &mut faults);
    let host_cells = host_cells(appendix, &mut faults);
    let modifiers = prelude_modifiers(appendix, &mut faults);
    if !faults.is_empty() {
        return Err(faults);
    }
    let mut out = String::from(
        "// Generated by build.rs from the redesigned specification's type property table [TYPE-12]; not committed.\n\n",
    );
    out.push_str("pub(crate) fn generated() -> Table {\n    Table {\n        rows: vec![\n");
    for (form, cells) in &rows {
        let _ = writeln!(
            out,
            "            Row {{ form: Form::{form}, cells: {cells} }},"
        );
    }
    out.push_str("        ],\n");
    let (names, cells) = host.unwrap_or_default();
    let _ = writeln!(
        out,
        "        host_row: Row {{ form: Form::HostHandle, cells: {cells} }},"
    );
    out.push_str("        host_row_names: vec![\n");
    for (module, name) in names {
        let _ = writeln!(
            out,
            "            ({module:?}.to_owned(), {name:?}.to_owned()),"
        );
    }
    out.push_str("        ],\n        host_cells: vec![\n");
    for (module, name, changes, settles) in host_cells {
        let changes = if changes {
            "Changes::Yes"
        } else {
            "Changes::No"
        };
        let settles = if settles {
            "Settles::Yes"
        } else {
            "Settles::No"
        };
        let _ = writeln!(
            out,
            "            HostCells {{ module: {module:?}.to_owned(), name: {name:?}.to_owned(), changes: {changes}, settles: {settles} }},"
        );
    }
    out.push_str("        ],\n        prelude_modifiers: vec![\n");
    for (name, nocopy, nodrop) in modifiers {
        let _ = writeln!(
            out,
            "            ({name:?}.to_owned(), Modifiers {{ nocopy: {nocopy}, nodrop: {nodrop} }}),"
        );
    }
    out.push_str("        ],\n    }\n}\n");
    Ok(out)
}

/// The cells of one table line, without the outer bars.
fn cells(line: &str) -> Vec<String> {
    let inner = line.trim().trim_start_matches('|').trim_end_matches('|');
    inner
        .split(" | ")
        .map(|cell| cell.trim().to_owned())
        .collect()
}

/// The rows of each table whose header line is `header`, in `text`.
fn tables_with(text: &str, header: &str) -> Vec<Vec<Vec<String>>> {
    let lines = text.lines().collect::<Vec<_>>();
    let mut tables = Vec::new();
    let mut index = 0;
    while index < lines.len() {
        if lines[index].trim() == header {
            let mut rows = Vec::new();
            index += 2;
            while index < lines.len() && lines[index].trim_start().starts_with('|') {
                rows.push(cells(lines[index]));
                index += 1;
            }
            tables.push(rows);
        } else {
            index += 1;
        }
    }
    tables
}

/// Each column's values as TYPE-12's table of values gives them. A value the
/// vocabulary does not know, and a known value the table does not give, are
/// faults.
fn table_of_values(spec: &str, faults: &mut Vec<String>) -> BTreeMap<String, BTreeSet<String>> {
    let tables = tables_with(spec, VALUES_HEADER);
    let mut values: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let [table] = tables.as_slice() else {
        faults.push(format!(
            "the specification has {} tables headed `{VALUES_HEADER}`, where TYPE-12 has one",
            tables.len()
        ));
        return values;
    };
    for row in table {
        let [column, value, _meaning] = row.as_slice() else {
            faults.push(format!(
                "a row of the table of values has {} cells: {row:?}",
                row.len()
            ));
            continue;
        };
        let Some(value) = value
            .strip_prefix('`')
            .and_then(|value| value.strip_suffix('`'))
        else {
            faults.push(format!(
                "the value `{value}` of column {column} is not in backticks"
            ));
            continue;
        };
        values
            .entry(column.clone())
            .or_default()
            .insert(value.to_owned());
    }
    for (column, _, _, known) in COLUMNS {
        let given = values.get(*column).cloned().unwrap_or_default();
        for value in &given {
            if !known.iter().any(|(spelling, _)| spelling == value) {
                faults.push(format!(
                    "column {column} has the value `{value}`, whose meaning the property block does not implement"
                ));
            }
        }
        for (spelling, _) in *known {
            if !given.contains(*spelling) {
                faults.push(format!(
                    "the property block implements the value `{spelling}` of column {column}, which the table of values no longer gives"
                ));
            }
        }
    }
    for column in values.keys() {
        if !COLUMNS.iter().any(|(name, ..)| name == column) {
            faults.push(format!("the table of values names the column {column}, which the property table does not have"));
        }
    }
    values
}

/// One cell's values as Rust, `vec![Enum::Variant, ...]`.
fn cell_source(
    column: usize,
    cell: &str,
    values: &BTreeMap<String, BTreeSet<String>>,
    form: &str,
    faults: &mut Vec<String>,
) -> String {
    let (name, _, enumeration, known) = COLUMNS[column];
    let mut variants = Vec::new();
    for value in split_values(cell) {
        let (spelling, numbers) = match pair(value) {
            Some((size, align)) => ("(N, N)", Some((size, align))),
            None => (value, None),
        };
        let given = values
            .get(name)
            .is_some_and(|given| given.contains(spelling));
        let Some((_, variant)) = known.iter().find(|(known, _)| *known == spelling) else {
            faults.push(format!("the cell {name} of {form} holds `{value}`, which is no value the property block knows"));
            continue;
        };
        if !given {
            faults.push(format!("the cell {name} of {form} holds `{value}`, which the table of values does not give its column"));
        }
        variants.push(match numbers {
            Some((size, align)) => format!("{enumeration}::{variant}({size}, {align})"),
            None => format!("{enumeration}::{variant}"),
        });
    }
    format!("vec![{}]", variants.join(", "))
}

/// A cell's values: several are joined by `; `, and the one value with a
/// comma, `(N, N)`, and the values with ", then", keep theirs.
fn split_values(cell: &str) -> Vec<&str> {
    cell.split("; ").map(str::trim).collect()
}

/// `(size, align)` read from a cell such as `(32, 16)`.
fn pair(value: &str) -> Option<(u64, u64)> {
    let inner = value.strip_prefix('(')?.strip_suffix(')')?;
    let (size, align) = inner.split_once(", ")?;
    Some((size.parse().ok()?, align.parse().ok()?))
}

/// The `Cells { ... }` of one row's cells after its Type form.
fn row_source(
    row: &[String],
    values: &BTreeMap<String, BTreeSet<String>>,
    form: &str,
    faults: &mut Vec<String>,
) -> String {
    let mut fields = Vec::new();
    for (column, (_, field, _, _)) in COLUMNS.iter().enumerate() {
        let cell = row.get(column + 1).map_or("", String::as_str);
        fields.push(format!(
            "{field}: {}",
            cell_source(column, cell, values, form, faults)
        ));
    }
    format!("Cells {{ {} }}", fields.join(", "))
}

/// The forms a Type form cell names: each backticked form of a list joined
/// by `, `, or the whole cell for a class written in words.
fn forms_of(cell: &str) -> Vec<&str> {
    let named = cell.split(", ").collect::<Vec<_>>();
    if named
        .iter()
        .all(|form| form.starts_with('`') && form.ends_with('`') && form.matches('`').count() == 2)
    {
        named
    } else {
        vec![cell]
    }
}

/// Chapter 6's property table rows, one per form, each as its `Form` variant
/// and its cells. Every form of the vocabulary must have exactly one row.
fn property_rows(
    spec: &str,
    values: &BTreeMap<String, BTreeSet<String>>,
    faults: &mut Vec<String>,
) -> Vec<(String, String)> {
    let tables = tables_with(spec, HEADER);
    let [table] = tables.as_slice() else {
        faults.push(format!(
            "the core has {} type property tables, where chapter 6 has one",
            tables.len()
        ));
        return Vec::new();
    };
    let mut rows = Vec::new();
    let mut seen = BTreeSet::new();
    for row in table {
        if row.len() != COLUMNS.len() + 1 {
            faults.push(format!(
                "a row of the type property table has {} cells: {row:?}",
                row.len()
            ));
            continue;
        }
        for form in forms_of(&row[0]) {
            let Some((_, variant)) = FORMS.iter().find(|(spelling, _)| *spelling == form) else {
                faults.push(format!("the type property table has a row for {form}, which the property block does not resolve"));
                continue;
            };
            if !seen.insert(*variant) {
                faults.push(format!("the type property table names {form} in two rows"));
            }
            rows.push(((*variant).to_owned(), row_source(row, values, form, faults)));
        }
    }
    for (spelling, variant) in FORMS {
        if !seen.contains(variant) {
            faults.push(format!("the type property table has no row for {spelling}"));
        }
    }
    rows
}

/// Appendix B's one row: the host structs it names, each as its module and
/// name, and its cells.
fn host_row(
    appendix: &str,
    values: &BTreeMap<String, BTreeSet<String>>,
    faults: &mut Vec<String>,
) -> Option<(Vec<(String, String)>, String)> {
    let tables = tables_with(appendix, HEADER);
    let [table] = tables.as_slice() else {
        faults.push(format!(
            "the appendix has {} type property tables, where appendix B has one",
            tables.len()
        ));
        return None;
    };
    let [row] = table.as_slice() else {
        faults.push(format!(
            "appendix B's type property table has {} rows, where it has one",
            table.len()
        ));
        return None;
    };
    if row.len() != COLUMNS.len() + 1 {
        faults.push(format!("appendix B's row has {} cells", row.len()));
        return None;
    }
    let mut names = Vec::new();
    for form in row[0].split(", ") {
        let path = form
            .strip_prefix("`std::")
            .and_then(|path| path.strip_suffix('`'))
            .and_then(|path| path.split_once("::"));
        match path {
            Some((module, name)) if !name.contains("::") => {
                names.push((module.to_owned(), name.to_owned()));
            }
            _ => faults.push(format!(
                "appendix B's row names {form}, which is no `std::module::Name`"
            )),
        }
    }
    Some((names, row_source(row, values, "appendix B's row", faults)))
}

/// Each host module's opaque structs with their Changes by itself and Settles
/// once cells, from its marker line ``std::<m>`, the record
/// `<m>/module.wfm`:` and the table after it.
fn host_cells(appendix: &str, faults: &mut Vec<String>) -> Vec<(String, String, bool, bool)> {
    let mut found = Vec::new();
    let yes = |cell: Option<&String>| match cell.map(String::as_str) {
        Some("yes") => Some(true),
        Some("no") => Some(false),
        _ => None,
    };
    let mut module: Option<String> = None;
    let lines = appendix.lines().collect::<Vec<_>>();
    let mut index = 0;
    while index < lines.len() {
        let line = lines[index].trim();
        if let Some(rest) = line.strip_prefix("`std::")
            && let Some((name, _)) = rest.split_once("`, the record `")
            && line.ends_with("/module.wfm`:")
        {
            module = Some(name.to_owned());
        }
        if line == HOST_CELLS_HEADER {
            let Some(current) = module.clone() else {
                faults.push(
                    "a table of host opaque structs' cells precedes every module marker".to_owned(),
                );
                index += 1;
                continue;
            };
            index += 2;
            while index < lines.len() && lines[index].trim_start().starts_with('|') {
                let row = cells(lines[index]);
                let name = row
                    .first()
                    .and_then(|name| name.strip_prefix('`'))
                    .and_then(|name| name.strip_suffix('`'));
                match (name, yes(row.get(1)), yes(row.get(2))) {
                    (Some(name), Some(changes), Some(settles)) if row.len() == 3 => {
                        found.push((current.clone(), name.to_owned(), changes, settles));
                    }
                    _ => faults.push(format!("std::{current}'s table has the row {row:?}")),
                }
                index += 1;
            }
            continue;
        }
        index += 1;
    }
    if found.is_empty() {
        faults.push("the appendix has no table of host opaque structs' cells".to_owned());
    }
    found
}

/// The capability modifiers of appendix A's opaque structs, each by name.
/// Read line by line, so a checkout that ends its lines with CRLF reads the
/// same.
fn prelude_modifiers(appendix: &str, faults: &mut Vec<String>) -> Vec<(String, bool, bool)> {
    let mut in_prelude = false;
    let mut modifiers = Vec::new();
    for line in appendix.lines() {
        if line.starts_with("## ") {
            in_prelude = line == "## A. Prelude";
            continue;
        }
        if !in_prelude {
            continue;
        }
        let Some(rest) = line.strip_prefix("opaque ") else {
            continue;
        };
        let (nocopy, nodrop, rest) = if let Some(rest) = rest.strip_prefix("nocopy ") {
            (true, false, rest)
        } else if let Some(rest) = rest.strip_prefix("nodrop ") {
            (false, true, rest)
        } else {
            (false, false, rest)
        };
        let Some(rest) = rest.strip_prefix("struct ") else {
            continue;
        };
        let name = rest
            .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .next()
            .unwrap_or("");
        modifiers.push((name.to_owned(), nocopy, nodrop));
    }
    if modifiers.is_empty() {
        faults.push("appendix A declares no opaque struct".to_owned());
    }
    modifiers
}
