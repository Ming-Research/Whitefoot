//! The standard library the toolchain supplies [MOD-10]: its graph record and
//! its modules' records, carried from the compiler's own build so that a
//! program is always checked against the library its compiler ships, and the
//! host modules whose definitions the build supplies [PRE-2].

/// The logical path of the standard library's graph record.
#[cfg(test)]
pub(crate) const GRAPH_PATH: &str = "std/modules.wfg";

/// The standard library's graph record, `modules.wfg` below its root: the
/// library's own statement of its modules, which [`MODULES`] carries and a
/// test holds equal to it.
#[cfg(test)]
pub(crate) const GRAPH: &str = include_str!("../../lib/std/modules.wfg");

/// Every record of the standard library's modules, each with its logical
/// path, its path below the library's root after the component `std`
/// [MOD-10], in the order the library's graph registers their modules and
/// each module's interface record first [MOD-2].
pub(crate) const RECORDS: &[(&str, &str)] = &[
    (
        "std/time/module.wfm",
        include_str!("../../lib/std/time/module.wfm"),
    ),
    (
        "std/io/module.wfm",
        include_str!("../../lib/std/io/module.wfm"),
    ),
    (
        "std/text/module.wfm",
        include_str!("../../lib/std/text/module.wfm"),
    ),
    (
        "std/fs/module.wfm",
        include_str!("../../lib/std/fs/module.wfm"),
    ),
    (
        "std/net/module.wfm",
        include_str!("../../lib/std/net/module.wfm"),
    ),
    (
        "std/process/module.wfm",
        include_str!("../../lib/std/process/module.wfm"),
    ),
    (
        "std/snapshot/module.wfm",
        include_str!("../../lib/std/snapshot/module.wfm"),
    ),
    (
        "std/collections/vector/module.wfm",
        include_str!("../../lib/std/collections/vector/module.wfm"),
    ),
    (
        "std/collections/vector/grow-vector.wf",
        include_str!("../../lib/std/collections/vector/grow-vector.wf"),
    ),
    (
        "std/collections/deque/module.wfm",
        include_str!("../../lib/std/collections/deque/module.wfm"),
    ),
    (
        "std/collections/deque/deque.wf",
        include_str!("../../lib/std/collections/deque/deque.wf"),
    ),
    (
        "std/collections/slab/module.wfm",
        include_str!("../../lib/std/collections/slab/module.wfm"),
    ),
    (
        "std/collections/slab/slab.wf",
        include_str!("../../lib/std/collections/slab/slab.wf"),
    ),
    (
        "std/collections/hash_map/module.wfm",
        include_str!("../../lib/std/collections/hash_map/module.wfm"),
    ),
    (
        "std/collections/hash_map/hash-map.wf",
        include_str!("../../lib/std/collections/hash_map/hash-map.wf"),
    ),
    (
        "std/collections/priority_queue/module.wfm",
        include_str!("../../lib/std/collections/priority_queue/module.wfm"),
    ),
    (
        "std/collections/priority_queue/priority-queue.wf",
        include_str!("../../lib/std/collections/priority_queue/priority-queue.wf"),
    ),
    (
        "std/collections/ordered_map/module.wfm",
        include_str!("../../lib/std/collections/ordered_map/module.wfm"),
    ),
    (
        "std/collections/ordered_map/ordered-map.wf",
        include_str!("../../lib/std/collections/ordered_map/ordered-map.wf"),
    ),
];

/// The parts of host module records that the draft states otherwise than the
/// active specification, each as `lib/std` writes it and as the draft does.
/// The first two are effect rows in the draft's order of entries [EFF-1]. In
/// the third, `release_map_reserve` takes the map itself, which is an ordinary
/// value in the draft [SHARE-1, PRE-2]. In the fourth, a cancellation state is
/// `nocopy`: it settles once in the draft, so a program must hold no copy of
/// one to make a state of its own from [SHARE-2, TYPE-12, PRE-2]. In the
/// fifth, `cancel_fire` reads its source: its body changes the state behind
/// the source's handle and not the source [EFF-2, SHARE-3, PRE-2]. The switch
/// to the draft (#480) writes them in `lib/std` and removes this table.
const DRAFT_PARTS: [(&str, &str); 5] = [
    ("reads(cancel), reads(source)", "reads(source), reads(cancel)"),
    ("reads(cancel), reads(address)", "reads(address), reads(cancel)"),
    (
        "(map: &Shared<ConcurrentHashMap<V>>, meter: &MemoryMeter)",
        "(map: &ConcurrentHashMap<V>, meter: &MemoryMeter)",
    ),
    (
        "public opaque struct CancelState {",
        "public opaque nocopy struct CancelState {",
    ),
    (
        "cancel_fire(source: &CancelSource) -> result: unit writes(source) waits",
        "cancel_fire(source: &CancelSource) -> result: unit reads(source) waits",
    ),
];

/// The text of each of [`RECORDS`], in their order, as the draft states it.
static DRAFT_TEXTS: std::sync::LazyLock<Vec<String>> = std::sync::LazyLock::new(|| {
    RECORDS
        .iter()
        .map(|(_, text)| {
            DRAFT_PARTS
                .iter()
                .fold((*text).to_owned(), |text, (active, draft)| text.replace(active, draft))
        })
        .collect()
});

/// The records of [`RECORDS`] as `rule_set` states them.
fn records_under(rule_set: crate::RuleSet) -> impl Iterator<Item = (&'static str, &'static str)> {
    RECORDS
        .iter()
        .enumerate()
        .filter(move |(_, (path, _))| {
            record_module(path).is_none_or(|(module, _)| offers(&module.join("::"), rule_set))
        })
        .map(move |(index, (path, text))| match rule_set {
            crate::RuleSet::Active => (*path, *text),
            crate::RuleSet::Draft => (*path, DRAFT_TEXTS[index].as_str()),
        })
}

/// Whether the library under `rule_set` has the module at `path`. The draft
/// states no snapshot export, so its library has no `std::snapshot` [PRE-2].
fn offers(path: &str, rule_set: crate::RuleSet) -> bool {
    rule_set == crate::RuleSet::Active || path != "snapshot"
}

/// Each of [`RECORDS`] as the draft states it, by its path below the library's
/// own root, where the library's own graph [`GRAPH`] places it.
#[cfg(test)]
pub(crate) fn draft_records() -> impl Iterator<Item = (&'static str, &'static str)> {
    records_under(crate::RuleSet::Draft).map(|(path, text)| (path.trim_start_matches("std/"), text))
}

/// The symbol of the build's definition of the host function whose symbol
/// base is `base`. The draft's `release_map_reserve` receives a reference to
/// the map and the active one a reference to a handle, so each has a
/// definition of its own.
pub(crate) fn host_symbol(base: String, rule_set: crate::RuleSet) -> String {
    if rule_set == crate::RuleSet::Draft && base == "std.process.release_map_reserve" {
        MAP_RESERVE_RELEASE.to_owned()
    } else {
        base
    }
}

/// The symbol base of `release_map_reserve` over the map itself.
pub(crate) const MAP_RESERVE_RELEASE: &str = "std.process.release_map_reserve.map";

/// The standard library's modules in the order its graph registers them,
/// each with its path and its dependencies' paths [MOD-1]. The graph record
/// is the library's own statement of them, and a test holds this table to
/// what forming that record gives.
pub(crate) const MODULES: &[(&str, &[&str])] = &[
    ("time", &[]),
    ("io", &["time"]),
    ("text", &[]),
    ("fs", &["io", "text"]),
    ("net", &["io", "time"]),
    ("process", &["io", "text", "fs", "time"]),
    ("snapshot", &["time"]),
    ("collections::vector", &[]),
    ("collections::deque", &[]),
    ("collections::slab", &[]),
    ("collections::hash_map", &[]),
    ("collections::priority_queue", &[]),
    ("collections::ordered_map", &[]),
];

/// The standard library's modules under `rule_set` as registered modules: its
/// graph's rows in order, `offset` places after the modules that precede them
/// [MOD-10].
pub(crate) fn modules(offset: usize, rule_set: crate::RuleSet) -> Vec<crate::ModuleRecord> {
    let path = |text: &str| -> Vec<String> { text.split("::").map(str::to_owned).collect() };
    let rows: Vec<_> = MODULES
        .iter()
        .filter(|(module, _)| offers(module, rule_set))
        .collect();
    rows.iter()
        .map(|(module, dependencies)| {
            crate::ModuleRecord::in_package(
                crate::Package::Standard,
                path(module),
                dependencies
                    .iter()
                    .filter_map(|dependency| rows.iter().position(|(other, _)| other == dependency))
                    .filter_map(|index| crate::ModuleId::from_index(offset + index))
                    .collect(),
            )
        })
        .collect()
}

/// The standard library paths a source bundle's records write, each as the
/// components after `std`: every `std` word that starts a `::` path, read
/// from the bytes before any stage runs. A `std` inside a string or a
/// longer word also counts, which can only select a module the bundle does
/// not use [PROG-2, MOD-10].
fn written_paths(inputs: &[crate::SourceInput<'_>]) -> Vec<Vec<String>> {
    let word = |byte: u8| byte.is_ascii_alphanumeric() || byte == b'_';
    let mut paths = Vec::new();
    for input in inputs {
        let bytes = input.bytes();
        let mut at = 0;
        while let Some(found) = bytes[at..].windows(5).position(|window| window == b"std::") {
            let start = at + found;
            at = start + 3;
            if start > 0 && word(bytes[start - 1]) {
                continue;
            }
            let mut components = Vec::new();
            let mut cursor = start + 3;
            while bytes[cursor..].starts_with(b"::") {
                let begin = cursor + 2;
                let end = bytes[begin..]
                    .iter()
                    .position(|byte| !word(*byte))
                    .map_or(bytes.len(), |length| begin + length);
                if end == begin {
                    break;
                }
                components.push(String::from_utf8_lossy(&bytes[begin..end]).into_owned());
                cursor = end;
            }
            if !components.is_empty() {
                paths.push(components);
            }
        }
    }
    paths
}

/// A source bundle whose records name standard library modules: the root
/// module, which may name every library module [PROG-2], followed by the
/// library's modules, and the bundle's records followed by those of the
/// library modules it names and their dependencies [MOD-10]. A bundle that
/// names none has no library part.
pub(crate) fn bundle_part<'input>(
    inputs: &[crate::SourceInput<'input>],
    rule_set: crate::RuleSet,
) -> Option<(Vec<crate::SourceInput<'input>>, Vec<crate::ModuleRecord>)> {
    let written = written_paths(inputs);
    if written.is_empty() {
        return None;
    }
    let library = modules(1, rule_set);
    let mut modules = vec![crate::ModuleRecord::new(
        Vec::new(),
        (1..=library.len())
            .filter_map(crate::ModuleId::from_index)
            .collect(),
    )];
    modules.extend(library);
    let mut selected: Vec<crate::ModuleId> = Vec::new();
    for path in &written {
        let longest = (1..=path.len()).rev().find_map(|length| {
            modules
                .iter()
                .position(|module| module.is_at(crate::Package::Standard, &path[..length]))
                .and_then(crate::ModuleId::from_index)
        });
        let mut pending: Vec<crate::ModuleId> = longest.into_iter().collect();
        while let Some(module) = pending.pop() {
            if selected.contains(&module) {
                continue;
            }
            selected.push(module);
            if let Some(record) = modules.get(module.index()) {
                pending.extend(record.dependencies().iter().copied());
            }
        }
    }
    let mut all = inputs.to_vec();
    all.extend(records(&modules, |module| selected.contains(&module), rule_set));
    Some((all, modules))
}

/// The records the compiler carries under `rule_set` for the standard library
/// modules of `modules` that `selected` admits, placed in their modules [MOD-10].
pub(crate) fn records(
    modules: &[crate::ModuleRecord],
    selected: impl Fn(crate::ModuleId) -> bool,
    rule_set: crate::RuleSet,
) -> Vec<crate::SourceInput<'static>> {
    records_under(rule_set)
        .filter_map(|(logical, text)| {
            let (path, role) = record_module(logical)?;
            let module = modules
                .iter()
                .position(|module| module.is_at(crate::Package::Standard, &path))
                .and_then(crate::ModuleId::from_index)?;
            selected(module)
                .then(|| crate::SourceInput::new(logical, text.as_bytes()).in_module(module, role))
        })
        .collect()
}

/// The host modules [PRE-2], by their paths below the standard library: the
/// modules whose functions have no Whitefoot definition, the build supplying
/// each from the runtime units.
pub(crate) const HOST_MODULES: &[&str] = &[
    "time", "io", "text", "fs", "net", "process", "snapshot",
];

/// Reports whether a standard library module at `path` is a host module.
pub(crate) fn is_host_module(path: &[String]) -> bool {
    matches!(path, [single] if HOST_MODULES.contains(&single.as_str()))
}

/// The self-changing host handles [PRE-2], each as its host module's path
/// below the standard library and its name: through each, a host function
/// observes a value the host changes with no write by the program, so an
/// atomic statement's guard reads none of them [SHARE-2].
pub(crate) const SELF_CHANGING_HOST_HANDLES: &[(&str, &str)] = &[
    ("time", "Clock"),
    ("time", "WallClock"),
    ("process", "MemoryMeter"),
    ("io", "HandleFactory"),
];

/// Reports whether the declaration `name` of the host module at `path` is a
/// self-changing host handle [PRE-2].
pub(crate) fn is_self_changing_host_handle(path: &[String], name: &str) -> bool {
    matches!(path, [single] if SELF_CHANGING_HOST_HANDLES
        .iter()
        .any(|(module, handle)| single == module && name == *handle))
}

/// The standard library module a record belongs to and its role: the
/// module's path below the library's root and whether the record is its
/// interface [MOD-2].
pub(crate) fn record_module(logical: &str) -> Option<(Vec<String>, crate::SourceRole)> {
    let (directory, file) = logical.strip_prefix("std/")?.rsplit_once('/')?;
    let role = if file == crate::INTERFACE_FILE_NAME {
        crate::SourceRole::Interface
    } else {
        crate::SourceRole::Implementation
    };
    Some((directory.split('/').map(str::to_owned).collect(), role))
}

#[cfg(test)]
mod tests {
    use super::{GRAPH, HOST_MODULES, RECORDS, SELF_CHANGING_HOST_HANDLES};

    /// Selecting the snapshot interface also selects time's ordinary owners,
    /// without pulling unrelated host modules into the source bundle.
    #[test]
    fn snapshot_selects_its_declared_time_dependency() {
        let inputs = [crate::SourceInput::new(
            "witness.wf",
            b"alias SnapshotJob = std::snapshot::Job;\n",
        )];
        let (records, modules) = super::bundle_part(&inputs, crate::RuleSet::Active).expect("a library selection");
        assert_eq!(
            records
                .iter()
                .map(crate::SourceInput::display_path)
                .collect::<Vec<_>>(),
            [
                "witness.wf",
                "std/time/module.wfm",
                "std/snapshot/module.wfm"
            ]
        );
        let snapshot = modules
            .iter()
            .find(|module| module.is_at(crate::Package::Standard, &["snapshot".to_owned()]))
            .expect("the snapshot module is registered");
        assert_eq!(snapshot.dependencies().len(), 1);
        let time = &modules[snapshot.dependencies()[0].index()];
        assert!(time.is_at(crate::Package::Standard, &["time".to_owned()]));
    }

    /// [PRE-2] Every host module's interface record passes the ordinary
    /// checks: its signatures name source types, each function writes its
    /// effect row, and its contracts are admitted. A conformance case checks
    /// a host record only when it names that module, so a host module or
    /// record that no case names yet would otherwise be judged by nothing.
    /// The witness names one declaration of each module of [`HOST_MODULES`],
    /// so a module added there is checked here before any case names it.
    #[test]
    fn every_host_module_record_passes_the_ordinary_checks() {
        let mut aliases = Vec::new();
        for module in HOST_MODULES {
            let path = format!("std/{module}/module.wfm");
            let (_, text) = RECORDS
                .iter()
                .find(|(record, _)| *record == path)
                .expect("every host module is carried");
            let name = text
                .lines()
                .filter_map(|line| line.strip_prefix("public "))
                .find_map(|declaration| {
                    let mut words = declaration.split_whitespace();
                    words.find(|word| matches!(*word, "struct" | "enum" | "fn"))?;
                    let word = words.next()?;
                    let end = word
                        .find(|character: char| {
                            !(character.is_ascii_alphanumeric() || character == '_')
                        })
                        .unwrap_or(word.len());
                    Some(word[..end].to_owned())
                })
                .unwrap_or_else(|| panic!("{path} declares a public struct, enum or function"));
            aliases.push(format!("alias {name} = std::{module}::{name};\n"));
        }
        aliases.sort();
        let count = aliases.len();
        aliases.dedup_by(|later, earlier| later.split(' ').nth(1) == earlier.split(' ').nth(1));
        assert_eq!(aliases.len(), count, "each module's first declaration has its own name");
        let source = format!(
            "{}\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n",
            aliases.concat()
        );
        let inputs = [crate::SourceInput::new("host-modules.wf", source.as_bytes())];
        let (records, _) = super::bundle_part(&inputs, crate::RuleSet::Active).expect("a library selection");
        for module in HOST_MODULES {
            let path = format!("std/{module}/module.wfm");
            assert!(
                records.iter().any(|record| record.display_path() == path),
                "the witness selects {path}"
            );
        }
        if let Err(failure) = crate::check(&inputs, crate::CompilerLimits::default()) {
            panic!("the host module records are refused:\n{failure}\nwitness:\n{source}");
        }
    }

    fn library_root() -> std::path::PathBuf {
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../lib/std")
    }

    /// `ordinary_values.h` names `IoError`'s tags in the order the `io`
    /// record declares its variants, the order that numbers them [PRE-2]:
    /// the C side reads and writes tags by these names, so a variant added,
    /// removed or moved in one list and not the other would give a host
    /// failure another variant's name.
    #[test]
    fn the_runtime_names_every_io_error_tag_in_the_record_order() {
        let record = RECORDS
            .iter()
            .find(|(path, _)| *path == "std/io/module.wfm")
            .expect("the io record is carried")
            .1;
        let start = record
            .find("public enum IoError {")
            .expect("the io record declares IoError");
        let end = start
            + record[start..]
                .find("\n}")
                .expect("the IoError declaration closes");
        let variants = record[start..end]
            .lines()
            .skip(1)
            .filter_map(|line| line.trim().split('(').next())
            .filter(|name| !name.is_empty())
            .map(|name| {
                let mut tag = String::from("WF_IO_");
                for (index, character) in name.chars().enumerate() {
                    if index > 0 && character.is_ascii_uppercase() {
                        tag.push('_');
                    }
                    tag.push(character.to_ascii_uppercase());
                }
                tag
            })
            .collect::<Vec<_>>();
        let header = include_str!("backend/ordinary_values.h");
        let start = header
            .find("enum wf_io_error_tag {")
            .expect("the runtime header declares the tag enum");
        let end = start + header[start..].find('}').expect("the tag enum closes");
        let tags = header[start..end]
            .lines()
            .skip(1)
            .map(|line| line.trim().trim_end_matches(','))
            .filter(|tag| !tag.is_empty())
            .map(str::to_owned)
            .collect::<Vec<_>>();
        assert_eq!(variants.len(), 30, "IoError's variant count");
        assert_eq!(tags, variants);
    }

    /// Every record of the library's directory is carried, and nothing else,
    /// so adding a module without listing it here cannot go unnoticed. A
    /// record is a `.wf`, `module.wfm` or `modules.wfg` file [MOD-2]; the
    /// library's documentation beside them is not one.
    #[test]
    fn the_carried_records_are_exactly_the_library_directory() {
        fn walk(root: &std::path::Path, directory: &std::path::Path, found: &mut Vec<String>) {
            for entry in std::fs::read_dir(directory).expect("the library directory reads") {
                let path = entry.expect("a directory entry reads").path();
                if path.is_dir() {
                    walk(root, &path, found);
                } else if path.extension().is_some_and(|extension| {
                    ["wf", "wfm", "wfg"].iter().any(|kind| extension == *kind)
                }) {
                    found.push(
                        path.strip_prefix(root)
                            .expect("below the root")
                            .to_string_lossy()
                            .replace('\\', "/"),
                    );
                }
            }
        }
        let root = library_root();
        let mut found = Vec::new();
        walk(&root, &root, &mut found);
        found.sort();
        let mut carried: Vec<String> = RECORDS
            .iter()
            .map(|(path, _)| {
                path.strip_prefix("std/")
                    .expect("a library path")
                    .to_owned()
            })
            .chain(std::iter::once("modules.wfg".to_owned()))
            .collect();
        carried.sort();
        assert_eq!(found, carried);
        for (path, text) in RECORDS {
            let relative = path.strip_prefix("std/").expect("a library path");
            let on_disk = std::fs::read_to_string(root.join(relative)).expect("the record reads");
            assert_eq!(&on_disk, text, "{path} is carried byte for byte");
        }
        assert_eq!(
            std::fs::read_to_string(root.join("modules.wfg")).expect("the graph reads"),
            GRAPH
        );
    }

    /// [PRE-2] the host modules' graph rows are rows of the library's graph,
    /// and their interface records are the specification's text byte for
    /// byte.
    #[test]
    fn the_host_modules_are_the_specification_text() {
        let spec = crate::spec::ACTIVE_KERNEL_SPEC_TEXT;
        let section = spec
            .split("\n[PRE-2] ")
            .nth(1)
            .expect("the specification states PRE-2");
        let fences: Vec<&str> = section.split("```\n").skip(1).step_by(2).collect();
        let rows = fences.first().expect("PRE-2 states the graph rows");
        for row in rows.lines() {
            assert!(
                GRAPH.lines().any(|line| line == row),
                "{row} is a graph row"
            );
        }
        for module in HOST_MODULES {
            let path = format!("{module}/module.wfm");
            let (_, text) = RECORDS
                .iter()
                .find(|(record, _)| record.strip_prefix("std/") == Some(path.as_str()))
                .expect("every host module is carried");
            let marker = format!("`std::{module}`, the record `{path}`:\n\n```\n");
            let stated = spec
                .split(&marker)
                .nth(1)
                .and_then(|rest| rest.split("```\n").next())
                .expect("PRE-2 states every host module's record");
            assert_eq!(stated, *text, "{path} is the PRE-2 text");
        }
    }

    /// [PRE-2] Under the draft's rules the record of each host module the
    /// draft's appendix B states is that text, no other record changes, and
    /// the appendix states every host module there is: `std::snapshot`, which
    /// it leaves out, is none.
    #[test]
    fn the_host_modules_are_the_drafts_text_under_its_rules() {
        let appendix = include_str!("../../spec/next/kernel-appendix.md");
        let mut hosts = Vec::new();
        for (path, draft) in super::records_under(crate::RuleSet::Draft) {
            let (_, active) = RECORDS
                .iter()
                .find(|(record, _)| *record == path)
                .expect("the draft's library is the active one's modules");
            let stated = path
                .strip_prefix("std/")
                .and_then(|record| appendix.split(&format!(", the record `{record}`:\n\n```\n")).nth(1))
                .and_then(|rest| rest.split("```\n").next());
            if let Some(stated) = stated {
                assert_eq!(draft, stated, "{path} is the draft's text");
                hosts.push(
                    super::record_module(path)
                        .expect("a library path")
                        .0
                        .join("::"),
                );
            } else {
                assert_eq!(draft, *active, "{path} has one text");
            }
        }
        let rows = appendix.matches(", the record `").count();
        assert_eq!(
            hosts.len(),
            rows,
            "each record the appendix states is carried"
        );
        let modules = super::modules(0, crate::RuleSet::Draft);
        let registered: Vec<&str> = HOST_MODULES
            .iter()
            .copied()
            .filter(|host| {
                modules
                    .iter()
                    .any(|module| module.is_at(crate::Package::Standard, &[(*host).to_owned()]))
            })
            .collect();
        assert_eq!(registered, hosts);
        assert!(!hosts.contains(&"snapshot".to_owned()));
    }

    /// [PRE-2, MOD-13] a program naming `std::snapshot` is accepted by the
    /// active rules and refused at the path it writes by the draft's, whose
    /// library has no such module.
    #[test]
    fn a_draft_program_names_no_snapshot_module() {
        let source = b"alias SnapshotJob = std::snapshot::Job;\n\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";
        let inputs = [crate::SourceInput::new("snapshot.wf", source)];
        if let Err(failure) = crate::check(&inputs, crate::CompilerLimits::default()) {
            panic!("the active rules accept the program:\n{failure}");
        }
        let failure = crate::driver::check_under(
            &inputs,
            crate::CompilerLimits::default(),
            crate::RuleSet::Draft,
        )
        .expect_err("the draft's library has no std::snapshot")
        .to_string();
        assert!(failure.contains("snapshot.wf:1:"), "{failure}");
        assert!(failure.contains("std::snapshot"), "{failure}");
    }

    /// [PRE-2] the checker's self-changing host handles are exactly the rows
    /// of the specification's table, and each is a fieldless opaque struct
    /// its host module's record declares, so a row added to one list and not
    /// the other, or a misspelled handle that would match nothing, fails.
    #[test]
    fn the_self_changing_host_handles_are_the_specification_table() {
        let spec = crate::spec::ACTIVE_KERNEL_SPEC_TEXT;
        let table = spec
            .split("| Self-changing host handle |")
            .nth(1)
            .expect("PRE-2 states the self-changing host handles");
        let stated: Vec<(String, String)> = table
            .lines()
            .skip(2)
            .take_while(|line| line.starts_with('|'))
            .map(|line| {
                let cell = line.split('|').nth(1).expect("a table cell").trim();
                let path = cell
                    .strip_prefix("`std::")
                    .and_then(|rest| rest.strip_suffix('`'))
                    .expect("a handle cell names `std::module::Name`");
                let (module, name) = path.split_once("::").expect("module and name");
                (module.to_owned(), name.to_owned())
            })
            .collect();
        let carried: Vec<(String, String)> = SELF_CHANGING_HOST_HANDLES
            .iter()
            .map(|(module, name)| ((*module).to_owned(), (*name).to_owned()))
            .collect();
        assert_eq!(stated, carried);
        for (module, name) in SELF_CHANGING_HOST_HANDLES {
            assert!(HOST_MODULES.contains(module), "{module} is a host module");
            let path = format!("std/{module}/module.wfm");
            let (_, text) = RECORDS
                .iter()
                .find(|(record, _)| *record == path)
                .expect("every host module is carried");
            assert!(
                text.contains(&format!("public opaque nocopy struct {name} {{\n}}\n")),
                "{path} declares {name} as a fieldless opaque struct"
            );
        }
    }
}
