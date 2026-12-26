//! The typed reading of `tests/conformance/manifest.jsonl`.
//!
//! The corpus owns its own schema; this module only restates it in Rust types
//! so the adapter can act on it. It deliberately re-derives nothing: an
//! unreadable line, an unknown expectation kind, or an unknown `arrange` key
//! is an error here rather than a skipped case, because a corpus entry the
//! adapter cannot act on must not silently disappear from the run.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::Duration;

use super::json::{self, Value};

/// The verdict space the corpus fixes:
/// `accept | reject(diagnostics, each with rule and position) | run(exit) | unsupported`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Verdict {
    /// The unit reached complete target-independent source acceptance.
    Accept,
    /// The unit's reported source rejections in order, each with its rule
    /// (absent for an uncited stop) and exact source coordinate.
    Reject(Vec<RejectedDiagnostic>),
    /// The program ran to completion with this command status.
    Run(i32),
    /// A compiler or backend capability limit, distinct from source rejection.
    Unsupported(String),
    /// Not one of the corpus's verdicts: the compiler stopped for a reason
    /// the corpus does not model, such as an internal invariant or a resource
    /// ceiling. Kept distinct so such a stop can never be reported as a
    /// language judgment.
    Stopped(String),
}

/// The expectation one manifest line declares.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Expectation {
    /// `{"kind":"accept"}`
    Accept,
    /// `{"kind":"reject","rule":R}`
    Reject(String),
    /// `{"kind":"reject","diagnostics":[...]}` in source order.
    RejectDiagnostics(Vec<DiagnosticExpectation>),
    /// `{"kind":"run","exit":N}`
    Run(i32),
    /// `{"kind":"unsupported","why":W}`
    Unsupported,
}

impl Expectation {
    /// Whether satisfying this expectation requires running the program.
    pub const fn needs_execution(&self) -> bool {
        matches!(self, Self::Run(_))
    }

    /// The verdict-kind portion of the corpus's match rule: a rejection must
    /// cite the declared rule, a run must reach the declared
    /// status, and an `unsupported` expectation asserts the verdict kind only,
    /// never a diagnostic's wording. `Case::matches_span` adds an opted-in
    /// position assertion to this verdict check.
    pub fn matched_by(&self, verdict: &Verdict) -> bool {
        match (self, verdict) {
            (Self::Accept, Verdict::Accept) => true,
            (Self::Reject(rule), Verdict::Reject(reached)) => {
                reached.len() == 1 && reached[0].rule.as_ref() == Some(rule)
            }
            (Self::RejectDiagnostics(expected), Verdict::Reject(reached)) => {
                expected.len() == reached.len()
                    && expected.iter().zip(reached).all(|(expected, reached)| {
                        reached.rule.as_ref() == Some(&expected.rule)
                            && reached.coordinate == Some(expected.coordinate)
                            && expected.expected.as_ref().is_none_or(|terminals| {
                                reached.expected.as_ref() == Some(terminals)
                            })
                    })
            }
            (Self::Run(exit), Verdict::Run(reached)) => exit == reached,
            (Self::Unsupported, Verdict::Unsupported(_)) => true,
            _ => false,
        }
    }
}

/// The exact DIAG-1 source coordinate, independent of a compiler's tree.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DiagnosticCoordinate {
    /// Bundle-order source identity.
    pub source_ordinal: u64,
    /// Inclusive source-local byte offset.
    pub byte_start: u64,
    /// Exclusive source-local byte offset.
    pub byte_end: u64,
}

/// One reported source rejection, with no attribution invented by the adapter.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RejectedDiagnostic {
    /// The reported numbered rule, absent for an uncited stop.
    pub rule: Option<String>,
    /// The exact coordinate, absent for a bundle-root rejection.
    pub coordinate: Option<DiagnosticCoordinate>,
    /// The reported grammar predicates, when a grammar failure carries them.
    pub expected: Option<Vec<String>>,
}

/// One declared rejection; an absent expected set leaves its payload unchecked.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DiagnosticExpectation {
    /// The rule the specification selects.
    pub rule: String,
    /// The exact location the specification selects.
    pub coordinate: DiagnosticCoordinate,
    /// Optional exact expected-terminal evidence.
    pub expected: Option<Vec<String>>,
}

/// A checked half-open byte interval in a case's single source record.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Span {
    /// First byte of the interval.
    pub start: u64,
    /// First byte after the interval.
    pub end: u64,
}

impl Span {
    /// Read the same closed span object the Python manifest validator accepts.
    pub fn read(value: &Value) -> Result<Self, String> {
        let Value::Object(fields) = value else {
            return Err("span must be an object".to_owned());
        };
        if fields.len() != 2 || !fields.contains_key("start") || !fields.contains_key("end") {
            return Err("span fields must be exactly start and end".to_owned());
        }
        let start = value
            .get("start")
            .and_then(Value::integer)
            .ok_or("span start must be an integer")?;
        let end = value
            .get("end")
            .and_then(Value::integer)
            .ok_or("span end must be an integer")?;
        if start > end {
            return Err("span start must not exceed end".to_owned());
        }
        Ok(Self { start, end })
    }
}

/// One arranged byte string: exact bytes, or bytes that follow the absolute
/// path of the invocation's initial directory and a `/`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ArrangedBytes {
    /// `"<hex>"`: these bytes.
    Exact(Vec<u8>),
    /// `{"initial":"<hex>"}`: the initial directory's absolute path, `/`,
    /// then these bytes.
    BelowInitial(Vec<u8>),
}

impl ArrangedBytes {
    /// The bytes this string denotes for an invocation whose initial
    /// directory is `initial`.
    pub fn resolve(&self, initial: &Path) -> Vec<u8> {
        match self {
            Self::Exact(bytes) => bytes.clone(),
            Self::BelowInitial(suffix) => {
                let mut bytes = initial.as_os_str().as_encoded_bytes().to_vec();
                bytes.push(b'/');
                bytes.extend_from_slice(suffix);
                bytes
            }
        }
    }

    /// The bytes themselves, when they do not depend on the invocation.
    #[cfg_attr(unix, allow(dead_code))]
    pub fn exact(&self) -> Option<&[u8]> {
        match self {
            Self::Exact(bytes) => Some(bytes),
            Self::BelowInitial(_) => None,
        }
    }
}

/// What one fixture places at its path.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FixtureContent {
    /// A regular file with these contents.
    File(ArrangedBytes),
    /// A directory.
    Directory,
    /// A symbolic link whose target is these exact bytes.
    Link(Vec<u8>),
}

/// One fixture object placed under the invocation's initial directory.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Fixture {
    /// The path's exact bytes, relative to the initial directory.
    pub path: Vec<u8>,
    /// What the fixture places there.
    pub content: FixtureContent,
}

/// The invocation one `run` case needs.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Arrangement {
    /// The complete native argument vector, position 0 included.
    pub argv: Option<Vec<ArrangedBytes>>,
    /// The standard input body; absent means an empty standard input.
    pub stdin: Option<Vec<u8>>,
    /// Fixtures created under the initial directory before the invocation.
    pub files: Vec<Fixture>,
    /// Opaque sink labels for the redirected streams.
    pub redirect: BTreeMap<String, String>,
}

/// One corpus case.
#[derive(Clone, Debug)]
pub struct Case {
    /// The case id, which also names its `.wf` source.
    pub id: String,
    /// The verdict the specification requires.
    pub expect: Expectation,
    /// Optional position assertion, in this case's single `.wf` source.
    pub span: Option<Span>,
    /// The prose the manifest line carries, when it carries any. It is
    /// context for a report and never selects a path.
    pub reason: Option<String>,
    /// The invocation arrangement, present only on an executed case.
    pub arrange: Option<Arrangement>,
}

impl Case {
    /// A rule-only case leaves the position unconstrained. An opted-in case
    /// requires its single rejection to carry the span in its one source
    /// (bundle ordinal 0).
    pub fn matches_span(&self, verdict: &Verdict) -> bool {
        self.span.is_none_or(|expected| {
            matches!(verdict, Verdict::Reject(reached)
                if reached.len() == 1
                    && reached[0].coordinate == Some(DiagnosticCoordinate {
                        source_ordinal: 0,
                        byte_start: expected.start,
                        byte_end: expected.end,
                    }))
        })
    }

    /// Reads this case's canonical source bytes.
    pub fn source(&self) -> Vec<u8> {
        let path = cases_directory().join(format!("{}.wf", self.id));
        std::fs::read(&path)
            .unwrap_or_else(|error| panic!("cannot read case source {}: {error}", path.display()))
    }

    /// The logical path the compiler sees, which is the case's own file name.
    pub fn logical_path(&self) -> String {
        format!("{}.wf", self.id)
    }

    /// The package root of a module-form case: the case's own directory,
    /// which holds its `modules.wfg` and one directory per module [MOD-2].
    /// `None` for an ordinary one-record case.
    pub fn module_root(&self) -> Option<PathBuf> {
        let root = cases_directory().join(&self.id);
        root.join("modules.wfg").is_file().then_some(root)
    }
}

/// The conformance corpus directory, reached from the compiler package.
pub fn corpus_directory() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("compiler package must live directly under the repository root")
        .join("tests")
        .join("conformance")
}

fn cases_directory() -> PathBuf {
    corpus_directory().join("cases")
}

/// Reads every case line of the manifest.
///
/// Coverage annotations live in `annotations.jsonl`, so every row read here is a
/// case with a verdict to check; a row without an id is refused, not skipped.
pub fn load() -> Vec<Case> {
    let path = corpus_directory().join("manifest.jsonl");
    let text = std::fs::read_to_string(&path)
        .unwrap_or_else(|error| panic!("cannot read {}: {error}", path.display()));
    parse_manifest(&text)
}

fn parse_manifest(text: &str) -> Vec<Case> {
    let mut cases = Vec::new();
    for (number, line) in text.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let value = json::parse(line)
            .unwrap_or_else(|error| panic!("manifest line {}: {error}", number + 1));
        if value.get("id").is_none() {
            panic!(
                "manifest line {}: a row without an id is a coverage annotation, which belongs in annotations.jsonl",
                number + 1
            );
        }
        cases.push(
            case(&value).unwrap_or_else(|error| panic!("manifest line {}: {error}", number + 1)),
        );
    }
    cases
}

/// The environment variable that divides one pass over the corpus among
/// several processes.
const SHARD_VARIABLE: &str = "WHITEFOOT_CONFORMANCE_SHARD";

/// The part of `items` this process takes: all of them by default, or with
/// `WHITEFOOT_CONFORMANCE_SHARD=INDEX/COUNT` every COUNT-th item from the
/// INDEX-th, counting from 1, so that COUNT processes together take each item
/// once. The Linux gate uses it for the conformance walk, the draft verdict
/// ledger and the receipt path coverage test. The sanitizer workflow uses it
/// for its conformance walk (compiler/sanitized-builds).
pub fn shard<T>(items: impl IntoIterator<Item = T>) -> Vec<T> {
    let selection = std::env::var(SHARD_VARIABLE).ok();
    shard_with_selection(items, selection.as_deref())
}

/// The line that says a case or entry asked for by name has its verdict, as
/// libtest says a test's: `test <name> ... <word>`, ending in the seconds the
/// work took, ` <1.234s>` to the millisecond, where it did some. A name whose
/// work was not done (a removed ledger entry runs nothing) has no seconds, so
/// that a missing time is never read as zero. `.github/junit.py` reads the
/// seconds as the test's time.
pub fn result_line(name: &str, word: &str, took: Option<Duration>) -> String {
    match took {
        Some(took) => format!("test {name} ... {word} <{:.3}s>", took.as_secs_f64()),
        None => format!("test {name} ... {word}"),
    }
}

fn shard_with_selection<T>(items: impl IntoIterator<Item = T>, selection: Option<&str>) -> Vec<T> {
    let Some(selection) = selection else {
        return items.into_iter().collect();
    };
    let (index, count) = selection
        .split_once('/')
        .and_then(|(index, count)| Some((index.parse().ok()?, count.parse().ok()?)))
        .filter(|&(index, count): &(usize, usize)| (1..=count).contains(&index))
        .unwrap_or_else(|| {
            panic!("{SHARD_VARIABLE} names INDEX/COUNT with 1 <= INDEX <= COUNT, not {selection:?}")
        });
    items.into_iter().skip(index - 1).step_by(count).collect()
}

fn case(value: &Value) -> Result<Case, String> {
    let id = value
        .get("id")
        .and_then(Value::string)
        .ok_or("id must be a string")?
        .to_owned();
    let expect = expectation(value.get("expect").ok_or("missing expect")?)?;
    let span = value
        .get("expect")
        .and_then(|expect| expect.get("span"))
        .map(Span::read)
        .transpose()?;
    if let Some(span) = span {
        if !matches!(expect, Expectation::Reject(_)) {
            return Err("only a reject expectation may carry a span".to_owned());
        }
        let directory = cases_directory();
        if directory.join(&id).join("modules.wfg").is_file() {
            return Err("span requires a single .wf source".to_owned());
        }
        let source = std::fs::read(directory.join(format!("{id}.wf")))
            .map_err(|error| format!("cannot read span source: {error}"))?;
        if span.end > u64::try_from(source.len()).map_err(|error| error.to_string())? {
            return Err("span exceeds source byte length".to_owned());
        }
    }
    // `runnable` is the only status a manifest line may carry, and it is the
    // default when the line omits the key. The readiness axis is gone: a case
    // whose declared verdict the toolchain does not reach is a defect, not a
    // status. Any other value is a manifest error, exactly as
    // `tests/conformance/runner.py` reports it.
    match value.get("status").and_then(Value::string) {
        None | Some("runnable") => {}
        Some(other) => return Err(format!("{id}: invalid status {other:?}")),
    }
    let reason = value
        .get("reason")
        .and_then(Value::string)
        .map(ToOwned::to_owned);
    let arrange = value.get("arrange").map(arrangement).transpose()?;
    Ok(Case {
        id,
        expect,
        span,
        reason,
        arrange,
    })
}

/// Reads one EXPECT of the manifest's grammar, which the verdict ledger's
/// targets also use (`spec/next/README.md`).
pub fn expectation(value: &Value) -> Result<Expectation, String> {
    match value.get("kind").and_then(Value::string) {
        Some("accept") => Ok(Expectation::Accept),
        Some("reject") if value.get("diagnostics").is_some() => {
            let Value::Object(fields) = value else {
                return Err("reject expectation must be an object".to_owned());
            };
            if fields.len() != 2 {
                return Err("reject expectation needs exactly one of rule, diagnostics".to_owned());
            }
            let diagnostics = value
                .get("diagnostics")
                .and_then(Value::array)
                .filter(|diagnostics| !diagnostics.is_empty())
                .ok_or("reject diagnostics must be a nonempty array")?
                .iter()
                .map(diagnostic_expectation)
                .collect::<Result<Vec<_>, _>>()?;
            if diagnostics.windows(2).any(|pair| {
                (pair[0].coordinate.source_ordinal, pair[0].coordinate.byte_start)
                    > (pair[1].coordinate.source_ordinal, pair[1].coordinate.byte_start)
            }) {
                return Err("diagnostics must be in source ordinal and byte order".to_owned());
            }
            Ok(Expectation::RejectDiagnostics(diagnostics))
        }
        Some("reject") => value
            .get("rule")
            .and_then(Value::string)
            .map(|rule| Expectation::Reject(rule.to_owned()))
            .ok_or_else(|| "reject expectation needs a rule".to_owned()),
        Some("run") => value
            .get("exit")
            .and_then(Value::integer)
            .and_then(|exit| i32::try_from(exit).ok())
            .map(Expectation::Run)
            .ok_or_else(|| "run expectation needs an integer exit".to_owned()),
        Some("unsupported") => Ok(Expectation::Unsupported),
        other => Err(format!("invalid expectation kind {other:?}")),
    }
}

fn diagnostic_expectation(value: &Value) -> Result<DiagnosticExpectation, String> {
    let Value::Object(fields) = value else {
        return Err("diagnostic must be an object".to_owned());
    };
    if fields.keys().any(|field| {
        !matches!(field.as_str(), "rule" | "source_ordinal" | "byte_start" | "byte_end" | "expected")
    }) {
        return Err("diagnostic contains an unknown field".to_owned());
    }
    let integer = |field| {
        value
            .get(field)
            .and_then(Value::integer)
            .ok_or_else(|| format!("diagnostic {field} must be a nonnegative integer"))
    };
    let coordinate = DiagnosticCoordinate {
        source_ordinal: integer("source_ordinal")?,
        byte_start: integer("byte_start")?,
        byte_end: integer("byte_end")?,
    };
    if coordinate.byte_start > coordinate.byte_end {
        return Err("diagnostic byte_start must not exceed byte_end".to_owned());
    }
    let rule = value
        .get("rule")
        .and_then(Value::string)
        .ok_or("diagnostic needs a rule")?
        .to_owned();
    let expected = value
        .get("expected")
        .map(|terminals| {
            terminals
                .array()
                .filter(|terminals| !terminals.is_empty())
                .ok_or("diagnostic expected must be a nonempty array")?
                .iter()
                .map(|terminal| {
                    terminal
                        .string()
                        .map(ToOwned::to_owned)
                        .ok_or_else(|| "diagnostic expected terminal must be a string".to_owned())
                })
                .collect::<Result<Vec<_>, _>>()
        })
        .transpose()?;
    if expected.as_ref().is_some_and(|terminals| {
        terminals.iter().enumerate().any(|(position, terminal)| {
            terminal.is_empty() || terminals[..position].contains(terminal)
        })
    }) {
        return Err("diagnostic expected must contain distinct nonempty terminal labels".to_owned());
    }
    Ok(DiagnosticExpectation {
        rule,
        coordinate,
        expected,
    })
}

#[test]
fn diagnostic_expectations_detect_omissions_reordering_and_changed_payloads() {
    let value = json::parse(
        r#"{"kind":"reject","diagnostics":[{"rule":"GRAM-3","source_ordinal":0,"byte_start":10,"byte_end":11,"expected":["pure","reads","writes"]},{"rule":"FORM-1","source_ordinal":0,"byte_start":30,"byte_end":31}]}"#,
    )
    .expect("diagnostic manifest row");
    let expected = expectation(&value).expect("valid diagnostic expectation");
    let Expectation::RejectDiagnostics(diagnostics) = &expected else {
        panic!("diagnostic-list expectation");
    };
    let reached = diagnostics
        .iter()
        .map(|diagnostic| RejectedDiagnostic {
            rule: Some(diagnostic.rule.clone()),
            coordinate: Some(diagnostic.coordinate),
            expected: diagnostic.expected.clone(),
        })
        .collect::<Vec<_>>();
    assert!(expected.matched_by(&Verdict::Reject(reached.clone())));
    assert!(!expected.matched_by(&Verdict::Reject(reached[..1].to_vec())));
    let mut extra = reached.clone();
    extra.push(reached[1].clone());
    assert!(!expected.matched_by(&Verdict::Reject(extra)));
    let mut reordered = reached.clone();
    reordered.reverse();
    assert!(!expected.matched_by(&Verdict::Reject(reordered)));
    let mut wrong_set = reached.clone();
    wrong_set[0]
        .expected
        .as_mut()
        .expect("expected set")
        .push(";".to_owned());
    assert!(!expected.matched_by(&Verdict::Reject(wrong_set)));
    let legacy = Expectation::Reject("GRAM-3".to_owned());
    assert!(legacy.matched_by(&Verdict::Reject(reached[..1].to_vec())));
    assert!(!legacy.matched_by(&Verdict::Reject(reached)));
}

#[test]
fn malformed_diagnostic_manifest_rows_are_rejected() {
    for text in [
        r#"{"kind":"reject","diagnostics":[]}"#,
        r#"{"kind":"reject","diagnostics":[{}]}"#,
        r#"{"kind":"reject","rule":"GRAM-3","diagnostics":[]}"#,
        r#"{"kind":"reject","diagnostics":[{"rule":"GRAM-3","source_ordinal":0,"byte_start":2,"byte_end":1}]}"#,
        r#"{"kind":"reject","diagnostics":[{"rule":"GRAM-3","source_ordinal":0,"byte_start":1,"byte_end":2,"expected":["pure","pure"]}]}"#,
        r#"{"kind":"reject","diagnostics":[{"rule":"GRAM-3","source_ordinal":0,"byte_start":1,"byte_end":2,"ignored":1}]}"#,
        r#"{"kind":"reject","diagnostics":[{"rule":"GRAM-3","source_ordinal":0,"byte_start":3,"byte_end":4},{"rule":"FORM-1","source_ordinal":0,"byte_start":1,"byte_end":2}]}"#,
    ] {
        let value = json::parse(text).expect("structurally valid JSON");
        assert!(expectation(&value).is_err(), "admitted malformed row {text}");
    }
}

#[test]
#[should_panic(expected = "a row without an id is a coverage annotation")]
fn a_manifest_row_without_an_id_is_refused_not_skipped() {
    parse_manifest("{\"rule\":\"PROG-2\",\"covered_by\":\"a check\",\"reason\":\"a reason\"}\n");
}

fn arrangement(value: &Value) -> Result<Arrangement, String> {
    let argv = value
        .get("argv")
        .map(|argv| {
            argv.array()
                .ok_or_else(|| "argv must be an array".to_owned())?
                .iter()
                .map(arranged_bytes)
                .collect::<Result<Vec<_>, _>>()
        })
        .transpose()?;
    let stdin = value.get("stdin").map(hex_bytes).transpose()?;
    let files = value
        .get("files")
        .map(|files| {
            files
                .array()
                .ok_or_else(|| "files must be an array".to_owned())?
                .iter()
                .map(fixture)
                .collect::<Result<Vec<_>, _>>()
        })
        .transpose()?
        .unwrap_or_default();
    let mut redirect = BTreeMap::new();
    if let Some(Value::Object(streams)) = value.get("redirect") {
        for (stream, sink) in streams {
            let sink = sink
                .string()
                .ok_or_else(|| format!("redirect {stream} needs a sink name"))?;
            redirect.insert(stream.clone(), sink.to_owned());
        }
    }
    Ok(Arrangement {
        argv,
        stdin,
        files,
        redirect,
    })
}

fn fixture(value: &Value) -> Result<Fixture, String> {
    let path = hex_bytes(value.get("path").ok_or("fixture needs a path")?)?;
    let content = match (
        value.get("bytes"),
        value.get("directory"),
        value.get("link"),
    ) {
        (Some(content), None, None) => FixtureContent::File(arranged_bytes(content)?),
        (None, Some(Value::True), None) => FixtureContent::Directory,
        (None, None, Some(target)) => FixtureContent::Link(hex_bytes(target)?),
        _ => return Err("fixture needs exactly one of bytes, directory, link".to_owned()),
    };
    Ok(Fixture { path, content })
}

/// Decodes one arranged byte string: a hex string, or an object whose one
/// member `initial` holds the hex bytes that follow the initial directory.
fn arranged_bytes(value: &Value) -> Result<ArrangedBytes, String> {
    match value {
        Value::Object(members) => match (members.len(), members.get("initial")) {
            (1, Some(suffix)) => Ok(ArrangedBytes::BelowInitial(hex_bytes(suffix)?)),
            _ => Err("an arranged byte object has exactly the member initial".to_owned()),
        },
        _ => Ok(ArrangedBytes::Exact(hex_bytes(value)?)),
    }
}

/// Decodes one manifest byte string.
///
/// Every byte string in the corpus is lowercase hex so a non-UTF-8 argument
/// or path is stated exactly rather than through an encoding the reader has
/// to guess.
fn hex_bytes(value: &Value) -> Result<Vec<u8>, String> {
    let text = value.string().ok_or("byte string must be a string")?;
    if text.len() % 2 != 0 {
        return Err(format!("byte string {text:?} has an odd length"));
    }
    text.as_bytes()
        .chunks(2)
        .map(|pair| {
            let digits = std::str::from_utf8(pair).map_err(|error| error.to_string())?;
            if !digits
                .bytes()
                .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
            {
                return Err(format!("byte string {text:?} is not lowercase hex"));
            }
            u8::from_str_radix(digits, 16).map_err(|error| error.to_string())
        })
        .collect()
}

#[test]
fn span_schema_requires_exact_ordered_integer_endpoints() {
    for text in [r#"{"start":0,"end":3}"#, r#"{"start":3,"end":3}"#] {
        assert!(Span::read(&json::parse(text).expect("JSON")).is_ok());
    }
    for text in [
        r#"{}"#,
        r#"{"start":0}"#,
        r#"{"start":2,"end":1}"#,
        r#"{"start":true,"end":1}"#,
        r#"{"start":0,"end":"1"}"#,
        r#"{"start":0,"end":1,"file":"sample.wf"}"#,
    ] {
        assert!(
            Span::read(&json::parse(text).expect("JSON")).is_err(),
            "{text}"
        );
    }
}

#[test]
fn span_assertions_require_the_same_rejections_rule_source_and_interval() {
    let span = Span { start: 12, end: 40 };
    let case = Case {
        id: "sample".to_owned(),
        expect: Expectation::Reject("PROV-6".to_owned()),
        span: Some(span),
        reason: None,
        arrange: None,
    };
    let verdict = |rule: &str, position: Option<(u64, Span)>| {
        Verdict::Reject(vec![RejectedDiagnostic {
            rule: Some(rule.to_owned()),
            coordinate: position.map(|(source_ordinal, span)| DiagnosticCoordinate {
                source_ordinal,
                byte_start: span.start,
                byte_end: span.end,
            }),
            expected: None,
        }])
    };
    let matches = |reached: &Verdict| case.expect.matched_by(reached) && case.matches_span(reached);
    assert!(matches(&verdict("PROV-6", Some((0, span)))));
    for reached in [
        verdict("PROV-6", None),
        verdict("PROV-6", Some((1, span))),
        verdict("PROV-6", Some((0, Span { start: 20, end: 26 }))),
        verdict("TYPE-5", Some((0, span))),
        Verdict::Accept,
    ] {
        assert!(!matches(&reached), "{reached:?}");
    }
    let mut unconstrained = case;
    unconstrained.span = None;
    assert!(unconstrained.matches_span(&verdict("PROV-6", None)));
}

#[test]
fn manifest_span_assertions_require_single_source_rejections_in_bounds() {
    for (text, expected) in [
        (
            r#"{"id":"sample","expect":{"kind":"accept","span":{"start":0,"end":1}}}"#,
            "only a reject",
        ),
        (
            r#"{"id":"fn9-pos-recursive-cross-module-written","expect":{"kind":"reject","rule":"FN-9","span":{"start":0,"end":1}}}"#,
            "single .wf source",
        ),
        (
            r#"{"id":"prov6-neg-copy-bound-call-span","expect":{"kind":"reject","rule":"PROV-6","span":{"start":0,"end":999999}}}"#,
            "exceeds source byte length",
        ),
    ] {
        let error = case(&json::parse(text).expect("JSON")).expect_err("invalid span assertion");
        assert!(error.contains(expected), "{error}");
    }
}

#[test]
fn the_shards_of_a_list_are_disjoint_and_cover_it_in_order() {
    let list: Vec<usize> = (0..17).collect();
    let shards: Vec<Vec<usize>> = (1..=3)
        .map(|index| shard_with_selection(list.iter().copied(), Some(&format!("{index}/3"))))
        .collect();
    assert_eq!(shards[0], [0, 3, 6, 9, 12, 15]);
    assert_eq!(shards[1], [1, 4, 7, 10, 13, 16]);
    assert_eq!(shards[2], [2, 5, 8, 11, 14]);
    let mut rebuilt = Vec::new();
    for position in 0..list.len() {
        rebuilt.push(shards[position % 3][position / 3]);
    }
    assert_eq!(
        rebuilt, list,
        "the shards together are the list, each item once"
    );
    assert_eq!(shard_with_selection(list.iter().copied(), None), list);
}

#[test]
#[should_panic(
    expected = "WHITEFOOT_CONFORMANCE_SHARD names INDEX/COUNT with 1 <= INDEX <= COUNT, not \"4/3\""
)]
fn a_malformed_shard_names_the_form_it_wants() {
    shard_with_selection([0], Some("4/3"));
}

#[test]
fn a_result_line_ends_in_its_seconds_to_the_millisecond_where_the_work_was_done() {
    let seconds = |millis| Some(Duration::from_millis(millis));
    assert_eq!(
        result_line("conformance/a", "ok", seconds(1_234)),
        "test conformance/a ... ok <1.234s>"
    );
    assert_eq!(
        result_line("ledger/b", "FAILED", seconds(31)),
        "test ledger/b ... FAILED <0.031s>"
    );
    // A short run is a time, not a missing one.
    assert_eq!(
        result_line("ledger/c", "ok", Some(Duration::from_micros(40))),
        "test ledger/c ... ok <0.000s>"
    );
    assert_eq!(
        result_line("ledger/d", "ok", seconds(61_500)),
        "test ledger/d ... ok <61.500s>"
    );
    // No work done, no seconds.
    assert_eq!(result_line("ledger/e", "ok", None), "test ledger/e ... ok");
}
