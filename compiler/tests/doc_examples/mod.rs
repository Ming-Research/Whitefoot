mod reserved_words;

use std::any::Any;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use whitefoot::{
    CompilationFailure, CompilerLimits, DiagnosticFormat, OverlapLowering, SourceInput, check,
    compile,
};

use crate::programs::support::build_program;
use crate::support::{LoadFailure, load_module_program};

#[derive(Debug, Eq, PartialEq)]
enum Expectation {
    Run(u8),
    Accept,
    Reject(String),
}

struct Example {
    expectation: Expectation,
    /// Whether the fence wrote its outcome; a bare `whitefoot` accepts.
    explicit_outcome: bool,
    file: String,
    /// The file of a multi-file program that this fence holds, as its path
    /// below the directory the program is written to.
    part: Option<String>,
    /// The directory of the program's `modules.wfg`, below that directory.
    root: Option<String>,
    /// Whether the fence's group replaces files of the accepted group before it.
    over_previous: bool,
}

struct Fence {
    info: String,
    body: String,
    opening: usize,
    closing: usize,
    closed: bool,
    error: Option<&'static str>,
}

#[derive(Clone)]
enum Container {
    Quote,
    List(usize),
}

fn container_start(line: &str) -> Option<(Container, &str)> {
    let indentation = line.bytes().take_while(|byte| *byte == b' ').count();
    if indentation > 3 {
        return None;
    }
    let content = &line[indentation..];
    if let Some(content) = content.strip_prefix('>') {
        return Some((
            Container::Quote,
            content.strip_prefix(' ').unwrap_or(content),
        ));
    }
    let marker_width = match content.as_bytes().first()? {
        b'-' | b'+' | b'*' => 1,
        b'0'..=b'9' => {
            let digits = content.bytes().take_while(u8::is_ascii_digit).count();
            if digits > 9 || !matches!(content.as_bytes().get(digits), Some(b'.' | b')')) {
                return None;
            }
            digits + 1
        }
        _ => return None,
    };
    let padding = content[marker_width..]
        .bytes()
        .take_while(|byte| *byte == b' ')
        .count();
    if padding == 0 {
        return None;
    }
    // More than four spaces starts indented content after one marker space.
    let padding = if padding <= 4 { padding } else { 1 };
    let width = indentation + marker_width + padding;
    Some((Container::List(width), &line[width..]))
}

fn strip_containers<'a>(mut line: &'a str, containers: &[Container]) -> Option<&'a str> {
    for container in containers {
        match container {
            Container::Quote => {
                let indentation = line.bytes().take_while(|byte| *byte == b' ').count();
                if indentation > 3 {
                    return None;
                }
                line = line[indentation..].strip_prefix('>')?;
                line = line.strip_prefix(' ').unwrap_or(line);
            }
            Container::List(width) => {
                let indentation = line.bytes().take_while(|byte| *byte == b' ').count();
                if indentation < *width && !line.trim().is_empty() {
                    return None;
                }
                line = &line[indentation.min(*width)..];
            }
        }
    }
    Some(line)
}

fn markdown_blank(mut line: &str) -> bool {
    while let Some((Container::Quote, content)) = container_start(line) {
        line = content;
    }
    line.trim().is_empty()
}

fn fence_start(line: &str) -> Option<(u8, usize, usize, &str)> {
    let line = line.trim_end_matches(['\r', '\n']);
    let indentation = line.bytes().take_while(|byte| *byte == b' ').count();
    if indentation > 3 {
        return None;
    }
    let rest = &line[indentation..];
    let marker = *rest.as_bytes().first()?;
    if !matches!(marker, b'`' | b'~') {
        return None;
    }
    let width = rest.bytes().take_while(|byte| *byte == marker).count();
    if width < 3 {
        return None;
    }
    Some((marker, width, indentation, rest[width..].trim()))
}

fn fences(lines: &[&str]) -> Vec<Fence> {
    let mut blocks = Vec::new();
    let mut cursor = 0;
    let mut active = Vec::new();
    while cursor < lines.len() {
        let had_list = active
            .iter()
            .any(|container| matches!(container, Container::List(_)));
        let mut containers = active.clone();
        let mut content = loop {
            if let Some(content) = strip_containers(lines[cursor], &containers) {
                break content;
            }
            containers.pop();
        };
        while let Some((container, rest)) = container_start(content) {
            containers.push(container);
            content = rest;
        }
        if !lines[cursor].trim().is_empty() {
            active = containers.clone();
        }
        let Some((marker, width, indentation, info)) = fence_start(content) else {
            // Container forms this small scanner cannot interpret must fail
            // explicitly, rather than silently leave a Whitefoot program unchecked.
            if let Some(position) = content.find(['`', '~']) {
                let prefix = &content[..position];
                if (had_list
                    || !containers.is_empty()
                    || prefix.bytes().any(|byte| !byte.is_ascii_whitespace()))
                    && prefix.bytes().all(|byte| {
                        byte.is_ascii_whitespace()
                            || matches!(byte, b'>' | b'-' | b'+' | b'*' | b'.' | b')' | b'0'..=b'9')
                    })
                    && let Some((_, _, _, info)) = fence_start(&content[position..])
                    && matches!(
                        info.split_whitespace().next(),
                        Some("whitefoot" | "whitefoot-output")
                    )
                {
                    blocks.push(Fence {
                        info: info.to_owned(),
                        body: String::new(),
                        opening: cursor,
                        closing: cursor,
                        closed: false,
                        error: Some("cannot interpret this Markdown container indentation"),
                    });
                }
            }
            cursor += 1;
            continue;
        };
        // Backticks in a backtick fence's info string are not Markdown fences.
        if marker == b'`' && info.contains('`') {
            cursor += 1;
            continue;
        }
        let opening = cursor;
        let info = info.to_owned();
        let mut body = String::new();
        let mut closed = false;
        cursor += 1;
        while cursor < lines.len() {
            let Some(content) = strip_containers(lines[cursor], &containers) else {
                break;
            };
            if let Some((end_marker, end_width, _, end_info)) = fence_start(content)
                && end_marker == marker
                && end_width >= width
                && end_info.is_empty()
            {
                closed = true;
                break;
            }
            let removed = content
                .bytes()
                .take(indentation)
                .take_while(|byte| *byte == b' ')
                .count();
            body.push_str(&content[removed..]);
            cursor += 1;
        }
        blocks.push(Fence {
            info,
            body,
            opening,
            closing: cursor,
            closed,
            error: None,
        });
        if closed {
            cursor += 1;
        } else {
            active.clear();
        }
    }
    blocks
}

/// Whether `path` is a nonempty relative path of ASCII components that keeps
/// to its own directory: letters, digits, `.`, `_` and `-`, joined by single
/// `/`, with no component `.` or `..`.
fn is_relative_path(path: &str) -> bool {
    !path.is_empty()
        && path.split('/').all(|component| {
            !component.is_empty()
                && !matches!(component, "." | "..")
                && component
                    .bytes()
                    .all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'.' | b'_' | b'-'))
        })
}

fn parse_example(info: &str) -> Result<Example, String> {
    let mut words = info.split_whitespace();
    if words.next() != Some("whitefoot") {
        return Err(format!("unknown Whitefoot fence info {info:?}"));
    }
    let mut expectation = None;
    let mut file = None;
    let mut part = None;
    let mut root = None;
    let mut over_previous = false;
    while let Some(word) = words.next() {
        let outcome = match word {
            "run" => {
                let value = words
                    .next()
                    .and_then(|word| word.strip_prefix("exit="))
                    .ok_or_else(|| "run requires exit=N (0..255)".to_owned())?;
                if value.is_empty() || !value.bytes().all(|byte| byte.is_ascii_digit()) {
                    return Err("run requires exit=N (0..255)".to_owned());
                }
                let status = value
                    .parse::<u8>()
                    .map_err(|_| "run requires exit=N (0..255)".to_owned())?;
                Some(Expectation::Run(status))
            }
            "reject" => {
                let rule = words
                    .next()
                    .filter(|word| {
                        !matches!(*word, "accept" | "run" | "reject") && !word.contains('=')
                    })
                    .ok_or_else(|| "reject requires a rule ID".to_owned())?;
                Some(Expectation::Reject(rule.to_owned()))
            }
            attribute if attribute.starts_with("file=") => {
                let name = &attribute[5..];
                if name.is_empty()
                    || matches!(name, "." | "..")
                    || !name.bytes().all(|byte| {
                        byte.is_ascii_alphanumeric() || matches!(byte, b'.' | b'_' | b'-')
                    })
                {
                    return Err("file= must name a nonempty ASCII basename".to_owned());
                }
                if file.replace(name.to_owned()).is_some() {
                    return Err("duplicate file= attribute".to_owned());
                }
                None
            }
            attribute if attribute.starts_with("part=") => {
                let path = &attribute[5..];
                if !is_relative_path(path) {
                    return Err("part= must name a nonempty relative ASCII path".to_owned());
                }
                if part.replace(path.to_owned()).is_some() {
                    return Err("duplicate part= attribute".to_owned());
                }
                None
            }
            attribute if attribute.starts_with("root=") => {
                let path = &attribute[5..];
                if !is_relative_path(path) {
                    return Err("root= must name a nonempty relative ASCII path".to_owned());
                }
                if root.replace(path.to_owned()).is_some() {
                    return Err("duplicate root= attribute".to_owned());
                }
                None
            }
            "over=previous" => {
                if std::mem::replace(&mut over_previous, true) {
                    return Err("duplicate over= attribute".to_owned());
                }
                None
            }
            _ => return Err(format!("unknown attribute {word:?}")),
        };
        if let Some(outcome) = outcome
            && expectation.replace(outcome).is_some()
        {
            return Err("at most one outcome is allowed; found two outcomes".to_owned());
        }
    }
    if part.is_some() && file.is_some() {
        return Err("part= and file= cannot both be written".to_owned());
    }
    if part.is_none() && (root.is_some() || over_previous) {
        return Err("root= and over=previous need part=".to_owned());
    }
    if over_previous && !matches!(expectation, Some(Expectation::Reject(_))) {
        return Err("over=previous belongs to a reject group".to_owned());
    }
    if over_previous && root.is_some() {
        return Err(
            "a group that replaces files keeps the root of the group it replaces".to_owned(),
        );
    }
    Ok(Example {
        explicit_outcome: expectation.is_some(),
        expectation: expectation.unwrap_or(Expectation::Accept),
        file: file.unwrap_or_else(|| "example.wf".to_owned()),
        part,
        root,
        over_previous,
    })
}

/// A multi-file example whose files are all known: the program a group of
/// fences writes, with the files it replaces taken from the group before it.
#[derive(Clone, Debug)]
struct Program {
    /// The directory of `modules.wfg`, below the directory the program is
    /// written to; empty for that directory itself.
    root: String,
    /// Each file's path below that directory and its bytes, in written order.
    files: Vec<(String, String)>,
}

fn is_program_part(info: &str) -> bool {
    let mut words = info.split_whitespace();
    words.next() == Some("whitefoot") && words.any(|word| word.starts_with("part="))
}

/// Consecutive `part=` fences that only blank lines separate belong to one group.
fn group_end(lines: &[&str], blocks: &[Fence], start: usize) -> usize {
    let mut end = start + 1;
    while let Some(next) = blocks.get(end) {
        let previous = &blocks[end - 1];
        if !previous.closed
            || !lines[previous.closing + 1..next.opening]
                .iter()
                .all(|line| markdown_blank(line))
            || !is_program_part(&next.info)
        {
            break;
        }
        end += 1;
    }
    end
}

/// The program that the group of `group` fences writes, where `base` is the
/// accepted program before it.
fn resolve_group(group: &[Fence], base: Option<&Program>) -> Result<Program, String> {
    let mut written: Vec<(String, String)> = Vec::new();
    let mut head = None;
    for (position, block) in group.iter().enumerate() {
        if let Some(error) = block.error {
            return Err(format!("part at line {}: {error}", block.opening + 1));
        }
        if !block.closed {
            return Err(format!(
                "expected closing fence for part at line {}; actual end of file",
                block.opening + 1
            ));
        }
        let example = parse_example(&block.info)?;
        if position > 0
            && (example.explicit_outcome || example.root.is_some() || example.over_previous)
        {
            return Err(
                "only the first fence of a group states the outcome, root= and over=previous"
                    .to_owned(),
            );
        }
        let path = example.part.clone().ok_or("a group fence needs part=")?;
        if written.iter().any(|(earlier, _)| *earlier == path) {
            return Err(format!("the group writes {path} twice"));
        }
        written.push((path, block.body.clone()));
        if position == 0 {
            head = Some(example);
        }
    }
    let head = head.ok_or("an empty group")?;
    if head.over_previous {
        let base = base.ok_or("over=previous needs an accepted multi-file group before it")?;
        let mut files = base.files.clone();
        for (path, body) in written {
            let slot = files
                .iter_mut()
                .find(|(existing, _)| *existing == path)
                .ok_or_else(|| format!("{path} is not a file of the group it replaces"))?;
            if slot.1 == body {
                return Err(format!("{path} equals the file it replaces"));
            }
            slot.1 = body;
        }
        return Ok(Program {
            root: base.root.clone(),
            files,
        });
    }
    let root = head.root.unwrap_or_default();
    let graph = if root.is_empty() {
        "modules.wfg".to_owned()
    } else {
        format!("{root}/modules.wfg")
    };
    if !written.iter().any(|(path, _)| *path == graph) {
        return Err(format!("the group has no {graph}"));
    }
    Ok(Program {
        root,
        files: written,
    })
}

/// A directory of the test host that holds one multi-file example and is
/// removed when the example has been checked.
struct Scratch(PathBuf);

impl Scratch {
    fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let directory = std::env::temp_dir().join(format!(
            "whitefoot-doc-example-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir_all(&directory).expect("create the example's directory");
        Self(directory)
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Checks `program` as a module program: its graph is formed, its records are
/// read from a directory, and the verdict is reached as the conformance
/// adapter reaches a module-form case's.
fn check_program(expectation: &Expectation, program: &Program) -> Vec<String> {
    let scratch = Scratch::new();
    for (path, body) in &program.files {
        let target = scratch.0.join(path);
        std::fs::create_dir_all(target.parent().expect("a written file has a parent"))
            .expect("create the file's directory");
        std::fs::write(&target, body).expect("write the file");
    }
    let root = if program.root.is_empty() {
        scratch.0.clone()
    } else {
        scratch.0.join(&program.root)
    };
    let limits = CompilerLimits::default();
    let loaded = match load_module_program(&root, limits) {
        Ok(loaded) => Ok(loaded),
        Err(LoadFailure::Source(failure)) => Err(failure),
        Err(LoadFailure::Input(message)) => {
            return vec![format!(
                "expected {expectation:?}; actual input failure, which is no source verdict: {message}"
            )];
        }
    };
    if let Expectation::Run(status) = expectation {
        return match loaded
            .and_then(|program| program.compile("main", limits, OverlapLowering::Off))
        {
            Ok(module) => run_compiled(module, *status),
            Err(failure) => vec![format!(
                "expected run exit={status}; actual compilation failure:\n{}",
                failure.render(DiagnosticFormat::Text)
            )],
        };
    }
    judge(
        expectation,
        loaded.and_then(|program| program.check(limits)),
        None,
    )
}

/// Runs a compiled example and compares its exit status with `status`.
fn run_compiled(module: whitefoot::LlvmModule, status: u8) -> Vec<String> {
    let program = build_program(&crate::support::sanitized(module));
    let output = program.run_with_settings(None, &[]);
    if output.status.code() == Some(i32::from(status)) {
        Vec::new()
    } else {
        vec![format!(
            "expected run exit={status}; actual status {} (code {:?}), stdout {:?}, stderr {:?}",
            output.status,
            output.status.code(),
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )]
    }
}

/// Compares a source verdict with the outcome a fence declared, and the
/// rendering of a rejection with the output block that follows it.
fn judge(
    expectation: &Expectation,
    result: Result<(), CompilationFailure>,
    expected_output: Option<&str>,
) -> Vec<String> {
    match (expectation, result) {
        (Expectation::Reject(rule), Err(failure)) => {
            let mut failures = Vec::new();
            // The CLI's Stop::Compilation delegates to this renderer and its
            // eprintln adds one LF. Preserve that LF and every displayed byte.
            let actual_output = format!("{}\n", failure.render(DiagnosticFormat::Text));
            if failure.rule_id() != Some(rule.as_str()) {
                failures.push(format!(
                    "expected reject {rule}; actual first rule {:?}\n{actual_output}",
                    failure.rule_id()
                ));
            }
            if let Some(expected_output) = expected_output
                && expected_output != actual_output
            {
                failures.push(format!(
                    "expected whitefoot-output bytes {expected_output:?}; actual bytes {actual_output:?}\nactual rejection:\n{actual_output}"
                ));
            }
            failures
        }
        (Expectation::Reject(rule), Ok(())) => {
            vec![format!("expected reject {rule}; actual accepted")]
        }
        (expected, Err(failure)) => vec![format!(
            "expected {expected:?}; actual compilation failure:\n{}",
            failure.render(DiagnosticFormat::Text)
        )],
        (_, Ok(())) => Vec::new(),
    }
}

fn check_example(example: &Example, body: &str, expected_output: Option<&str>) -> Vec<String> {
    let inputs = [SourceInput::new(&example.file, body.as_bytes())];
    if let Expectation::Run(status) = &example.expectation {
        let module = match crate::support::timed("whitefoot-compile", || {
            compile(&inputs, CompilerLimits::default())
        }) {
            Ok(module) => module,
            Err(failure) => {
                return vec![format!(
                    "expected run exit={status}; actual compilation failure:\n{}",
                    failure.render(DiagnosticFormat::Text)
                )];
            }
        };
        return run_compiled(module, *status);
    }
    let result = crate::support::timed("whitefoot-check", || {
        check(&inputs, CompilerLimits::default())
    });
    judge(&example.expectation, result, expected_output)
}

fn panic_message(payload: &(dyn Any + Send)) -> &str {
    if let Some(message) = payload.downcast_ref::<String>() {
        message
    } else if let Some(message) = payload.downcast_ref::<&str>() {
        message
    } else {
        "non-text panic"
    }
}

#[derive(Default)]
struct DocumentCheck {
    failures: Vec<String>,
    verified_rejections: BTreeSet<String>,
}

impl DocumentCheck {
    fn check_document_at(&mut self, path: &Path, text: &str) {
        let document = check_document(path, text);
        self.failures.extend(document.failures);
        if path.starts_with("docs/manual") {
            self.verified_rejections
                .extend(document.verified_rejections);
        }
    }

    fn check_paths(&mut self, root: &Path, files: impl IntoIterator<Item = PathBuf>) {
        for path in files {
            let relative = path
                .strip_prefix(root)
                .expect("documentation is in the repository");
            match std::fs::read_to_string(&path) {
                Ok(text) => self.check_document_at(relative, &text),
                Err(error) => self.failures.push(format!(
                    "{}: cannot read documentation: {error}",
                    relative.display()
                )),
            }
        }
    }

    fn assert_passes(&self) {
        assert!(
            self.failures.is_empty(),
            "documentation examples failed ({} failures):\n{}",
            self.failures.len(),
            self.failures.join("\n\n")
        );
    }
}

fn following_diagnostic<'a>(lines: &[&str], blocks: &'a [Fence], last: usize) -> Option<&'a Fence> {
    blocks.get(last + 1).filter(|next| {
        next.info.split_whitespace().next() == Some("whitefoot-output")
            && lines[blocks[last].closing + 1..next.opening]
                .iter()
                .all(|line| markdown_blank(line))
    })
}

fn check_document(path: &Path, text: &str) -> DocumentCheck {
    let lines = text.split_inclusive('\n').collect::<Vec<_>>();
    let blocks = fences(&lines);
    let mut report = DocumentCheck::default();
    let mut attached_output = None;
    // The accepted multi-file program a later group may replace files of, and
    // the index of the fence after the group already checked.
    let mut accepted: Option<Program> = None;
    let mut resume = 0;
    for (index, block) in blocks.iter().enumerate() {
        if index < resume {
            continue;
        }
        let location = format!("{}:{}", path.display(), block.opening + 1);
        if let Some(error) = block.error {
            report.failures.push(format!(
                "{location}: expected a readable Whitefoot fence; actual {error}"
            ));
            continue;
        }
        let mut words = block.info.split_whitespace();
        let kind = words.next();
        if kind != Some("whitefoot")
            && let Some(attribute) = words.next()
        {
            report.failures.push(format!(
                "{location}: expected no attributes on {:?} fence; actual {attribute:?}",
                kind.unwrap_or("")
            ));
            continue;
        }
        if kind == Some("whitefoot-output") {
            if attached_output != Some(index) {
                report.failures.push(format!(
                    "{location}: expected whitefoot-output immediately after a whitefoot reject block; actual unattached output"
                ));
            }
            if !block.closed {
                report.failures.push(format!(
                    "{location}: expected closing fence; actual end of file"
                ));
            }
            continue;
        }
        if kind != Some("whitefoot") {
            continue;
        }
        if !block.closed {
            report.failures.push(format!(
                "{location}: expected closing fence; actual end of file"
            ));
            continue;
        }
        let example = match parse_example(&block.info) {
            Ok(example) => example,
            Err(error) => {
                if is_program_part(&block.info) {
                    resume = group_end(&lines, &blocks, index);
                }
                report.failures.push(format!(
                    "{location}: expected valid whitefoot attributes; actual {error}"
                ));
                continue;
            }
        };
        if example.part.is_some() {
            let end = group_end(&lines, &blocks, index);
            resume = end;
            let program = match resolve_group(&blocks[index..end], accepted.as_ref()) {
                Ok(program) => program,
                Err(error) => {
                    report.failures.push(format!(
                        "{location}: expected a valid multi-file group; actual {error}"
                    ));
                    continue;
                }
            };
            // The next iteration reports the forbidden block as unattached.
            if following_diagnostic(&lines, &blocks, end - 1).is_some() {
                continue;
            }
            let result = std::panic::catch_unwind(|| check_program(&example.expectation, &program));
            match result {
                Ok(errors) if errors.is_empty() => {
                    if let Expectation::Reject(rule) = &example.expectation {
                        report.verified_rejections.insert(rule.clone());
                    }
                }
                Ok(errors) => report.failures.extend(
                    errors
                        .into_iter()
                        .map(|error| format!("{location}: {error}")),
                ),
                Err(payload) => report.failures.push(format!(
                    "{location}: expected {:?}; actual compiler/build/run panic: {}",
                    example.expectation,
                    panic_message(payload.as_ref())
                )),
            }
            if !matches!(example.expectation, Expectation::Reject(_)) {
                accepted = Some(program);
            }
            continue;
        }
        let next = following_diagnostic(&lines, &blocks, index);
        let expected_output = match (&example.expectation, next) {
            (Expectation::Reject(_), Some(output)) => {
                attached_output = Some(index + 1);
                if !output.closed || output.error.is_some() || output.info != "whitefoot-output" {
                    continue;
                }
                Some(output.body.as_str())
            }
            _ => None,
        };
        let result =
            std::panic::catch_unwind(|| check_example(&example, &block.body, expected_output));
        match result {
            Ok(errors) if errors.is_empty() => {
                if let Expectation::Reject(rule) = &example.expectation {
                    report.verified_rejections.insert(rule.clone());
                }
            }
            Ok(errors) => report.failures.extend(
                errors
                    .into_iter()
                    .map(|error| format!("{location}: {error}")),
            ),
            Err(payload) => report.failures.push(format!(
                "{location}: expected {:?}; actual compiler/build/run panic: {}",
                example.expectation,
                panic_message(payload.as_ref())
            )),
        }
    }
    report
}

fn documentation_files(directory: PathBuf, failures: &mut Vec<String>) -> Vec<PathBuf> {
    let mut files = Vec::new();
    let mut directories = vec![directory];
    while let Some(directory) = directories.pop() {
        let entries = match std::fs::read_dir(&directory) {
            Ok(entries) => entries,
            Err(error) => {
                failures.push(format!(
                    "{}: cannot scan documentation: {error}",
                    directory.display()
                ));
                continue;
            }
        };
        for entry in entries {
            let entry = match entry {
                Ok(entry) => entry,
                Err(error) => {
                    failures.push(format!(
                        "{}: cannot read directory entry: {error}",
                        directory.display()
                    ));
                    continue;
                }
            };
            let path = entry.path();
            if path.is_dir() {
                directories.push(path);
            } else if path.extension().is_some_and(|extension| extension == "md") {
                files.push(path);
            }
        }
    }
    files.sort();
    files
}

fn documentation_root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("compiler package lives directly under the repository root")
}

#[test]
fn readme_examples() {
    let root = documentation_root();
    let mut report = DocumentCheck::default();
    report.check_paths(root, [root.join("README.md"), root.join("README.zh-CN.md")]);
    report.assert_passes();
}

#[test]
fn guide_examples() {
    check_documentation_directory("docs/guide").assert_passes();
}

#[test]
fn manual_examples() {
    let mut report = check_documentation_directory("docs/manual");
    let specification = concat!(
        include_str!("../../../spec/kernel-spec.md"),
        "\n",
        include_str!("../../../spec/kernel-appendix.md"),
    );
    let missing = missing_manual_rejections(specification, &report.verified_rejections);
    if !missing.is_empty() {
        report.failures.push(format!(
            "manual lacks verified rejected examples for: {}",
            missing.join(", ")
        ));
    }
    report.assert_passes();
}

fn check_documentation_directory(directory: &str) -> DocumentCheck {
    let root = documentation_root();
    let mut report = DocumentCheck::default();
    let files = documentation_files(root.join(directory), &mut report.failures);
    report.check_paths(root, files);
    report
}

fn missing_manual_rejections<'a>(
    specification: &'a str,
    examples: &BTreeSet<String>,
) -> Vec<&'a str> {
    let required: BTreeSet<_> = specification
        .lines()
        .filter_map(|line| line.strip_prefix("Rejection: ["))
        .filter_map(|line| line.split_once(']'))
        .map(|(rule, _)| rule)
        .collect();
    required
        .into_iter()
        .filter(|rule| !examples.contains(*rule))
        .collect()
}

#[test]
fn missing_manual_rejections_reports_uncovered_rules_in_order() {
    let specification = "Rejection: [WAIT-3] at the call, payload its name.\n\
                         Rejection: none.\n\
                         Rejection: [OP-5] at the condition, payload its type.";
    assert_eq!(
        missing_manual_rejections(specification, &BTreeSet::new()),
        ["OP-5", "WAIT-3"]
    );
    let examples = BTreeSet::from(["OP-5".to_owned(), "WAIT-3".to_owned()]);
    assert!(missing_manual_rejections(specification, &examples).is_empty());
}

#[test]
fn a_guide_rejection_does_not_cover_a_manual_rule() {
    let source = include_str!("../../../tests/conformance/cases/op5-neg-redundant-proved.wf");
    let text = format!("```whitefoot reject OP-5\n{source}```\n");
    let specification = "Rejection: [OP-5] at the condition, payload its type.";
    let mut report = DocumentCheck::default();

    report.check_document_at(Path::new("docs/guide/fixture.md"), &text);
    assert!(report.failures.is_empty(), "{:?}", report.failures);
    assert_eq!(
        missing_manual_rejections(specification, &report.verified_rejections),
        ["OP-5"]
    );

    report.check_document_at(Path::new("docs/manual/fixture.md"), &text);
    assert!(report.failures.is_empty(), "{:?}", report.failures);
    assert!(missing_manual_rejections(specification, &report.verified_rejections).is_empty());
}

#[test]
fn fence_outcomes_default_to_check_and_attributes_are_closed() {
    for (info, expectation, file) in [
        ("whitefoot run exit=0", Expectation::Run(0), "example.wf"),
        (
            "whitefoot run exit=255 file=first.wf",
            Expectation::Run(255),
            "first.wf",
        ),
        ("whitefoot", Expectation::Accept, "example.wf"),
        ("whitefoot file=library", Expectation::Accept, "library"),
        (
            "whitefoot file=bad.wf reject OP-4",
            Expectation::Reject("OP-4".to_owned()),
            "bad.wf",
        ),
    ] {
        let example = parse_example(info).unwrap_or_else(|error| panic!("{info}: {error}"));
        assert_eq!(example.expectation, expectation, "{info}");
        assert_eq!(example.file, file, "{info}");
    }
    for info in [
        "whitefoot accept",
        "whitefoot run exit=0 reject OP-4",
        "whitefoot reject OP-4 run exit=0",
        "whitefoot run",
        "whitefoot run exit=-1",
        "whitefoot run exit=256",
        "whitefoot reject",
        "whitefoot typo=value",
        "whitefoot file=../first.wf",
        "whitefoot file=first.wf file=second.wf",
        "whitefootish",
    ] {
        assert!(parse_example(info).is_err(), "{info} must fail");
    }
}

#[test]
fn markdown_fences_keep_exact_bytes_and_do_not_extract_nested_blocks() {
    let text = concat!(
        "````text\n```whitefoot\nnot a program\n```\n````\n\n",
        "~~~whitefoot reject OP-4\nsource\n~~~\n\n",
        "  ```whitefoot-output\n  first.wf:1:1: error[OP-4]: Kind\n  ```\n",
    );
    let lines = text.split_inclusive('\n').collect::<Vec<_>>();
    let blocks = fences(&lines);
    assert_eq!(blocks.len(), 3);
    assert_eq!(blocks[0].info, "text");
    assert_eq!(blocks[0].body, "```whitefoot\nnot a program\n```\n");
    assert_eq!(blocks[1].info, "whitefoot reject OP-4");
    assert_eq!(blocks[1].body, "source\n");
    assert_eq!(blocks[2].body, "first.wf:1:1: error[OP-4]: Kind\n");
    assert!(blocks.iter().all(|block| block.closed));

    let invalid = "```whitefoot unexpected=value\nsource\n```\n\n~~~whitefoot-output\nwrong\n~~~\n";
    let failures = check_document(Path::new("fixture.md"), invalid).failures;
    assert_eq!(failures.len(), 2, "every malformed block is reported");
    assert!(failures[0].contains("fixture.md:1"));
    assert!(failures[0].contains("unknown attribute"));
    assert!(failures[1].contains("fixture.md:5"));
    assert!(failures[1].contains("unattached output"));

    let unclosed = fences(&["```whitefoot\n", "source\n"]);
    assert_eq!(unclosed.len(), 1);
    assert!(!unclosed[0].closed);
}

#[test]
fn markdown_containers_preserve_program_and_output_contents() {
    for text in [
        "- ```whitefoot\n  source\n  ```\n",
        "1. ```whitefoot\n   source\n   ```\n",
        "- A list item.\n\n  ```whitefoot\n  source\n  ```\n",
        "- A list item.\n\n    ```whitefoot\n    source\n    ```\n",
        "> ```whitefoot\n> source\n> ```\n",
        "> - ```whitefoot\n>   source\n>   ```\n",
        "- > ```whitefoot\n  > source\n  > ```\n",
    ] {
        let lines = text.split_inclusive('\n').collect::<Vec<_>>();
        let blocks = fences(&lines);
        assert_eq!(blocks.len(), 1, "{text}");
        assert_eq!(blocks[0].info, "whitefoot", "{text}");
        assert_eq!(blocks[0].body, "source\n", "{text}");
        assert!(blocks[0].closed, "{text}");
        assert!(blocks[0].error.is_none(), "{text}");
    }
    let quoted = concat!(
        "> ```whitefoot reject OP-4\n> source\n> ```\n>\n",
        "> ```whitefoot-output\n> exact output\n> ```\n",
    );
    let lines = quoted.split_inclusive('\n').collect::<Vec<_>>();
    let blocks = fences(&lines);
    assert_eq!(blocks.len(), 2);
    assert_eq!(blocks[1].body, "exact output\n");
    assert!(
        lines[blocks[0].closing + 1..blocks[1].opening]
            .iter()
            .all(|line| markdown_blank(line))
    );
    assert!(!markdown_blank("> intervening prose\n"));
    assert!(!markdown_blank("- \n"));
    assert!(!markdown_blank("> - \n"));

    let indented = "    ```whitefoot\n    source\n    ```\n";
    assert!(fences(&indented.split_inclusive('\n').collect::<Vec<_>>()).is_empty());

    let failures =
        check_document(Path::new("fixture.md"), "- A list item.\n\t```whitefoot\n").failures;
    assert_eq!(failures.len(), 1);
    assert!(failures[0].contains("fixture.md:2"));
    assert!(failures[0].contains("cannot interpret this Markdown container indentation"));

    let failures = check_document(Path::new("fixture.md"), ">\t```whitefoot\n").failures;
    assert_eq!(failures.len(), 1);
    assert!(failures[0].contains("cannot interpret this Markdown container indentation"));
}

#[test]
fn only_whitefoot_opts_in_and_other_fences_cannot_carry_attributes() {
    let ignored = concat!(
        "```wf\nnot a program\n```\n",
        "```wf-output\nnot an expected rejection\n```\n",
        "```whitefootish\nnot a program\n```\n",
        "```text\nnot a program\n```\n",
        "````markdown\n```whitefoot reject OP-5\nnot a program\n```\n````\n",
        "```sh\nnot a program\n```\n",
        "```\nnot a program\n```\n",
    );
    let report = check_document(Path::new("fixture.md"), ignored);
    assert!(report.failures.is_empty());
    assert!(report.verified_rejections.is_empty());
    let malformed = concat!(
        "```text file=first.wf\nnot a program\n```\n",
        "```whitefoot-output file=first.wf\nnot output\n```\n",
        "```wf run exit=4\nnot a program\n```\n",
    );
    let failures = check_document(Path::new("fixture.md"), malformed).failures;
    assert_eq!(failures.len(), 3);
    assert!(failures[0].contains("fixture.md:1"));
    assert!(failures[1].contains("fixture.md:4"));
    assert!(failures[2].contains("fixture.md:7"));
    assert!(failures.iter().all(|error| error.contains("no attributes")));
}

#[test]
fn bare_whitefoot_checks_a_library_without_building_an_executable() {
    let source = include_str!("../../../tests/conformance/cases/fn1-pos-library-without-entry.wf");
    let text = format!("```whitefoot\n{source}```\n");
    let failures = check_document(Path::new("fixture.md"), &text).failures;
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

#[test]
fn group_attributes_are_closed() {
    let example = parse_example("whitefoot part=app/modules.wfg root=app reject MOD-5")
        .expect("a group head with every attribute");
    assert_eq!(example.part.as_deref(), Some("app/modules.wfg"));
    assert_eq!(example.root.as_deref(), Some("app"));
    assert_eq!(example.expectation, Expectation::Reject("MOD-5".to_owned()));
    assert!(example.explicit_outcome);
    let example = parse_example("whitefoot part=data/module.wfm over=previous reject MOD-1")
        .expect("a replacing group head");
    assert!(example.over_previous);
    let example = parse_example("whitefoot part=data/module.wfm").expect("a member fence");
    assert!(!example.explicit_outcome);
    let mut accepted = Vec::new();
    for info in [
        "whitefoot part=",
        "whitefoot part=/modules.wfg",
        "whitefoot part=../modules.wfg",
        "whitefoot part=a//b",
        "whitefoot part=a/./b",
        "whitefoot part=a/b/",
        "whitefoot part=a\u{e9}.wf",
        "whitefoot part=a.wf part=b.wf",
        "whitefoot part=a.wf file=a.wf",
        "whitefoot root=app",
        "whitefoot over=previous reject MOD-5",
        "whitefoot part=a.wf over=previous",
        "whitefoot part=a.wf over=previous run exit=0",
        "whitefoot part=a.wf over=previous over=previous reject MOD-5",
        "whitefoot part=a.wf over=previous root=app reject MOD-5",
        "whitefoot part=a.wf root=../app",
        "whitefoot part=a.wf root=a root=b",
        "whitefoot part=a.wf over=first reject MOD-5",
    ] {
        if parse_example(info).is_ok() {
            accepted.push(info);
        }
    }
    assert!(accepted.is_empty(), "these must fail: {accepted:?}");
}

fn fenced(fences: &[(&str, &str)]) -> String {
    fences
        .iter()
        .map(|(info, body)| format!("```whitefoot {info}\n{body}```\n"))
        .collect::<Vec<_>>()
        .join("\n")
}

/// Resolves the first group of `text` against `base`, with no compiler run.
fn resolve(text: &str, base: Option<&Program>) -> Result<Program, String> {
    let lines = text.split_inclusive('\n').collect::<Vec<_>>();
    let blocks = fences(&lines);
    let end = group_end(&lines, &blocks, 0);
    resolve_group(&blocks[..end], base)
}

#[test]
fn a_group_is_the_part_fences_that_only_blank_lines_separate() {
    let text = format!(
        "{}\nprose\n\n{}",
        fenced(&[
            ("part=modules.wfg", "pkg: [];\n"),
            ("part=module.wfm", "\n")
        ]),
        fenced(&[("part=modules.wfg", "pkg::a: [];\n")]),
    );
    let lines = text.split_inclusive('\n').collect::<Vec<_>>();
    let blocks = fences(&lines);
    assert_eq!(blocks.len(), 3);
    assert_eq!(group_end(&lines, &blocks, 0), 2, "prose ends a group");
    assert_eq!(group_end(&lines, &blocks, 2), 3);
    let not_part = format!(
        "{}\n{}",
        fenced(&[("part=modules.wfg", "pkg: [];\n")]),
        fenced(&[("file=other.wf", "fn f() {}\n")]),
    );
    let lines = not_part.split_inclusive('\n').collect::<Vec<_>>();
    assert_eq!(
        group_end(&lines, &fences(&lines), 0),
        1,
        "a lone file is no member"
    );
}

#[test]
fn a_group_writes_its_files_and_a_replacing_group_keeps_the_rest() {
    let base = resolve(
        &fenced(&[
            ("part=app/modules.wfg root=app", "pkg: [];\n"),
            ("part=app/module.wfm", "one\n"),
            ("part=lib/module.wfm", "two\n"),
        ]),
        None,
    )
    .expect("a group with its graph under its root");
    assert_eq!(base.root, "app");
    assert_eq!(base.files.len(), 3);
    let replaced = |file: &str, body: &str| {
        let info = format!("part={file} over=previous reject MOD-5");
        resolve(&fenced(&[(info.as_str(), body)]), Some(&base))
    };
    let first = replaced("lib/module.wfm", "three\n").expect("a file of the base replaced");
    assert_eq!(first.root, "app");
    assert_eq!(
        first.files,
        vec![
            ("app/modules.wfg".to_owned(), "pkg: [];\n".to_owned()),
            ("app/module.wfm".to_owned(), "one\n".to_owned()),
            ("lib/module.wfm".to_owned(), "three\n".to_owned()),
        ]
    );
    // A replacing group is no base: the next one starts again from the
    // accepted group, and `base` itself is untouched.
    let second = replaced("app/module.wfm", "four\n").expect("the same base again");
    assert_eq!(second.files[2].1, "two\n");
    assert_eq!(base.files[2].1, "two\n");
}

#[test]
fn a_malformed_group_is_refused_before_any_compiler_run() {
    let base = resolve(
        &fenced(&[
            ("part=modules.wfg", "pkg: [];\n"),
            ("part=module.wfm", "one\n"),
        ]),
        None,
    )
    .expect("a base group");
    let mut problems = Vec::new();
    for (name, text, base, expected) in [
        (
            "no accepted group to replace",
            fenced(&[("part=module.wfm over=previous reject MOD-5", "x\n")]),
            None,
            "over=previous needs an accepted multi-file group",
        ),
        (
            "a file the base lacks",
            fenced(&[("part=other.wfm over=previous reject MOD-5", "x\n")]),
            Some(&base),
            "is not a file of the group it replaces",
        ),
        (
            "a file equal to the base's",
            fenced(&[("part=module.wfm over=previous reject MOD-5", "one\n")]),
            Some(&base),
            "equals the file it replaces",
        ),
        (
            "no graph",
            fenced(&[("part=module.wfm", "one\n")]),
            None,
            "the group has no modules.wfg",
        ),
        (
            "the graph outside the root",
            fenced(&[("part=modules.wfg root=app", "pkg: [];\n")]),
            None,
            "the group has no app/modules.wfg",
        ),
        (
            "a path written twice",
            fenced(&[("part=modules.wfg", "a\n"), ("part=modules.wfg", "b\n")]),
            None,
            "writes modules.wfg twice",
        ),
        (
            "an outcome on a later fence",
            fenced(&[
                ("part=modules.wfg", "a\n"),
                ("part=module.wfm reject MOD-5", "b\n"),
            ]),
            None,
            "only the first fence of a group states the outcome",
        ),
        (
            "a root on a later fence",
            fenced(&[
                ("part=modules.wfg", "a\n"),
                ("part=module.wfm root=x", "b\n"),
            ]),
            None,
            "only the first fence of a group states the outcome",
        ),
    ] {
        match resolve(&text, base) {
            Ok(_) => problems.push(format!("{name}: accepted")),
            Err(error) if !error.contains(expected) => problems.push(format!("{name}: {error}")),
            Err(_) => {}
        }
    }
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}

const GRAPH: &str = "pkg::data: [];\npkg::app: [pkg::data];\n";
const DATA_INTERFACE: &str = "public fn answer() -> result: u8 pure doc \"The answer.\";\n";
const DATA_BODY: &str = "fn answer() -> result: u8 pure {\n  return 3_u8;\n}\n";
const APP_INTERFACE: &str = "public fn report() -> result: u8 pure doc \"Reports the answer.\";\n";
const APP_BODY: &str =
    "fn report() -> result: u8 pure {\n  let value = pkg::data::answer();\n  return value;\n}\n";

fn module_program(outcome: &str, graph: &str) -> String {
    let info = format!("part=modules.wfg {outcome}");
    fenced(&[
        (info.trim_end(), graph),
        ("part=data/module.wfm", DATA_INTERFACE),
        ("part=data/answer.wf", DATA_BODY),
        ("part=app/module.wfm", APP_INTERFACE),
        ("part=app/report.wf", APP_BODY),
    ])
}

/// A document whose multi-file examples state a wrong verdict, or take the
/// wrong base, must fail. The parse tests above never reach the compiler and
/// `manual_examples` only shows that the manual's own examples hold, so
/// a check that stopped comparing a group's verdict or first rule, or that took
/// a rejected group for the base of the next, would pass both. Each row is one
/// document, a note that says what a wrong check would do instead and how many
/// module-program source checks it adds, and the failures it must give, each
/// holding every text of its entry. No row lowers, links or runs, and the five
/// source checks of the table are its whole cost.
#[test]
fn a_multi_file_example_that_states_a_wrong_verdict_fails() {
    let path = Path::new("fixture.md");
    let missing_edge = "pkg::data: [];\npkg::app: [];\n";
    // The accepted program and three groups that replace one file of it. The
    // first lists no edge, so `pkg::app` may not name `pkg::data` and its first
    // rule is MOD-5, not the MOD-7 it declares. The second changes only a body
    // and holds only against the accepted program: on the first one's graph it
    // would be rejected for the missing edge and its declared MOD-5 would hold.
    // The third's MOD-15 holds only if the graph and the other files are the
    // accepted program's.
    let overlays = format!(
        "{}\nprose\n\n{}\nprose\n\n{}\nprose\n\n{}",
        module_program("", GRAPH),
        fenced(&[("part=modules.wfg over=previous reject MOD-7", missing_edge)]),
        fenced(&[(
            "part=data/answer.wf over=previous reject MOD-5",
            "fn answer() -> result: u8 pure {\n  return 4_u8;\n}\n"
        )]),
        fenced(&[(
            "part=data/answer.wf over=previous reject MOD-15",
            "fn answer() -> result: u16 pure {\n  return 3_u16;\n}\n"
        )]),
    );
    let input_failure = fenced(&[
        ("part=modules.wfg reject MOD-5", "pkg::data: [];\n"),
        ("part=app/module.wfm", APP_INTERFACE),
    ]);
    let rows: [(&str, String, &[&[&str]]); 3] = [
        (
            "A group declared rejected for the wrong rule and one declared rejected that is \
             accepted fail, and a rejected group is no base for the next: a check that compared \
             no first rule, no acceptance or took the nearest group for the base would give \
             other failures; four source checks",
            overlays,
            &[
                &["expected reject MOD-7; actual first rule Some(\"MOD-5\")"],
                &["expected reject MOD-5; actual accepted"],
            ],
        ),
        (
            "A program declared accepted that the compiler rejects fails: a check that compared \
             nothing for an accepted program would pass it; one source check",
            module_program("", missing_edge),
            &[&["expected Accept; actual compilation failure", "MOD-5"]],
        ),
        (
            "A graph that lists a module whose files are not written is an input failure, which \
             no declared source verdict meets: a check that took it for a rejection would pass \
             the declared MOD-5; no source check",
            input_failure,
            &[&["actual input failure"]],
        ),
    ];
    let mut problems = Vec::new();
    for (note, text, expected) in rows {
        let report = check_document(path, &text);
        let expected_rejections = if expected.len() == 2 {
            BTreeSet::from(["MOD-15".to_owned()])
        } else {
            BTreeSet::new()
        };
        assert_eq!(report.verified_rejections, expected_rejections, "{note}");
        let failures = report.failures;
        if failures.len() != expected.len() {
            let shown = failures.join("\n\n");
            problems.push(format!(
                "{note}\nexpected {} failures; actual:\n{shown}",
                expected.len()
            ));
            continue;
        }
        for (failure, wanted) in failures.iter().zip(expected) {
            for part in *wanted {
                if !failure.contains(part) {
                    problems.push(format!("{note}: {part:?} is not in\n{failure}"));
                }
            }
        }
    }
    assert!(problems.is_empty(), "{}", problems.join("\n\n"));
}

#[test]
fn coverage_records_the_verified_first_rule_of_a_module_example() {
    let missing_edge = "pkg::data: [];\npkg::app: [];\n";
    let text = format!(
        "{}\nprose\n\n{}",
        module_program("", GRAPH),
        fenced(&[("part=modules.wfg over=previous reject MOD-5", missing_edge)])
    );
    let report = check_document(Path::new("fixture.md"), &text);
    assert!(report.failures.is_empty(), "{:?}", report.failures);
    assert_eq!(
        report.verified_rejections,
        BTreeSet::from(["MOD-5".to_owned()])
    );

    let malformed = format!("{text}\n```whitefoot part=../main.wf\n{APP_BODY}```\n");
    let report = check_document(Path::new("fixture.md"), &malformed);
    assert_eq!(report.failures.len(), 1, "{:?}", report.failures);
    assert!(report.failures[0].contains("part= must name a nonempty relative ASCII path"));
    assert!(report.verified_rejections.is_empty());

    let specification = "Rejection: [MOD-5] at the source, payload its location.";
    for (output, failure_count) in [
        ("```whitefoot-output\noutput\n```\n", 1),
        ("```whitefoot-output\n", 2),
    ] {
        let malformed = format!("{text}\n{output}");
        let report = check_document(Path::new("fixture.md"), &malformed);
        assert_eq!(
            report.failures.len(),
            failure_count,
            "{:?}",
            report.failures
        );
        assert!(report.failures[0].contains("actual unattached output"));
        if failure_count == 2 {
            assert!(report.failures[1].contains("expected closing fence"));
        }
        assert_eq!(
            missing_manual_rejections(specification, &report.verified_rejections),
            ["MOD-5"]
        );
    }
}

#[test]
fn an_unclosed_diagnostic_fence_provides_no_rejection_coverage() {
    let source = include_str!("../../../tests/conformance/cases/op5-neg-redundant-proved.wf");
    let info = "whitefoot reject OP-5";
    let example = parse_example(info).expect("valid test fence");
    let input = SourceInput::new(&example.file, source.as_bytes());
    let failure = check(&[input], CompilerLimits::default()).expect_err("OP-5");
    assert_eq!(failure.rule_id(), Some("OP-5"));
    let text = format!(
        "```{info}\n{source}```\n\n```whitefoot-output\n{}\n",
        failure.render(DiagnosticFormat::Text)
    );
    let path = Path::new("fixture.md");
    let closed = check_document(path, &format!("{text}```\n"));
    assert!(closed.failures.is_empty(), "{:?}", closed.failures);
    assert!(closed.verified_rejections.contains("OP-5"));
    let unclosed = check_document(path, &text);
    assert_eq!(unclosed.failures.len(), 1, "{:?}", unclosed.failures);
    assert!(unclosed.failures[0].contains("expected closing fence"));
    assert!(unclosed.verified_rejections.is_empty());
}

#[test]
fn unclosed_example_fences_provide_no_rejection_coverage() {
    let rejected = concat!(
        "fn probe(x: u64) -> result: u64 pure contract {\n",
        "  requires x < 8_u64;\n",
        "} {\n",
        "  if x < 9_u64 {\n",
        "    return 1_u64;\n",
        "  }\n",
        "  return 2_u64;\n",
        "}\n",
    );
    let missing_edge = "pkg::data: [];\npkg::app: [];\n";
    let base = module_program("", GRAPH);
    let changed_app = APP_BODY.replace("return value;", "return 4_u8;");
    let overlay = format!(
        "{base}\nprose\n\n```whitefoot part=modules.wfg over=previous reject MOD-5\n{missing_edge}"
    );
    for (rule, closed, unclosed) in [
        (
            "OP-5",
            format!("```whitefoot reject OP-5\n{rejected}```\n"),
            format!("```whitefoot reject OP-5\n{rejected}"),
        ),
        ("MOD-5", format!("{overlay}```\n"), overlay.clone()),
        (
            "MOD-5",
            format!("{overlay}```\n\n```whitefoot part=app/report.wf\n{changed_app}```\n"),
            format!("{overlay}```\n\n```whitefoot part=app/report.wf\n{changed_app}"),
        ),
    ] {
        let path = Path::new("fixture.md");
        let expected = format!("Rejection: [{rule}] at the source, payload its location.");
        let good = check_document(path, &closed);
        assert!(good.failures.is_empty(), "{:?}", good.failures);
        assert!(missing_manual_rejections(&expected, &good.verified_rejections).is_empty());
        let bad = check_document(path, &unclosed);
        assert_eq!(bad.failures.len(), 1, "{:?}", bad.failures);
        assert!(bad.failures[0].contains("expected closing fence"));
        assert_eq!(
            missing_manual_rejections(&expected, &bad.verified_rejections),
            [rule]
        );
    }
}
