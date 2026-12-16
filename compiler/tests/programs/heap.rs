use super::support::{compile_and_run, compile_program};

#[test]
fn owned_link_cursors_walk_edit_and_reset_lists_and_trees() {
    let llvm = compile_program("owned_link_cursors.wf");
    let output = compile_and_run(&llvm);
    assert!(output.status.success(), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
}

#[test]
fn growable_vector_grows_by_affine_replace_and_runs_its_checks() {
    let llvm = compile_program("growable_vec.wf");
    let output = compile_and_run(&llvm);
    assert!(output.status.success());
    // Length and free slots after reserving 24, capacity after the fill, then
    // length and free slots after reserving 8 [MSR-1].
    assert_eq!(output.stdout, [0, 24, 24, 0, 8]);
    assert!(output.stderr.is_empty());
}

#[test]
fn musttail_consumes_a_deep_heap_linked_sequence() {
    let llvm = compile_program("tail_list.wf");
    let output = compile_and_run(&llvm);
    assert!(output.status.success(), "{output:?}");
    assert!(output.stdout.is_empty());
    assert!(output.stderr.is_empty());
}

#[cfg(target_os = "linux")]
#[test]
fn atomic_block_can_enter_an_endless_loop() {
    use std::io::ErrorKind;
    use std::process::Command;
    use std::time::Duration;

    let program = build_termination_example(
        "atomic-loop.wf",
        br#"fn main(inputs: std::process::Inputs) -> status: std::process::ExitStatus pure waits {
  let argc = std::text::args_count(args: &inputs.args);
  let std::process::Inputs(cwd: directory, handles: factory, ..) = move inputs;
  let std::fs::Directory(read: directory_read, write: directory_write) = move directory;
  std::fs::close_directory_write(factory: &factory, directory: move directory_write);
  std::fs::close_directory(factory: &factory, directory: move directory_read);
  let cell = shared_new::<u64>(value: 0_u64);
  atomic value = &cell {
    set value^ = 1_u64;
    if argc > 1_u64 {
      loop {
      }
    }
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
    );

    let control =
        super::support::run_command(Command::new(program.executable()).env("WF_DRIVERS", "1"));
    assert_eq!(control.status.code(), Some(0), "{control:?}");
    let observed = super::support::output_within(
        Command::new(program.executable()).env("WF_DRIVERS", "1").arg("spin"),
        Duration::from_millis(200),
    );
    assert_eq!(
        observed.expect_err("child still running at deadline").kind(),
        ErrorKind::TimedOut
    );
}

#[cfg(target_os = "linux")]
#[test]
fn recursion_can_enter_a_freshly_written_child() {
    use std::io::ErrorKind;
    use std::process::Command;
    use std::time::Duration;

    let program = build_termination_example(
        "fresh-child.wf",
        br#"enum Tree {
  Leaf();
  Branch(left: Box<Tree>, right: Box<Tree>);
}

fn leaf() -> result: Box<Tree> pure {
  let seed = Tree::Leaf();
  let boxed = box_new::<Tree>(value: move seed);
  return move boxed;
}

fn grow(tree: &Box<Tree>, bounded: Bool, remaining: u64) -> result: unit writes(tree) {
  let next = remaining;
  if bounded {
    if remaining == 0_u64 {
      return unit;
    }
    set next = remaining - 1_u64;
  }
  let left = leaf();
  let right = leaf();
  set tree^.inner = Tree::Branch(left: move left, right: move right);
  match tree^.inner {
    Leaf() => {
      return unit;
    }
    Branch(left: child, right: unused) => {
      return musttail grow(tree: child, bounded: bounded, remaining: next);
    }
  }
}

fn main(inputs: std::process::Inputs) -> status: std::process::ExitStatus pure waits {
  let argc = std::text::args_count(args: &inputs.args);
  let std::process::Inputs(cwd: directory, handles: factory, ..) = move inputs;
  let std::fs::Directory(read: directory_read, write: directory_write) = move directory;
  std::fs::close_directory_write(factory: &factory, directory: move directory_write);
  std::fs::close_directory(factory: &factory, directory: move directory_read);
  let bounded = argc == 1_u64;
  let tree = leaf();
  grow(tree: &tree, bounded: bounded, remaining: 8_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
    );

    let mut command = Command::new("prlimit");
    command.args(["--as=1207959552", "--core=0", "--"]);
    command.arg(program.executable()).env("WF_DRIVERS", "1");
    let control = super::support::run_command(&mut command);
    assert_eq!(control.status.code(), Some(0), "{control:?}");
    let observed = super::support::output_within(command.arg("grow"), Duration::from_millis(200));
    match observed {
        Err(error) => assert_eq!(error.kind(), ErrorKind::TimedOut, "{error}"),
        Ok(output) => {
            assert!(!output.status.success(), "{output:?}");
            assert_eq!(output.stderr, b"{\"resource\":\"heap\"}\n", "{output:?}");
        }
    }
}

#[cfg(target_os = "linux")]
fn build_termination_example(name: &str, source: &[u8]) -> super::support::CompiledProgram {
    let llvm = whitefoot::compile(
        &[whitefoot::SourceInput::new(name, source)],
        whitefoot::CompilerLimits::default(),
    )
    .expect("research witness must compile under the active rules");
    super::support::build_program(&crate::support::sanitized(llvm))
}

#[test]
fn a_mutually_recursive_walk_sharing_its_borrows_matches_its_loop() {
    let llvm = compile_program("shared_environment.wf");
    let output = compile_and_run(&llvm);
    assert!(output.status.success(), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
}

#[test]
fn byte_string_builds_searches_and_publishes_its_report() {
    let llvm = compile_program("byte_string.wf");
    let output = compile_and_run(&llvm);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"length=43 brown=10 cat=none\n");
    assert!(output.stderr.is_empty());
}

#[test]
fn a_borrowed_match_binder_passed_on_after_a_read_or_a_write_passes_its_field() {
    let llvm = compile_program("borrowed_binders.wf");
    let output = compile_and_run(&llvm);
    assert!(output.status.success(), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
}
