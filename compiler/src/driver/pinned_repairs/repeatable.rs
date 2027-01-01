//! The repairs of a call, a write or a release that evaluating it again would not repeat, in a
//! repeatable function, in an atomic statement's guard and at a binding, pinned with the programs
//! they produce [REP-1, SHARE-2, FN-4].

use super::RepairPair;

pub(super) const REPEATABLE: &[RepairPair] = &[
    // [SHARE-2, REP-1] a guard's callee that only lacks the word.
    RepairPair {
        name: "atomic-guard-unmarked.wf",
        rejected: br#"fn positive(count: &u64) -> result: Bool reads(count) {
  return count^ > 0_u64;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let cell = shared_new::<u64>(value: 1_u64);
  atomic count = &cell when positive(count: count) {
    set count^ = 0_u64;
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "SHARE-2",
        sentences: &[
            "]: AtomicGuardNotRepeatable\n",
            "\n  mechanical_fix: declare `repeatable` after the callee's effect row, when its body calls only repeatable functions and makes, moves out of and releases no storage; or move the call into the atomic block and test its result there if the statement need not wait for it; or, to wait for a time, wait for the time outside the guard: call `std::time::sleep_until` with the deadline before the statement, or spawn a context that sleeps until the deadline and then fires a cancellation source, and give the statement a target on that source's `cancel_state` whose `fired` the guard reads\n",
        ],
        repaired: &[
            // Declared.
            br#"fn positive(count: &u64) -> result: Bool reads(count) repeatable {
  return count^ > 0_u64;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let cell = shared_new::<u64>(value: 1_u64);
  atomic count = &cell when positive(count: count) {
    set count^ = 0_u64;
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
            // Tested in the block.
            br#"fn positive(count: &u64) -> result: Bool reads(count) {
  return count^ > 0_u64;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let cell = shared_new::<u64>(value: 1_u64);
  atomic count = &cell {
    if positive(count: count) {
      set count^ = 0_u64;
    }
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    // [SHARE-2] an unmarked callee that also writes the state.
    RepairPair {
        name: "atomic-guard-unmarked-writes.wf",
        rejected: br#"fn claim(count: &u64) -> result: Bool writes(count) {
  let free = count^ > 0_u64;
  set count^ = 0_u64;
  return free;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let cell = shared_new::<u64>(value: 1_u64);
  atomic count = &cell when claim(count: count) {
    set count^ = 2_u64;
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "SHARE-2",
        sentences: &[
            "]: AtomicGuardNotRepeatable\n",
            "\n  mechanical_fix: make the update in the block, and have the guard read the state itself or call a repeatable function whose row writes nothing; or, to wait for a time, wait for the time outside the guard: call `std::time::sleep_until` with the deadline before the statement, or spawn a context that sleeps until the deadline and then fires a cancellation source, and give the statement a target on that source's `cancel_state` whose `fired` the guard reads\n",
        ],
        repaired: &[
            // The guard reads the state itself.
            br#"fn main() -> status: std::process::ExitStatus pure waits {
  let cell = shared_new::<u64>(value: 1_u64);
  atomic count = &cell when count^ > 0_u64 {
    set count^ = 0_u64;
    set count^ = 2_u64;
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
            // The guard calls a repeatable reader.
            br#"fn positive(count: &u64) -> result: Bool reads(count) repeatable {
  return count^ > 0_u64;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let cell = shared_new::<u64>(value: 1_u64);
  atomic count = &cell when positive(count: count) {
    set count^ = 0_u64;
    set count^ = 2_u64;
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    // [SHARE-2, PRE-2] an unmarked callee that writes the clock it reads.
    RepairPair {
        name: "atomic-guard-writes-a-clock.wf",
        rejected: br#"struct Progress {
  n: u64;
}

fn reached(clock: &std::time::Clock, deadline: std::time::Instant) -> result: Bool writes(clock) {
  let reading = std::time::now(clock: clock);
  return std::time::instant_reached(deadline: deadline, instant: reading);
}

fn main(inputs: std::process::Inputs) -> status: std::process::ExitStatus pure waits {
  let std::process::Inputs(cwd: directory, handles: factory, clock: clock, ..) = move inputs;
  let std::fs::Directory(read: directory_read, write: directory_write) = move directory;
  std::fs::close_directory_write(factory: &factory, directory: move directory_write);
  std::fs::close_directory(factory: &factory, directory: move directory_read);
  let start = std::time::now(clock: &clock);
  let deadline = std::time::instant_after(instant: start, nanoseconds: 1000000_u64);
  let initial = Progress(n: 0_u64);
  let state = shared_new::<Progress>(value: initial);
  atomic g = &state when reached(clock: &clock, deadline: deadline) {
    set g^.n = 1_u64;
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "SHARE-2",
        sentences: &[
            "]: AtomicGuardNotRepeatable\n",
            "\n  mechanical_fix: make the update in the block, and have the guard read the state itself or call a repeatable function whose row writes nothing; or, to wait for a time, wait for the time outside the guard: call `std::time::sleep_until` with the deadline before the statement, or spawn a context that sleeps until the deadline and then fires a cancellation source, and give the statement a target on that source's `cancel_state` whose `fired` the guard reads\n",
        ],
        repaired: &[
            // Slept until the deadline.
            br#"struct Progress {
  n: u64;
}

fn main(inputs: std::process::Inputs) -> status: std::process::ExitStatus pure waits {
  let std::process::Inputs(cwd: directory, handles: factory, clock: clock, ..) = move inputs;
  let std::fs::Directory(read: directory_read, write: directory_write) = move directory;
  std::fs::close_directory_write(factory: &factory, directory: move directory_write);
  std::fs::close_directory(factory: &factory, directory: move directory_read);
  let start = std::time::now(clock: &clock);
  let deadline = std::time::instant_after(instant: start, nanoseconds: 1000000_u64);
  let never = std::time::cancel_never();
  std::time::sleep_until(deadline: deadline, cancel: &never);
  std::time::close_cancel_watch(watch: move never);
  let initial = Progress(n: 0_u64);
  let state = shared_new::<Progress>(value: initial);
  atomic g = &state {
    set g^.n = 1_u64;
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
            // Woken by a cancellation.
            include_bytes!(
                "../../../../tests/conformance/cases/share-run-guard-deadline-through-a-cancel-watch.wf"
            ),
        ],
    },
    // [REP-1] a call of a function that only lacks the word.
    RepairPair {
        name: "repeatable-calls-an-unmarked-function.wf",
        rejected: br#"fn above(count: u64) -> result: Bool pure {
  return count > 0_u64;
}

fn positive(count: &u64) -> result: Bool reads(count) repeatable {
  return above(count: count^);
}

fn main() -> status: std::process::ExitStatus pure waits {
  let cell = shared_new::<u64>(value: 1_u64);
  atomic count = &cell when positive(count: count) {
    set count^ = 0_u64;
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REP-1",
        sentences: &[
            "]: NotRepeatable\n",
            "\n  mechanical_fix: declare `repeatable` after the callee's effect row, when its body calls only repeatable functions and makes, moves out of and releases no storage\n",
        ],
        repaired: &[
            // Declared.
            br#"fn above(count: u64) -> result: Bool pure repeatable {
  return count > 0_u64;
}

fn positive(count: &u64) -> result: Bool reads(count) repeatable {
  return above(count: count^);
}

fn main() -> status: std::process::ExitStatus pure waits {
  let cell = shared_new::<u64>(value: 1_u64);
  atomic count = &cell when positive(count: count) {
    set count^ = 0_u64;
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    // [REP-1] storage of the heap.
    RepairPair {
        name: "repeatable-allocates.wf",
        rejected: br#"fn room() -> result: Bool pure repeatable {
  let scratch = box_slots_new::<u8>(capacity: 8_u64);
  return scratch.inner.len == 0_u64;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let cell = shared_new::<u64>(value: 1_u64);
  atomic count = &cell when room() {
    set count^ = 0_u64;
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REP-1",
        sentences: &[
            "]: NotRepeatable\n",
            "\n  mechanical_fix: read data that already exists, or do this in a function that does not declare `repeatable`, outside the guard, and pass the result to this one\n",
        ],
        repaired: &[
            // It reads storage that exists.
            br#"fn room(scratch: &Box<Slots<u8>>) -> result: Bool reads(scratch) repeatable {
  return scratch^.inner.len == 0_u64;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let scratch = box_slots_new::<u8>(capacity: 8_u64);
  let cell = shared_new::<u64>(value: 1_u64);
  atomic count = &cell when room(scratch: &scratch) {
    set count^ = 0_u64;
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
            // Another function allocates before the statement.
            br#"fn filled_scratch() -> result: u64 pure {
  let scratch = box_slots_new::<u8>(capacity: 8_u64);
  return scratch.inner.len;
}

fn room(filled: u64) -> result: Bool pure repeatable {
  return filled == 0_u64;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let filled = filled_scratch();
  let cell = shared_new::<u64>(value: 1_u64);
  atomic count = &cell when room(filled: filled) {
    set count^ = 0_u64;
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    // [REP-1, WIN-3] a payload move that leaves a box behind, with no box opened.
    RepairPair {
        name: "repeatable-leaves-a-payload-behind.wf",
        rejected: include_bytes!(
            "../../../../tests/conformance/cases/rep1-neg-a-payload-move-releases-its-sibling.wf"
        ),
        rule: "REP-1",
        sentences: &[
            "]: NotRepeatable\n",
            "\n  operation: a release of `Box<u64>`, which frees storage or ends a handle\n",
            "\n  mechanical_fix: read data that already exists, or do this in a function that does not declare `repeatable`, outside the guard, and pass the result to this one\n",
        ],
        repaired: &[
            // Done in a function that does not declare it.
            br#"enum Both {
  Pair(first: Box<u64>, second: Box<u64>);
}

fn first_of(both: Both) -> result: Box<u64> pure {
  match &both {
    Pair(..) => {
      let one = move both.Pair.first;
      return move one;
    }
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    // [REP-1] a value the host gives.
    RepairPair {
        name: "repeatable-asks-the-host.wf",
        rejected: br#"fn web(address: &std::net::SocketAddress) -> result: Bool reads(address) repeatable {
  let port = std::net::socket_address_port(address: address);
  return port == 80_u16;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let address = std::net::socket_address_v4(a: 127_u8, b: 0_u8, c: 0_u8, d: 1_u8, port: 80_u16);
  let cell = shared_new::<u64>(value: 1_u64);
  atomic count = &cell when web(address: &address) {
    set count^ = 0_u64;
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REP-1",
        sentences: &[
            "]: NotRepeatable\n",
            "\n  mechanical_fix: call the host function before the statement whose guard needs the value, and pass the value to the repeatable function\n",
        ],
        repaired: &[
            br#"fn web(port: u16) -> result: Bool pure repeatable {
  return port == 80_u16;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let address = std::net::socket_address_v4(a: 127_u8, b: 0_u8, c: 0_u8, d: 1_u8, port: 80_u16);
  let port = std::net::socket_address_port(address: &address);
  let cell = shared_new::<u64>(value: 1_u64);
  atomic count = &cell when web(port: port) {
    set count^ = 0_u64;
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    // [REP-1, SHARE-3] a decision cell.
    RepairPair {
        name: "repeatable-reads-a-cell.wf",
        rejected: br#"fn is_open(cell: &DecisionCell) -> result: Bool reads(cell) repeatable {
  let seen = decision_cell_read(cell: cell);
  let open = Open();
  return seen == open;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let verdict = decision_cell_new();
  let cell = shared_new::<u64>(value: 1_u64);
  atomic count = &cell when is_open(cell: &verdict) {
    set count^ = 0_u64;
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REP-1",
        sentences: &[
            "]: NotRepeatable\n",
            "\n  mechanical_fix: take the cell out of the repeatable function and read or claim it in the atomic statement's block, keeping what a guard waits on in the state of a shared object\n",
        ],
        repaired: &[
            br#"fn main() -> status: std::process::ExitStatus pure waits {
  let verdict = decision_cell_new();
  let cell = shared_new::<u64>(value: 1_u64);
  atomic count = &cell when count^ > 0_u64 {
    let seen = decision_cell_read(cell: &verdict);
    let open = Open();
    if seen == open {
      set count^ = 0_u64;
    }
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    // [REP-1, PRE-2] a clock.
    RepairPair {
        name: "repeatable-reads-a-clock.wf",
        rejected: br#"struct Progress {
  n: u64;
}

fn passed(clock: &std::time::WallClock, deadline: i64) -> result: Bool reads(clock) repeatable {
  let reading = std::time::unix_nanoseconds(clock: clock);
  return reading >= deadline;
}

fn main(inputs: std::process::Inputs) -> status: std::process::ExitStatus pure waits {
  let std::process::Inputs(cwd: directory, handles: factory, wall_clock: wall, ..) = move inputs;
  let std::fs::Directory(read: directory_read, write: directory_write) = move directory;
  std::fs::close_directory_write(factory: &factory, directory: move directory_write);
  std::fs::close_directory(factory: &factory, directory: move directory_read);
  let initial = Progress(n: 0_u64);
  let state = shared_new::<Progress>(value: initial);
  atomic g = &state when passed(clock: &wall, deadline: 0_i64) {
    set g^.n = 1_u64;
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REP-1",
        sentences: &[
            "]: NotRepeatable\n",
            "\n  mechanical_fix: wait for the time outside the guard: call `std::time::sleep_until` with the deadline before the statement, or spawn a context that sleeps until the deadline and then fires a cancellation source, and give the statement a target on that source's `cancel_state` whose `fired` the guard reads\n",
        ],
        repaired: &[
            // Slept until the deadline.
            br#"struct Progress {
  n: u64;
}

fn main(inputs: std::process::Inputs) -> status: std::process::ExitStatus pure waits {
  let std::process::Inputs(cwd: directory, handles: factory, clock: clock, ..) = move inputs;
  let std::fs::Directory(read: directory_read, write: directory_write) = move directory;
  std::fs::close_directory_write(factory: &factory, directory: move directory_write);
  std::fs::close_directory(factory: &factory, directory: move directory_read);
  let start = std::time::now(clock: &clock);
  let deadline = std::time::instant_after(instant: start, nanoseconds: 1000000_u64);
  let never = std::time::cancel_never();
  std::time::sleep_until(deadline: deadline, cancel: &never);
  std::time::close_cancel_watch(watch: move never);
  let initial = Progress(n: 0_u64);
  let state = shared_new::<Progress>(value: initial);
  atomic g = &state {
    set g^.n = 1_u64;
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
            // Woken by a cancellation.
            include_bytes!(
                "../../../../tests/conformance/cases/share-run-guard-deadline-through-a-cancel-watch.wf"
            ),
        ],
    },
    // [FN-4, REP-1] a supplied function without the promise its formal makes.
    RepairPair {
        name: "binding-lacks-repeatable.wf",
        rejected: br#"interface Check {
  fn ready(count: &u64) -> result: Bool reads(count) repeatable;
}

fn positive(count: &u64) -> result: Bool reads(count) {
  return count^ > 0_u64;
}

binding Positive : Check {
  ready = positive;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "FN-4",
        sentences: &[
            "]: BehaviorArgumentMismatch\n",
            "\n  mechanical_fix: supply a function that declares `repeatable` after its effect row, or remove `repeatable` from the formal\n",
        ],
        repaired: &[
            // The supplied function declares it.
            br#"interface Check {
  fn ready(count: &u64) -> result: Bool reads(count) repeatable;
}

fn positive(count: &u64) -> result: Bool reads(count) repeatable {
  return count^ > 0_u64;
}

binding Positive : Check {
  ready = positive;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            // The formal does not ask for it.
            br#"interface Check {
  fn ready(count: &u64) -> result: Bool reads(count);
}

fn positive(count: &u64) -> result: Bool reads(count) {
  return count^ > 0_u64;
}

binding Positive : Check {
  ready = positive;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
];
