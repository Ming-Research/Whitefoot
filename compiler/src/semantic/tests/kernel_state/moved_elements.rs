//! [OP-10, OP-17, STATE-3] what the storage rows leave of the windows they
//! write, each value decided for every small assignment of its subscripts and
//! lengths: the measures after each row, and the elements `append` and
//! `split_off` move, through references of one place and of several.

use super::*;
use crate::IrOperation;
use crate::ir::IrIntegerOperation;

/// The integer `value` is where each join of `arms` was reached by its arm and
/// the test's own values are `env`, the exact `+`, `-` and `%` rows computed.
fn number(
    state: &State<'_>,
    value: ValueId,
    arms: &[(IrBlockId, usize)],
    env: &[(ValueId, i128)],
) -> i128 {
    let value = decided(state, value, arms, env);
    match state.node(value) {
        Node::Sum { terms, constant } if !env.iter().any(|(known, _)| *known == value) => {
            terms
                .iter()
                .map(|(term, coefficient)| {
                    number(state, *term, arms, env)
                        * coefficient.small().expect("a small coefficient")
                })
                .sum::<i128>()
                + constant.small().expect("a small constant")
        }
        Node::Operation { operands, .. }
            if operands.len() == 2 && !env.iter().any(|(known, _)| *known == value) =>
        {
            let Some(IrOperation::Integer { operation, .. }) = state.row(value) else {
                panic!("{:?} is no integer row", state.row(value));
            };
            let [left, right] =
                [operands[0], operands[1]].map(|operand| number(state, operand, arms, env));
            match operation {
                IrIntegerOperation::AddExact => left + right,
                IrIntegerOperation::SubtractExact => left - right,
                IrIntegerOperation::RemainderExact => left % right,
                other => panic!("no row of the test: {other:?}"),
            }
        }
        _ => evaluate(state, value, env),
    }
}

/// The value `root` holds at `path` at `point`.
fn held(state: &mut State<'_>, point: Point, root: IrRootId, path: &[Step]) -> ValueId {
    state
        .value_at(point, root, path)
        .expect("a value")
        .expect("the root holds a value")
}

const LENGTH: Step = Step::Measure(CheckedMeasure::Length);
const CAPACITY: Step = Step::Measure(CheckedMeasure::Capacity);

/// [OP-10, OP-13, OP-17] the length of each window a row writes, and the
/// capacity a growth names, are what the row's Result cells compute from the
/// lengths before the call and its arguments: `x` is the first window's
/// length, `y` the second's and `i` the scalar argument.
#[test]
fn each_storage_row_leaves_the_measures_its_result_cells_give() {
    type After = fn(i128, i128, i128) -> i128;
    let kept: After = |x, _, _| x;
    let more: After = |x, _, _| x + 1;
    let less: After = |x, _, _| x - 1;
    let second: After = |_, y, _| y;
    let room = "requires x^.len < x^.cap;";
    let filled = "requires x^.len > 0_u64;";
    let slots = "Slots<u64, 8>";
    let ring = "Ring<u64, 8>";
    let rows: [(&str, &str, &str, After, After); 9] = [
        (slots, room, "place_back(window: x, value: i)", more, second),
        (
            slots,
            filled,
            "let gone = take_back(window: x)",
            less,
            second,
        ),
        (ring, room, "place_front(window: x, value: i)", more, second),
        (
            ring,
            filled,
            "let gone = take_front(window: x)",
            less,
            second,
        ),
        (
            slots,
            "requires i <= x^.len;\n  requires x^.len < x^.cap;",
            "insert_at(window: x, index: i, value: 5_u64)",
            more,
            second,
        ),
        (
            slots,
            "requires i < x^.len;",
            "let gone = remove_at(window: x, index: i)",
            less,
            second,
        ),
        (
            slots,
            "requires y^.len <= x^.cap - x^.len;",
            "append(destination: x, source: y)",
            |x, y, _| x + y,
            |_, _, _| 0,
        ),
        (
            slots,
            "requires i <= x^.len;\n  requires x^.len - i <= y^.cap - y^.len;",
            "split_off(source: x, index: i, destination: y)",
            |_, _, i| i,
            |x, y, i| x + y - i,
        ),
        (
            slots,
            "requires i <= 9_u64;",
            "clear(window: x)",
            |_, _, _| 0,
            second,
        ),
    ];
    for (window, contract, call, first, other) in rows {
        let effects = if call.contains(": y") {
            "writes(x), writes(y)"
        } else {
            "reads(y.len), writes(x)"
        };
        let items = format!(
            "fn turn(x: &{window}, y: &{window}, i: u64) -> result: u64 {effects} contract {{\n  {contract}\n}} {{\n  let seen = y^.len;\n  {call};\n  return i;\n}}\n"
        );
        with_state_of(&items, "turn", |form, state| {
            let roots =
                ["x", "y"].map(|name| root(&form.form, storage(parameter(&form.function, name))));
            let argument = parameter_value(form, state, "i");
            let (before, after) = (call_point(&form.form), after_call(&form.form));
            let lengths = roots.map(|root| {
                (
                    held(state, before, root, &[LENGTH]),
                    held(state, after, root, &[LENGTH]),
                )
            });
            for env in [[3, 2, 1], [5, 0, 4], [1, 6, 1]] {
                let [x, y, i] = env;
                let env = [(lengths[0].0, x), (lengths[1].0, y), (argument, i)];
                assert_eq!(
                    number(state, lengths[0].1, &[], &env),
                    first(x, y, i),
                    "{call}: x is {:?}",
                    state.node(lengths[0].1)
                );
                assert_eq!(
                    number(state, lengths[1].1, &[], &env),
                    other(x, y, i),
                    "{call}: y is {:?}",
                    state.node(lengths[1].1)
                );
            }
            assert_eq!(state.validate(), Ok(()));
        });
    }
    for (window, row) in [("Slots", "grow"), ("Paged", "grow_paged")] {
        let items = format!(
            "fn turn(x: &Box<{window}<u64>>, i: u64) -> result: u64 writes(x) contract {{\n  requires i >= x^.inner.cap;\n}} {{\n  {row}(cell: x, capacity: i);\n  return i;\n}}\n"
        );
        with_state_of(&items, "turn", |form, state| {
            let cell = root(&form.form, storage(parameter(&form.function, "x")));
            let argument = parameter_value(form, state, "i");
            let (before, after) = (call_point(&form.form), after_call(&form.form));
            let lengths =
                [before, after].map(|point| held(state, point, cell, &[Step::Deref, LENGTH]));
            assert_eq!(
                held(state, after, cell, &[Step::Deref, CAPACITY]),
                argument,
                "{row}'s capacity"
            );
            let env = [(lengths[0], 3)];
            assert_eq!(
                number(state, lengths[1], &[], &env),
                kept(3, 0, 0),
                "{row}'s length"
            );
            assert_eq!(state.validate(), Ok(()));
        });
    }
}

/// [OP-10, OP-17] the head a front row turns a ring to is `%` at the operands
/// its Result value cell names, whether the capacity is a constant, the
/// ring's own at run time or a const generic; the turn the other way differs
/// at each head tried.
#[test]
fn a_front_row_turns_the_head_as_its_result_cell_states() {
    for (generic, ring, window, below, capacities) in [
        ("", "Ring<u64, 4>", "x", &[][..], &[4][..]),
        (
            "",
            "Box<Ring<u64>>",
            "&x^.inner",
            &[Step::Deref],
            &[3, 4, 7],
        ),
        ("<const n: u64>", "Ring<u64, n>", "x", &[], &[3, 4, 7]),
    ] {
        let place = window.trim_start_matches('&');
        let place = if below.is_empty() {
            format!("{place}^")
        } else {
            place.to_owned()
        };
        for (contract, call, step) in [
            (
                format!("{place}.len < {place}.cap"),
                format!("place_front(window: {window}, value: 5_u64)"),
                -1,
            ),
            (
                format!("{place}.len > 0_u64"),
                format!("let gone = take_front(window: {window})"),
                1,
            ),
        ] {
            let items = format!(
                "fn turn{generic}(x: &{ring}) -> result: unit writes(x) contract {{\n  requires {contract};\n}} {{\n  {call};\n  return unit;\n}}\n"
            );
            with_state_of(&items, "turn", |form, state| {
                let x = root(&form.form, storage(parameter(&form.function, "x")));
                let measured = |measure| [below, &[Step::Measure(measure)]].concat();
                let (before, after) = (call_point(&form.form), after_call(&form.form));
                let head = held(state, before, x, &measured(CheckedMeasure::Head));
                let capacity = held(state, before, x, &measured(CheckedMeasure::Capacity));
                let turned = held(state, after, x, &measured(CheckedMeasure::Head));
                for size in capacities {
                    for start in 0..*size {
                        let env = [(head, start), (capacity, *size)];
                        let found = number(state, turned, &[], &env);
                        assert_eq!(
                            found,
                            (start + step + size) % size,
                            "{call} on {ring}, head {start} of {size}: {:?}",
                            state.node(turned)
                        );
                        assert_ne!(
                            found,
                            (start - step + size) % size,
                            "{call} on {ring}, head {start} of {size}"
                        );
                    }
                }
                assert_eq!(state.validate(), Ok(()));
            });
        }
    }
}

const TRIO: &str =
    "struct Trio {\n  low: Slots<u64, 8>;\n  high: Slots<u64, 8>;\n  spare: Slots<u64, 8>;\n}\n\n";

/// A function that appends the window `source` to the window `destination` of
/// `trio` where there is room, `picked` being the low window or the high one.
fn appending(destination: &str, source: &str) -> String {
    format!(
        "{TRIO}fn turn(trio: &Trio, flag: Bool, k: u64) -> result: u64 writes(trio) {{\n  let picked = if flag {{\n    give &trio^.low;\n  }} else {{\n    give &trio^.high;\n  }}\n  let room = {destination}.cap - {destination}.len;\n  if {source}.len <= room {{\n    append(destination: {}, source: {});\n  }}\n  return k;\n}}\n",
        referent(destination),
        referent(source)
    )
}

/// The reference argument whose referent is `place`.
fn referent(place: &str) -> String {
    place
        .strip_suffix('^')
        .map_or_else(|| format!("&{place}"), ToOwned::to_owned)
}

/// The one join that decides any of `values`.
fn the_join(state: &State<'_>, values: &[ValueId]) -> IrBlockId {
    let mut joins = Vec::new();
    for value in values {
        joins_of(state, *value, &mut joins);
    }
    let [join] = joins[..] else {
        panic!(
            "one join: {:?}",
            values
                .iter()
                .map(|value| state.node(*value).clone())
                .collect::<Vec<_>>()
        );
    };
    join
}

/// [REF-1, OP-10, STATE-3] `append` of the window a reference two arms bound
/// names, to a window of the same root: under each arm slot `k` of the
/// destination is its own below its old length, and past it the element of the
/// window that arm names.
#[test]
fn append_from_a_joined_reference_carries_the_elements_of_the_window_it_names() {
    with_state_of(
        &appending("trio^.spare", "picked^"),
        "turn",
        |kept, state| {
            let trio = root(&kept.form, storage(parameter(&kept.function, "trio")));
            let k = parameter_value(kept, state, "k");
            let (before, after) = (call_point(&kept.form), after_call(&kept.form));
            let [low, high, spare] = [0, 1, 2].map(Step::Field);
            let lengths =
                [low, high, spare].map(|window| held(state, before, trio, &[window, LENGTH]));
            let slot = held(state, after, trio, &[spare, Step::Index(k)]);
            let join = the_join(state, &[slot]);
            let left = [0, 1].map(|arm| {
                let mut from = Vec::new();
                for length in 0..3_i128 {
                    for position in 0..5_i128 {
                        let env = [(k, position), (lengths[2], length)];
                        let value = decided(state, slot, &[(join, arm)], &env);
                        let found = [low, high, spare]
                            .map(|window| entry_slot(state, value, trio, &[window], &env));
                        let source = if position < length { 2 } else { 0 };
                        if position < length {
                            assert_eq!(
                                found,
                                [None, None, Some(position)],
                                "{length} held, k = {position}"
                            );
                        } else {
                            let moved = Some(position - length);
                            assert!(
                                found == [moved, None, None] || found == [None, moved, None],
                                "{length} held, k = {position}: {found:?}"
                            );
                            from.push(found[source].is_some());
                        }
                    }
                }
                from
            });
            assert!(
                left.iter()
                    .all(|from| from.windows(2).all(|pair| pair[0] == pair[1])),
                "{left:?}"
            );
            assert_ne!(left[0][0], left[1][0], "each arm's window is another");
            let length = held(state, after, trio, &[spare, LENGTH]);
            let env = [(lengths[0], 1), (lengths[1], 2), (lengths[2], 4)];
            let mut totals = [0, 1].map(|arm| number(state, length, &[(join, arm)], &env));
            totals.sort_unstable();
            assert_eq!(totals, [5, 6], "the length is {:?}", state.node(length));
            assert_eq!(state.validate(), Ok(()));
        },
    );
}

/// [REF-1, OP-10, STATE-3] `append` to the window a reference two arms bound
/// names, from a window of the same root: under each arm the window it names
/// takes the source's elements past its own old length, and the other one
/// keeps every element and its length.
#[test]
fn append_to_a_joined_reference_moves_the_elements_to_the_window_it_names_alone() {
    with_state_of(
        &appending("picked^", "trio^.spare"),
        "turn",
        |kept, state| {
            let trio = root(&kept.form, storage(parameter(&kept.function, "trio")));
            let k = parameter_value(kept, state, "k");
            let (before, after) = (call_point(&kept.form), after_call(&kept.form));
            let windows = [0, 1].map(Step::Field);
            let spare = Step::Field(2);
            let lengths = [windows[0], windows[1], spare]
                .map(|window| held(state, before, trio, &[window, LENGTH]));
            let slots = windows.map(|window| held(state, after, trio, &[window, Step::Index(k)]));
            let renewed = windows.map(|window| held(state, after, trio, &[window, LENGTH]));
            let join = the_join(state, &slots);
            let mut named = Vec::new();
            for arm in [0, 1] {
                let arms = [(join, arm)];
                let taken = [0, 1].map(|window| {
                    let env = [(k, 7), (lengths[0], 2), (lengths[1], 2), (lengths[2], 3)];
                    entry_slot(
                        state,
                        decided(state, slots[window], &arms, &env),
                        trio,
                        &[spare],
                        &env,
                    )
                    .is_some()
                });
                named.push(taken);
                for (window, taken) in taken.into_iter().enumerate() {
                    for length in 0..3_i128 {
                        for position in 0..5_i128 {
                            let env = [
                                (k, position),
                                (lengths[window], length),
                                (lengths[1 - window], 2),
                                (lengths[2], 3),
                            ];
                            let value = decided(state, slots[window], &arms, &env);
                            let (from, slot) = if taken && position >= length {
                                (spare, position - length)
                            } else {
                                (windows[window], position)
                            };
                            assert_eq!(
                                entry_slot(state, value, trio, &[from], &env),
                                Some(slot),
                                "arm {arm}, window {window}, {length} held, k = {position}: {:?}",
                                state.node(value)
                            );
                            let total = number(state, renewed[window], &arms, &env);
                            assert_eq!(
                                total,
                                if taken { length + 3 } else { length },
                                "arm {arm}, window {window}'s length"
                            );
                        }
                    }
                }
            }
            named.sort_unstable();
            assert_eq!(
                named,
                [[false, true], [true, false]],
                "each arm moves to the window it names"
            );
            assert_eq!(state.validate(), Ok(()));
        },
    );
}

/// [REF-4, OP-10] an element of a slice of the destination, and a run of it
/// that starts past the elements it held, are the elements of its slots.
#[test]
fn a_slice_of_the_destination_holds_the_moved_elements_of_its_slots() {
    let items = "fn turn(x: &Slots<u64, 8>, y: &Slots<u64, 8>, i: u64, j: u64, k: u64) -> result: u64 writes(x), writes(y) contract {\n  requires y^.len <= x^.cap - x^.len;\n} {\n  append(destination: x, source: y);\n  return k;\n}\n";
    with_state_of(items, "turn", |kept, state| {
        let [x, y] =
            ["x", "y"].map(|name| root(&kept.form, storage(parameter(&kept.function, name))));
        let [i, j, k] = ["i", "j", "k"].map(|name| parameter_value(kept, state, name));
        let filled = held(state, call_point(&kept.form), x, &[LENGTH]);
        let slot = held(
            state,
            after_call(&kept.form),
            x,
            &[Step::Range { start: i, end: j }, Step::Index(k)],
        );
        for length in 0..4_i128 {
            for start in 0..3_i128 {
                for position in 0..3_i128 {
                    let env = [(i, start), (j, 6), (k, position), (filled, length)];
                    let value = under(state, slot, &env);
                    let at = start + position;
                    let (from, slot) = if at < length {
                        (x, at)
                    } else {
                        (y, at - length)
                    };
                    let found = match state.node(value) {
                        Node::Entry { path, .. }
                            if matches!(path.first(), Some(Step::Range { .. })) =>
                        {
                            Some(
                                start
                                    + entry_subscripts(state, value, from, &env).expect("a slot")
                                        [0],
                            )
                        }
                        _ => entry_slot(state, value, from, &[], &env),
                    };
                    assert_eq!(
                        found,
                        Some(slot),
                        "{length} held, slot {position} from {start}: {:?}",
                        state.node(value)
                    );
                }
            }
        }
        assert_eq!(state.validate(), Ok(()));
    });
}
