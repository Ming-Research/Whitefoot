//! [PAR-4, PAR-2] which accesses accumulate a cell and let two iterations
//! overlap, including when two written places may name the same cell.

use super::{MAIN, concrete, concrete_of, function, judged, kind, only_loop, report};

/// `look` reads its referent and gives it back.
const LOOK: &str = "fn look(value: &u64) -> result: u64 reads(value) {
  return value^;
}

";

/// `bump` changes its referent and gives nothing of it back.
const BUMP: &str = "fn bump(value: &u64) -> result: unit writes(value) {
  set value^ = value^ +wrap 1_u64;
  return unit;
}

";

/// A loop named `name` whose iterations run `body` with two subscripts `x`
/// and `y` of `hist`, which nothing tells apart.
fn updates(name: &str, body: &str) -> String {
    let used = |place: &str| body.contains(&format!("{place}^"));
    let mut row = vec!["reads(a)", "reads(b)"];
    row.extend(used("g").then_some("reads(g)"));
    row.extend(used("out").then_some("writes(out)"));
    let body = body
        .lines()
        .map(|line| format!("        {line}\n"))
        .collect::<String>();
    format!(
        "fn {name}(a: &[u64], b: &[u64], g: &[Bool], out: &[u64]) -> result: u64 {} contract {{\n  requires b^.len == a^.len;\n  requires g^.len == a^.len;\n  requires out^.len == a^.len;\n}} {{\n  let hist = array_filled::<u64, 8>(value: 0_u64);\n  let count = a^.len;\n  for (k in 0_u64..count) {{\n    let x = a^[k];\n    let y = b^[k];\n    if x < 8_u64 {{\n      if y < 8_u64 {{\n{body}      }}\n    }}\n  }}\n  return hist[0_u64];\n}}\n",
        row.join(", ")
    )
}

/// Checks the verdict of the outermost loop of each of `cases`, the first the
/// report lists, against `expected`.
fn each(cases: &[(&str, &str)], expected: bool) {
    let source = cases
        .iter()
        .map(|(name, body)| updates(name, body))
        .collect::<Vec<_>>()
        .join("\n");
    let (outcome, groups) = judged(&format!("{LOOK}{BUMP}{source}{MAIN}"));
    assert_eq!(outcome, "accepted", "the fixture is accepted");
    let functions = concrete_of(groups);
    let wrong = cases
        .iter()
        .filter(|(name, _)| {
            (kind(&function(&functions, name).1.loops[0].verdict) == "granted") != expected
        })
        .map(|(name, _)| {
            let shown = report(&functions, name);
            let loops = shown
                .lines()
                .filter(|line| line.starts_with("PAR-2"))
                .collect::<Vec<_>>()
                .join("\n");
            format!("{name}: {loops}")
        })
        .collect::<Vec<_>>();
    assert!(
        wrong.is_empty(),
        "granted should be {expected}:\n{}",
        wrong.join("\n\n")
    );
}

/// [PAR-4] a write of the other place stands between a read and the write
/// that takes it, so where the places are one cell an update is lost.
#[test]
fn a_write_between_a_read_and_its_write_accumulates_nothing() {
    each(
        &[
            (
                "around",
                "let old = hist[x];\nset hist[y] = hist[y] +wrap 2_u64;\nset hist[x] = old +wrap 1_u64;",
            ),
            (
                "both_read_first",
                "let one = hist[x];\nlet two = hist[y];\nset hist[x] = one +wrap 1_u64;\nset hist[y] = two +wrap 2_u64;",
            ),
            (
                "written_again",
                "let old = hist[x];\nset hist[x] = old +wrap 1_u64;\nset hist[y] = hist[y] +wrap 2_u64;\nset hist[x] = old +wrap 3_u64;",
            ),
        ],
        false,
    );
}

/// [PAR-4] the value read of either place reaches something that is no
/// accumulating write of it.
#[test]
fn a_value_read_of_one_of_two_places_reaches_nothing_else() {
    let two = "set hist[x] = hist[x] +wrap 1_u64;\nlet seen = hist[y];\nset hist[y] = seen +wrap 2_u64;\n";
    let first = "let seen = hist[x];\nset hist[x] = seen +wrap 1_u64;\nset hist[y] = hist[y] +wrap 2_u64;\n";
    let uses = [
        ("stored", "set out^[k] = seen;"),
        ("tested", "if seen < 5_u64 {\n  set out^[k] = 1_u64;\n}"),
        (
            "selects",
            "if seen < 8_u64 {\n  set hist[seen] = hist[seen] +wrap 1_u64;\n}",
        ),
        ("added", "let more = seen +wrap 3_u64;\nset out^[k] = more;"),
    ];
    let cases = [("second", two), ("first", first)]
        .into_iter()
        .flat_map(|(which, updates)| {
            uses.map(|(name, used)| (format!("{which}_{name}"), format!("{updates}{used}")))
        })
        .collect::<Vec<_>>();
    let cases = cases
        .iter()
        .map(|(name, body)| (name.as_str(), body.as_str()))
        .collect::<Vec<_>>();
    each(&cases, false);
}

/// [PAR-4] as above, where the value leaves through a copy the iteration
/// declares: a loop inside it changes the copy, a call reads the copy through
/// a reference, or the use is under a branch.
#[test]
fn a_copy_of_an_accumulated_cell_does_not_carry_its_value_out() {
    let one = "let seen = hist[x];\nset hist[x] = seen +wrap 1_u64;\n";
    let two = "set hist[x] = hist[x] +wrap 1_u64;\nlet seen = hist[y];\nset hist[y] = seen +wrap 2_u64;\n";
    let uses = [
        (
            "looped",
            "for (m in 0_u64..2_u64) {\n  set seen = seen +wrap 1_u64;\n}\nset out^[k] = seen;",
        ),
        (
            "looked",
            "let got = look(value: &seen);\nset out^[k] = got;",
        ),
        (
            "branched",
            "if g^[k] {\n  set seen = 0_u64;\n}\nset out^[k] = seen;",
        ),
        ("referred", "let r = &seen;\nset out^[k] = r^;"),
    ];
    let cases = [("one", one), ("two", two)]
        .into_iter()
        .flat_map(|(which, updates)| {
            uses.map(|(name, used)| (format!("{which}_{name}"), format!("{updates}{used}")))
        })
        .collect::<Vec<_>>();
    let cases = cases
        .iter()
        .map(|(name, body)| (name.as_str(), body.as_str()))
        .collect::<Vec<_>>();
    each(&cases, false);
}

/// [PAR-4] each cell has one row across the members, and a branch on a cell's
/// value is no old value of a write.
#[test]
fn two_places_with_a_third_access_of_another_kind_accumulate_nothing() {
    each(
        &[
            (
                "third_row",
                "set hist[x] = hist[x] +wrap 1_u64;\nset hist[y] = hist[y] +wrap 2_u64;\nset hist[0_u64] = hist[0_u64] *wrap 3_u64;",
            ),
            (
                "third_mark",
                "set hist[x] = hist[x] +wrap 1_u64;\nset hist[y] = hist[y] +wrap 2_u64;\nset hist[0_u64] = 7_u64;",
            ),
            (
                "guarded",
                "if hist[y] < 5_u64 {\n  set hist[x] = hist[x] +wrap 1_u64;\n}\nset hist[y] = hist[y] +wrap 2_u64;",
            ),
            (
                "other_row_in_a_branch",
                "if g^[k] {\n  set hist[x] = hist[x] *wrap 3_u64;\n}\nset hist[y] = hist[y] +wrap 2_u64;",
            ),
            (
                "plain_in_a_branch",
                "if g^[k] {\n  set hist[x] = k;\n}\nset hist[y] = hist[y] +wrap 2_u64;",
            ),
        ],
        false,
    );
}

/// [PAR-4] a value read just before its own write, by one row at every place,
/// accumulates however often the two places are written and whatever names
/// them.
#[test]
fn two_places_accumulate_by_one_row_in_each_order() {
    each(
        &[
            (
                "back_again",
                "set hist[x] = hist[x] +wrap 1_u64;\nset hist[y] = hist[y] +wrap 2_u64;\nset hist[x] = hist[x] +wrap 3_u64;",
            ),
            (
                "copied",
                "let one = hist[x];\nset hist[x] = one +wrap 1_u64;\nlet two = hist[y];\nset hist[y] = two +wrap 2_u64;",
            ),
            (
                "commuted",
                "set hist[x] = 1_u64 +wrap hist[x];\nset hist[y] = 2_u64 +wrap hist[y];",
            ),
            (
                "referred",
                "let p = &hist[x];\nset p^ = p^ +wrap 1_u64;\nset hist[y] = hist[y] +wrap 2_u64;",
            ),
        ],
        true,
    );
}

/// [PAR-4] as above where a branch is taken around one of the updates.
#[test]
fn two_places_accumulate_where_a_branch_skips_one() {
    each(
        &[
            (
                "skipped",
                "if g^[k] {\n  set hist[x] = hist[x] +wrap 1_u64;\n}\nset hist[y] = hist[y] +wrap 2_u64;",
            ),
            (
                "either",
                "if g^[k] {\n  set hist[x] = hist[x] +wrap 1_u64;\n} else {\n  set hist[y] = hist[y] +wrap 3_u64;\n}\nset hist[y] = hist[y] +wrap 2_u64;",
            ),
        ],
        true,
    );
}

/// [PAR-4] a row's result written through a binding the iteration declares
/// accumulates, and one that also goes out does not.
#[test]
fn a_result_written_through_a_binding_accumulates() {
    let result = "let next = hist[x] +wrap 1_u64;\nset hist[x] = next;";
    each(&[("result_copied", result)], true);
    let out = format!("{result}\nset out^[k] = next;");
    each(&[("result_out", out.as_str())], false);
}

/// [PAR-4, GIVE-1] a value read of a counter that a statement gives to the
/// binding it declares is read after the statement, so the statement beside it
/// that updates the counter too is not overlapped with it. One arm leaves no
/// branch to pass the value on.
#[test]
fn a_value_a_statement_gives_does_not_accumulate() {
    let seen = |given: &str| {
        let update = if given.contains("set n") {
            ""
        } else {
            "set n = s +wrap 1_u64;\n"
        };
        let arm = format!("let s = n;\n{update}{given}").replace('\n', "\n      ");
        format!("  let seen = match o {{\n    Only() => {{\n      {arm}\n    }}\n  }}\n")
    };
    let update = "  set n = n +wrap 2_u64;\n";
    let result = "let t = s +wrap 1_u64;\nset n = t;\ngive t;";
    let cases = [
        ("old_first", format!("{}{update}", seen("give s;")), false),
        ("old_second", format!("{update}{}", seen("give s;")), false),
        ("result_first", format!("{}{update}", seen(result)), false),
        ("result_second", format!("{update}{}", seen(result)), false),
        (
            "other_first",
            format!("{}{update}", seen("give start;")),
            true,
        ),
        (
            "other_second",
            format!("{update}{}", seen("give start;")),
            true,
        ),
    ];
    let items = cases
        .iter()
        .map(|(name, body, _)| {
            format!("fn {name}(o: One, start: u64) -> result: u64 pure {{\n  let n = start;\n{body}  let total = n +wrap seen;\n  return total;\n}}\n")
        })
        .collect::<Vec<_>>()
        .join("\n");
    let (outcome, groups) = judged(&format!("enum One {{\n  Only();\n}}\n\n{items}{MAIN}"));
    assert_eq!(outcome, "accepted", "the fixture is accepted");
    let functions = concrete_of(groups);
    let mut wrong = Vec::new();
    for (name, _, expected) in &cases {
        let (record, permissions) = function(&functions, name);
        let updates = |node| {
            let spelled = record.spell(node);
            spelled.starts_with("`set n = n +wrap 2_u64") || spelled.starts_with("`let seen")
        };
        let pairs = permissions
            .pairs
            .iter()
            .filter(|pair| updates(&pair.first) && updates(&pair.second))
            .collect::<Vec<_>>();
        assert_eq!(pairs.len(), 1, "{}", report(&functions, name));
        if (kind(&pairs[0].verdict) == "granted") != *expected {
            wrong.push(format!(
                "{name} should be granted: {expected}\n{}",
                report(&functions, name)
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [PAR-4] the value read reaches a use that is no accumulating write by a way
/// a loop, a call or a branch hides: a call writes the copy, a statement gives
/// it, a second copy is taken of it, or a loop writes from it more than once.
#[test]
fn a_hidden_use_of_the_value_read_accumulates_nothing() {
    let one = "let seen = hist[x];\nset hist[x] = seen +wrap 1_u64;\n";
    let uses = [
        ("call_writes", "bump(value: &seen);\nset out^[k] = seen;"),
        (
            "given",
            "let got = if g^[k] {\n  give seen;\n} else {\n  give 0_u64;\n}\nset out^[k] = got;",
        ),
        (
            "copied_twice",
            "let again = seen;\nlet last = again;\nset out^[k] = last;",
        ),
        (
            "changed_in_a_branch",
            "if g^[k] {\n  set seen = seen +wrap 5_u64;\n}\nset out^[k] = seen;",
        ),
    ];
    let cases = uses.map(|(name, used)| (name, format!("{one}{used}")));
    let cases = cases
        .iter()
        .map(|(name, body)| (*name, body.as_str()))
        .collect::<Vec<_>>();
    each(&cases, false);
    each(
        &[
            (
                "written_in_a_loop",
                "let seen = hist[x];\nfor (m in 0_u64..2_u64) {\n  set hist[x] = seen +wrap 1_u64;\n}",
            ),
            (
                "rows_by_branch",
                "let seen = hist[x];\nif g^[k] {\n  set hist[x] = seen +wrap 1_u64;\n} else {\n  set hist[x] = seen *wrap 3_u64;\n}",
            ),
        ],
        false,
    );
}

/// [PAR-4] a loop inside the iteration that updates both places, and one read
/// whose row differs only by its other operand in two arms, accumulate.
#[test]
fn updates_in_an_inner_loop_and_in_two_arms_accumulate() {
    each(
        &[
            (
                "inner_loop",
                "for (m in 0_u64..2_u64) {\n  set hist[x] = hist[x] +wrap m;\n  set hist[y] = hist[y] +wrap 2_u64;\n}",
            ),
            (
                "two_arms",
                "let seen = hist[x];\nif g^[k] {\n  set hist[x] = seen +wrap 1_u64;\n} else {\n  set hist[x] = seen +wrap 3_u64;\n}\nset hist[y] = hist[y] +wrap 2_u64;",
            ),
        ],
        true,
    );
}

/// [PAR-4] a read of a scalar cell is admitted only as the old value an
/// accumulating write takes, so a copy that nothing uses is refused where the
/// cell is marked, and where the copy takes the value the sum left. A call
/// that marks a field its row also reads accumulates it.
#[test]
fn an_unused_read_is_admitted_only_as_the_value_a_write_takes() {
    let pair = "struct Pair {\n  left: u64;\n  right: u64;\n}\n\nfn wipe(p: &Pair) -> result: unit reads(p), writes(p.left) {\n  set p^.left = 0_u64;\n  return unit;\n}\n\n";
    let scalar = |name: &str, body: &str| {
        format!(
            "fn {name}() -> result: u64 pure {{\n  let s = 0_u64;\n  for (i in 0_u64..4_u64) {{\n{body}  }}\n  return s;\n}}\n\n"
        )
    };
    let cases = [
        (
            "marked",
            "    let t = s;\n    if i == 2_u64 {\n      set s = 7_u64;\n    }\n",
            false,
        ),
        (
            "after_sum",
            "    set s = s +wrap 1_u64;\n    let t = s;\n",
            false,
        ),
        (
            "mark_alone",
            "    if i == 2_u64 {\n      set s = 7_u64;\n    }\n",
            true,
        ),
        (
            "before_sum",
            "    let t = s;\n    set s = s +wrap 1_u64;\n",
            true,
        ),
        (
            "other_arm",
            "    if i == 2_u64 {\n      set s = s +wrap 1_u64;\n    } else {\n      let t = s;\n    }\n",
            true,
        ),
    ];
    let marking = "fn marking() -> result: u64 pure {\n  let pair = Pair(left: 1_u64, right: 2_u64);\n  for (i in 0_u64..4_u64) {\n    let done = wipe(p: &pair);\n  }\n  return pair.left;\n}\n";
    let functions = cases.map(|(name, body, _)| scalar(name, body)).join("");
    let nested = |name: &str, late: &str| {
        scalar(
            name,
            &format!(
                "    for (j in 0_u64..2_u64) {{\n      let old = s;\n      set s = old +wrap 1_u64;\n{late}    }}\n"
            ),
        )
    };
    let nested_source = nested("reread", "      let t = s;\n") + &nested("read_only_before", "");
    let source = format!("{pair}{functions}{nested_source}{marking}");
    let functions = concrete(&source);
    for (name, expected) in [("reread", false), ("read_only_before", true)] {
        assert_eq!(
            kind(&function(&functions, name).1.loops[0].verdict) == "granted",
            expected,
            "{}",
            report(&functions, name),
        );
    }
    let wrong = cases
        .iter()
        .map(|(name, _, expected)| (*name, *expected))
        .chain([("marking", true)])
        .filter(|(name, expected)| {
            (kind(&only_loop(&functions, name).verdict) == "granted") != *expected
        })
        .map(|(name, _)| format!("{name}: {}", report(&functions, name)))
        .collect::<Vec<_>>();
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}
