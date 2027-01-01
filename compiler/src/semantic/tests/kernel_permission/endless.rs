//! [STATE-5, PAR-1, PAR-2, PAR-3] the permissions of a counted loop whose
//! body never completes: in order only its first iteration runs, and
//! overlapped every iteration does, so the body's binder is any value of the
//! range and never the lower endpoint's alone.

use super::{Apart, certified_loop, concrete, grants, kind, only_loop, report};

/// `probe` over `count` and `cells`: a counted loop with `body`, which then
/// never completes.
fn endless(requirement: &str, header: &str, body: &str) -> String {
    format!(
        "fn probe(count: u64, cells: &[u64]) -> result: unit writes(cells) contract {{\n  requires {requirement};\n}} {{\n  for ({header}) {{\n{body}    loop @spin {{\n      let idle = 0_u64;\n    }}\n  }}\n  return unit;\n}}\n"
    )
}

/// [PAR-2] the iterations of a loop whose range lies within the length write
/// apart, each its own element, whether or not one of them completes.
#[test]
fn a_loop_that_never_completes_within_the_length_is_granted() {
    let functions = concrete(&endless(
        "count <= cells^.len",
        "k in 0_u64..count",
        "    set cells^[k] = 1_u64;\n",
    ));
    assert_eq!(
        kind(&only_loop(&functions, "probe").verdict),
        "granted",
        "{}",
        report(&functions, "probe")
    );
}

/// [PAR-1] two adjacent statements of the body are apart only where they are
/// for every binder of the range: `cells^[k]` meets `cells^[1]` at the second
/// iteration, and `cells^[0]` never does.
#[test]
fn adjacent_statements_are_apart_only_for_every_binder() {
    for (first, granted) in [("k", false), ("0_u64", true)] {
        let source = format!(
            "fn probe(count: u64, cells: &[u64]) -> result: unit writes(cells) contract {{\n  requires count <= cells^.len;\n  requires 2_u64 <= cells^.len;\n}} {{\n  for (k in 0_u64..count) {{\n    set cells^[{first}] = 1_u64;\n    set cells^[1_u64] = 2_u64;\n    loop @spin {{\n      let idle = 0_u64;\n    }}\n  }}\n  return unit;\n}}\n"
        );
        let functions = concrete(&source);
        let found = grants(
            &functions,
            "probe",
            &format!("set cells^[{first}]"),
            "set cells^[1_u64]",
        );
        assert_eq!(
            found,
            granted,
            "at {first}: {}",
            report(&functions, "probe")
        );
    }
}

/// [PAR-3] a certificate whose accesses are apart only at the lower
/// endpoint's value does not hold: every iteration writes `cells^[0]`, and
/// that `k <= 0` is written in the body establishes it of no other binder.
#[test]
fn a_certificate_resting_on_the_first_value_of_the_binder_rejects() {
    let items = endless(
        "1_u64 <= cells^.len",
        "\n    k in 0_u64..count,\n    apart(i, j) {\n    }\n  ",
        "    invariant first: k <= 0_u64;\n    set cells^[0_u64] = k;\n",
    );
    let (permission, apart, shown) = certified_loop(&items, "probe");
    assert!(
        matches!(apart, Apart::Rejects { refuted: true, .. }),
        "{apart:?}: {shown}"
    );
    assert_ne!(permission, "granted", "{shown}");
}
