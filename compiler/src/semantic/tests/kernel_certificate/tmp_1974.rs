//! Temporary (#1974): which swapped steps the new checker judges repeats.

use super::{fixture, verdict};

fn show(name: &str, items: &str) {
    let items = items.to_owned();
    let outcome = std::panic::catch_unwind(move || {
        let (_, outcomes) = fixture(&items, "inner").walked();
        format!("{outcomes:?}").chars().take(500).collect::<String>()
    })
    .unwrap_or_else(|panic| {
        let why = panic.downcast_ref::<String>().map_or("no text", |text| text.as_str());
        format!("PANIC {}", why.chars().take(700).collect::<String>())
    });
    println!("PROBE STEP {name}: {outcome}");
}

#[test]
fn swapped_steps() {
    let ints = |requires: &str, steps: &str| {
        format!("fn inner(p: u64, a: u64, b: u64, c: u64, q: u64) -> r: u64 pure contract {{\n{requires}}} {{\n  invariant fits: p <= q {{\n{steps}  }}\n  return p;\n}}\n")
    };
    let chain = "  requires a <= b;\n  requires b <= a;\n  requires b <= c;\n  requires c <= b;\n";
    show("int == twice", &ints(chain, "    use (a == b);\n    use (a == b);\n"));
    show("int == swapped", &ints(chain, "    use (a == b);\n    use (b == a);\n"));
    show("int == differ", &ints(chain, "    use (a == b);\n    use (b == c);\n"));
    show("int != twice", &ints("  requires a < b;\n", "    use (a != b);\n    use (a != b);\n"));
    show("int != swapped", &ints("  requires a < b;\n", "    use (a != b);\n    use (b != a);\n"));
    show("int < and >", &ints("  requires a < b;\n", "    use (a < b);\n    use (b > a);\n"));
    let bools = |requires: &str, steps: &str| {
        format!("fn inner(p: u64, a: Bool, b: Bool, n: u64, q: u64) -> r: u64 pure contract {{\n{requires}}} {{\n  invariant fits: p <= q {{\n{steps}  }}\n  return p;\n}}\n")
    };
    show("bool == twice", &bools("  requires a == b;\n", "    use (a == b);\n    use (a == b);\n"));
    show("bool == swapped", &bools("  requires a == b;\n", "    use (a == b);\n    use (b == a);\n"));
    show("bool != swapped", &bools("  requires a != b;\n", "    use (a != b);\n    use (b != a);\n"));
    show("bool ==, !=", &bools("  requires a == b;\n", "    use (a == b);\n    use (a != b);\n"));
    show("bool multiplied", &bools("  requires a == b;\n", "    use n times (a == b);\n"));
    let named = |one: &str, two: &str, steps: &str| {
        format!("fn inner(x: &Array<u64, 4>, y: &Array<u64, 4>, i: u64, j: u64, p: u64, q: u64) -> r: u64 reads(x), reads(y) contract {{\n  requires i < 4_u64;\n  requires j < 4_u64;\n  requires forall one(k in 0_u64..4_u64): {one};\n  requires forall two(k in 0_u64..4_u64): {two};\n}} {{\n  invariant fits: p <= q {{\n{steps}  }}\n  return p;\n}}\n")
    };
    show("instances == same", &named("x^[k] == y^[k]", "x^[k] == y^[k]", "    use one(i);\n    use two(i);\n"));
    show("instances == swapped", &named("x^[k] == y^[k]", "y^[k] == x^[k]", "    use one(i);\n    use two(i);\n"));
    show("instances != swapped", &named("x^[k] != y^[k]", "y^[k] != x^[k]", "    use one(i);\n    use two(i);\n"));
    show("instances differ", &named("x^[k] == y^[k]", "y^[k] == x^[k]", "    use one(i);\n    use two(j);\n"));
    let guarded = |one: &str, two: &str| {
        format!("fn inner(x: &Array<u64, 4>, i: u64, j: u64, p: u64, q: u64) -> r: u64 reads(x) contract {{\n  requires i < 4_u64;\n  requires forall one(k in 0_u64..4_u64) when {one}: x^[k] <= 3_u64;\n  requires forall two(k in 0_u64..4_u64) when {two}: x^[k] <= 3_u64;\n}} {{\n  invariant fits: p <= q {{\n    use one(i);\n    use two(i);\n  }}\n  return p;\n}}\n")
    };
    show("guards == swapped", &guarded("k == j", "j == k"));
    show("guards != swapped", &guarded("k != j", "j != k"));
    let _ = verdict;
}
