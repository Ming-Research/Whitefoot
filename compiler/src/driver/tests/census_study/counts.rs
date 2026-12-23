//! The study's counts over small programs. The levels are those #1714's
//! model gives for the same shapes, the paths are counted from the source.

use super::*;

/// The counts of one program's functions, which must be judged.
fn counted(source: String) -> Tally {
    counted_into(Tally::default(), source)
}

fn counted_into(tally: Tally, source: String) -> Tally {
    let tally = Arc::new(Mutex::new(tally));
    let refusal = count_unit(&tally, &Unit::Text("counted.wf".to_owned(), source), None);
    let tally = std::mem::take(&mut *tally.lock().unwrap_or_else(PoisonError::into_inner));
    assert!(tally.names.contains("probe"), "probe is judged: {:?} {:?} rejected: {refusal:?}", tally.names, tally.unsupported);
    assert!(tally.unsupported.is_empty(), "{:?}", tally.unsupported);
    assert!(!tally.listed.contains_key("violation"), "{:?}", tally.listed.get("violation"));
    tally
}

fn greatest(tally: &Tally, quantity: &str) -> usize {
    tally.greatest.get(quantity).map_or(0, |(value, _)| *value)
}

fn deepest(tally: &Tally) -> Vec<String> {
    tally.histograms.keys().filter(|(name, _)| *name == "level").map(|(_, level)| level.clone()).collect()
}

/// Three Bools need two levels and four need three.
#[test]
fn exclusive_or_goals_need_one_level_more_for_each_bool() {
    for (n, level) in [(3, "2"), (4, "3")] {
        let tally = counted(shapes::exclusive_ors(n));
        let levels = deepest(&tally);
        assert_eq!(levels.iter().filter(|level| *level != "open").max().map(String::as_str), Some(level), "{n}: {:?}", tally.rows("test"));
    }
}

/// Four pairwise distinct integers of three values need three levels.
#[test]
fn a_pigeonhole_of_four_needs_three_levels() {
    let tally = counted(shapes::pigeonhole(4));
    assert!(deepest(&tally).contains(&"3".to_owned()), "{:?}", tally.rows("test"));
}

/// A two-way descent of three choices names eight places at its last join.
#[test]
fn a_two_way_descent_names_two_to_the_n_places_at_its_join() {
    let tally = counted(shapes::plain_read(3));
    assert_eq!(greatest(&tally, "join places"), 8, "{:?}", tally.rows("test"));
}

/// The loop rebinds to another array, so its description is one cover; the
/// entering set still counts eight shapes.
#[test]
fn a_loop_header_counts_the_entering_shapes_before_the_cover() {
    let tally = counted(shapes::loop_rebind(3));
    assert_eq!(greatest(&tally, "header entering shapes"), 8, "{:?}", tally.rows("test"));
    assert_eq!(greatest(&tally, "header described places"), 1, "{:?}", tally.rows("test"));
}

/// `a` and `b` are rebound to paths under a root they do not enter with: the
/// back edge brings two shapes there, and no root is entered with more than
/// one.
#[test]
fn a_loop_header_counts_back_edge_shapes_apart_from_entering_ones() {
    let tally = Arc::new(Mutex::new(Tally::default()));
    let path = repository().join("tests/conformance/cases/ref1-pos-wildcard-three-holder-join.wf");
    count_unit(&tally, &Unit::Case(path, RuleSet::Active), None);
    let tally = tally.lock().unwrap_or_else(PoisonError::into_inner);
    assert_eq!(greatest(&tally, "header entering shapes"), 1, "{:?}", tally.rows("test"));
    assert_eq!(greatest(&tally, "header back-edge shapes"), 2, "{:?}", tally.rows("test"));
}

/// A reference a loop rebinds between the targets of an `atomic` statement
/// names the states the statement holds, one place at each.
#[test]
fn a_loop_header_counts_the_states_an_atomic_statement_holds() {
    let source = "fn probe(first: &Shared<u64>, second: &Shared<u64>, n: u64) -> result: u64 reads(first), reads(second) waits {
  let r = 0_u64;
  atomic a = &first^, b = &second^ {
    let q = a;
    for (i in 0_u64..n) {
      set q = b;
    }
    set r = q^;
  }
  return r;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";
    let tally = counted(source.to_owned());
    assert_eq!(tally.histograms.get(&("header described places", bucket(1))), Some(&2), "{:?}", tally.rows("test"));
    assert!(!tally.listed.contains_key("header reference not described"), "{:?}", tally.rows("test"));
}

/// The same at an ordinary join.
#[test]
fn a_join_counts_the_states_an_atomic_statement_holds() {
    let tally = Arc::new(Mutex::new(Tally::default()));
    let path = repository().join("tests/conformance/cases/hold-pos-joined-held-alias.wf");
    count_unit(&tally, &Unit::Case(path, RuleSet::Active), None);
    let tally = tally.lock().unwrap_or_else(PoisonError::into_inner);
    assert_eq!(tally.histograms.get(&("join places", bucket(1))), Some(&2), "{:?}", tally.rows("test"));
    assert!(!tally.listed.contains_key("join reference not counted"), "{:?}", tally.rows("test"));
}

/// A reference whose places are not known is in no count, so its function is
/// listed. No program here has one, so the counts are given by hand.
#[test]
fn a_reference_whose_places_are_not_known_is_listed() {
    let mut tally = Tally::default();
    let counts = Counts {
        undescribed: BTreeMap::from([(1, vec!["entering place unknown".to_owned()])]),
        unknown_joins: vec![3],
        ..Counts::default()
    };
    tally.function("counted.wf", "probe", &counts);
    let listed = |kind: &str| tally.listed.get(kind).cloned().unwrap_or_default();
    assert_eq!(listed("header reference not described"), ["counted.wf: probe entering place unknown"]);
    assert_eq!(listed("join reference not counted"), ["counted.wf: probe holder=3"]);
}

/// Paths that differ only in a subscript are one shape.
#[test]
fn paths_that_differ_in_a_subscript_are_one_shape() {
    let tally = counted(shapes::loop_subscripts());
    assert_eq!(greatest(&tally, "header entering shapes"), 1, "{:?}", tally.rows("test"));
    assert_eq!(greatest(&tally, "header entering places"), 2, "{:?}", tally.rows("test"));
}

/// Three conjoined disjunctions of two expand into eight alternatives of
/// three literals each, 24 in all, from a tree of two conjunctions, three
/// disjunctions and six leaves, 11 nodes.
#[test]
fn conjoined_disjunctions_multiply_their_alternatives() {
    let source = "fn probe(a: Bool, b: Bool, c: Bool, d: Bool, e: Bool, f: Bool, x: u64) -> result: u64 pure contract {
  define ab = bor(a, b);
  define cd = bor(c, d);
  define ef = bor(e, f);
  define abcd = band(ab, cd);
  requires band(abcd, ef);
  requires x < 10_u64;
} {
  let y = x + 1_u64;
  return y;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";
    let tally = counted(source.to_owned());
    assert_eq!(greatest(&tally, "alternatives"), 8, "{:?}", tally.rows("test"));
    assert_eq!(greatest(&tally, "relation nodes"), 11, "{:?}", tally.rows("test"));
    assert_eq!(greatest(&tally, "alternative literals"), 24, "{:?}", tally.rows("test"));
}

/// An index below a bound that two clamps reach, one inside the other, is
/// proved only where the outer join's choice may nest the inner one's.
#[test]
fn a_record_only_nested_joins_prove_is_listed() {
    let source = format!(
        "{CLAMPS}\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n"
    );
    let tally = counted(source);
    let listed = tally.listed.get("record proved only where joins nest").cloned().unwrap_or_default();
    assert!(listed.iter().any(|record| record.contains("probe")), "{:?}", tally.rows("test"));
}

/// The same record, its nested proof given no trials: it is not proved, and
/// the function is listed rather than taken to need no nesting.
#[test]
fn a_rejudge_out_of_trials_is_listed() {
    let source = format!(
        "{CLAMPS}\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n"
    );
    let tally = counted_into(
        Tally {
            nested_trials: Some(0),
            ..Tally::default()
        },
        source,
    );
    let listed = tally.listed.get("function whose rejudge ran out of trials").cloned().unwrap_or_default();
    assert!(listed.iter().any(|function| function.contains("probe")), "{:?}", tally.rows("test"));
}

const CLAMPS: &str = "fn probe(stack: &Box<Slots<u64>>, dest: u64, src: u64, count: u64, n: u64) -> r: unit writes(stack) {
  let length = stack^.inner.len;
  if dest < length {
    let room = length - dest;
    let filled = n;
    if filled > room {
      set filled = room;
    }
    let copied = 0_u64;
    if src < length {
      let avail = length - src;
      set copied = count;
      if copied > avail {
        set copied = avail;
      }
      if copied > filled {
        set copied = filled;
      }
      for (i in 0_u64..copied) {
        let d = dest + i;
        let s = src + i;
        let v = stack^.inner[s];
        set stack^.inner[d] = v;
      }
    }
    for (i in copied..filled) {
      let d = dest + i;
      set stack^.inner[d] = 0_u64;
    }
  }
  return unit;
}
";
