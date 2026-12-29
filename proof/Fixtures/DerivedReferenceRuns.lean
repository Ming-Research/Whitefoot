import Fixtures.MemberProbe

/-! # Automatically selected runs with reference outputs [PAR-1, REF-1, REF-2]

Compare the whole list of sites, then check the actual launches and values
in both execution modes. The explicit runs in MemberProbe exercise the
transfer independently of selection. -/

namespace DerivedReferenceRuns

open Kernel DerivedSites MemberProbe

def expectedRuns : List (String × Source × List Listed) := [
  ("a delivered reference and its next binding each precede a read of the result",
    mainOf (words ++ ["  let r = if x == 0_u64 {", "    let t = &x;", "    give t;", "  } else {",
      "    give &y;", "  }", "  let k = 1_u64;", "  let v = r^;", "  set r = &y;", "  let j = 2_u64;",
      "  let w = r^;"]), [lets, ([2], 2, .run), ([5], 2, .run)]),
  ("a statement that declares a reference",
    mainOf (words ++ ["  let r = &x;", "  set y = 1_u64;"]), [lets, ([2], 2, .run)]),
  ("one that rebinds a reference",
    mainOf (words ++ ["  let r = &x;", "  set r = &y;", "  let z = 1_u64;"]), [lets, ([3], 2, .run)]),
  ("one that rebinds it in a branch",
    mainOf (words ++ ["  let r = &x;", "  if x == 0_u64 {", "    set r = &y;", "  }", "  let z = 1_u64;"]),
    [lets, ([3], 2, .run)]),
  ("two members rebind the same reference",
    mainOf (words ++ ["  let r = &x;", "  set r = &y;", "  set r = &x;"]), [lets]),
  ("a sibling would form an alias from the old copy",
    mainOf (words ++ ["  let r = &x;", "  set r = &y;", "  let q = r;"]), [lets]),
  ("a declaration beside a use of its result", mainOf (words ++ ["  let r = &x;", "  let z = r^;"]), [lets]),
  ("a delivery may name a binding that ends with the member",
    mainOf (words ++ ["  let r = if x == 0_u64 {", "    let t = 1_u64;", "    give &t;", "  } else {",
      "    give &y;", "  }", "  let z = 1_u64;"]), [lets]),
  ("a reference to an element beside a write of that element",
    mainOf [array "a" 3, "  let r = &a[0_u64];", "  set a[0_u64] = 1_u64;"], [([1], 2, .run)]),
  ("a reference formed before replacement (#2118)",
    mainOf [array "a" 3, "  let r = &a[0_u64];", "  set a = array_filled::<u64, 3>(value: 1_u64);"], []),
  ("a reference formed after replacement (#2118)",
    mainOf [array "a" 3, "  set a = array_filled::<u64, 3>(value: 1_u64);", "  let r = &a[0_u64];"], []),
  ("inner and outer members exchange two bindings", exchanged.source,
    [lets, ([2], 2, .run), ([4], 2, .run), ([6], 2, .run), ([4, 0, 0], 2, .run)])]

def automatic (p : Program) (sites : List Listed) : Program :=
  { p with sites := none, among := sites, every := p.observeDelivery }

def runs : List Program := [
  automatic delivered [([2], 2, .run)],
  automatic (branched 1 2 (refTo "y" [1])) [([3], 2, .run)],
  automatic (branched 0 1 (refTo "x" [0])) [([3], 2, .run)],
  automatic exchanged [([2], 2, .run), ([4], 2, .run), ([4, 0, 0], 2, .run), ([6], 2, .run)],
  { name := "the next launch uses the delivered alias", source := localDelivery,
    watch := [("r", [3], refTo "y" [1]), ("v", [5], u64V 2)], among := [([2], 3, .run), ([5], 2, .run)] },
  { name := "a new reference is read after a content write",
    source := mainOf [array "a" 3, "  let r = &a[0_u64];", "  set a[0_u64] = 7_u64;", "  let v = r^;"],
    watch := [("r", [1], refToElement [0] 0), ("v", [3], u64V 7)], among := [([1], 2, .run)] }]

#eval show IO Unit from do
  let sites := expectedRuns.filterMap fun (what, src, expected) =>
    let got := derived src
    if got == expected then none else some s!"{what}: {reprStr got}"
  let problems := sites ++ runs.flatMap wrong
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

end DerivedReferenceRuns
