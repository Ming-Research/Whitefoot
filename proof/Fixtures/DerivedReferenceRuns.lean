import Fixtures.MemberProbe
import Fixtures.ReferenceHandBackTesting
import Whitefoot.SiteLaunches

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

/-- The assignment to n forces the binding into the second member.
Reading i in j forces a fresh launch after i changes. All elements have
the same value, so reading v alone cannot identify the selected slot. -/
def captured : Program :=
  { name := "a second member captures slot one before i changes"
    source := mainOf [array "a" 3, "  let i = 1_u64;", "  let r = &a[0_u64];", "  let n = r^;",
      "  set n = 3_u64;", "  set r = &a[i];", "  set i = 2_u64;", "  let j = i;", "  let v = r^;"]
    watch := [("r", [2], refToElement [0] 1), ("j", [7], u64V 2), ("v", [8], u64V 0)]
    among := [([4], 2, .run), ([7], 2, .run)] }

/-- Inspect the row that actually starts the readers. A waiting frame
can already face this position with the old binding. -/
def resumed (c : SiteCode) (env : Env) : Nat → Ledger → Machine SourcePt → Bool
  | 0, _, _ => false
  | n + 1, L, m => Id.run do
    let some (s, after) := (stepSources m).findSome? fun s => (stepAt c env m s).map (s, ·)
      | return false
    let go := resumed c env n (L.step c.base.params c.base.source m s after) after
    if after.launches.length == m.launches.length then return go
    let some f := rowFrame? m s | return false
    if f.point.pos != [7] then return go
    let some site := c.siteAt f.point | return false
    let [(name, [some q])] := c.outerReferences site | return false
    let some w := flowOf c.base.params c.base.source f.point | return false
    let here := L.atLaunch c.base.params c.base.source f
    let r := binderName "r" [2]
    let e := here.now w.reads f.act r
    let st := launchStore m f
    let slot := (Place.binding f.act (binderName "a" [0])).below (Layout.slotPath 1)
    let root := Place.binding f.act r
    return name == r && w.closed && countIn m.store f (binderName "i" [1]) == some 2 &&
      st.get? root == some (.ref slot) && refValid m.trace root.root && st.placeExists slot &&
      e.target.formed == some [5] && e.values == [some 1] && e.whole.map (·.offsets) == some [.lit 1] &&
      e.target.place == some q.toTargetPlace && formedTargets here st f.act q == some [slot]

def runs : List Program := [
  captured,
  automatic innerWrite [([3], 2, .run), ([3, 0, 0], 2, .run)],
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
  let c := captured.code
  let launches := [taking.inOrder, taking.unordered].filterMap fun env =>
    if resumed c env fuel {} (Machine.start c) then none
    else some s!"{captured.name}: missing launch or wrong slot, table or ledger (overlap {env.overlap [] 0})"
  let problems := sites ++ launches ++ runs.flatMap wrong
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

/-! ## The source conditions of the hand-back proof on these groups

`ReferenceRoots.CheckedRoots` proves the ledger of a code whose groups hand
references back. Selecting such a group is grounded only where its conditions
hold, and they speak of the whole code, not of one group. -/

/-- The bindings that the code's outputs borrow directly. -/
def rootsOf (c : SiteCode) : List String :=
  let prm := c.base.params
  let src := c.base.source
  (src.fns.flatMap fun f => (bodyPositions f.body).flatMap fun p =>
    ((posInfo f p).bind fun pi => do
      let b ← sourceBindingAt f p
      guard (!ReferenceRoots.outsideOutputs c b.name)
      let rhs := (pi.stmt.kids.find? (·.prod == "ordinary_let_rhs")).getD pi.stmt
      let e ← rhs.kids.find? (·.prod == "expr")
      ReferenceRoots.borrowedRoot prm src pi.scope e).toList).eraseDups

/-- The conditions a code fails, with the statements at fault for those that
judge one statement at a time. -/
def ungrounded (c : SiteCode) : List String :=
  let prm := c.base.params
  let src := c.base.source
  let roots := rootsOf c
  let at_ := fun (what : String) (bad : SourceFn → SPos → PosInfo → Bool) =>
    src.fns.flatMap fun f => (bodyPositions f.body).filterMap fun p =>
      (posInfo f p).bind fun pi =>
        if bad f p pi then some s!"{what} at {f.name} {p}: {pi.stmt.prod}" else none
  ReferenceHandBackTesting.refusals c roots ++
    at_ "control" (fun f p pi => pi.stmt.prod != "return_stmt" &&
      !ReferenceControls.statement prm src f.name f p pi) ++
    at_ "write" (fun _ p pi => pi.stmt.prod != "return_stmt" &&
      !ReferenceRoots.writesChecked c roots prm src p pi)

def grouped (src : Source) (sites : List Listed) : SiteCode :=
  ⟨codeOf src, sites.map fun (first, count, form) => { fn := "main", first, count, form }⟩

#eval show IO Unit from do
  let positive := (runs.map fun p => (p.name, p.source, p.among)) ++
    expectedRuns.filter fun (_, _, sites) => sites.any (· != lets)
  let problems := positive.filterMap fun (name, src, sites) =>
    let why := ungrounded (grouped src sites)
    if why.isEmpty then none else some s!"{name}: {why}"
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

end DerivedReferenceRuns
