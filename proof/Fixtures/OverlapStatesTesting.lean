import Fixtures.OverlapStates
import Fixtures.ReadBodyRows
import Whitefoot.ReadBodies.Launches
import Whitefoot.MemberSteps

/-!
# More programs with overlap sites, executed in order

The programs here put a site where `Fixtures/OverlapStates.lean` puts none:
beside another site, at a join both of whose arms end in one, before a trailing
invariant, and at the end of a loop that writes a part of a reference
parameter's referent. Each runs with statements that keep their calls' results
and with statements that release them. At every arrival:

- the edges of the symbolic code lead there from the activation's arrival
  before it, and the state there covers it [STATE-1] (`Subject.failures`);
- the version of each root follows the store (`versionsFollow`) [STATE-3,
  STATE-5].

The controls are a header that lists another field than the one its loop writes,
and a state that keeps a version from before an assignment.
The last part supplies sites whose members do not follow each other directly
[PAR-1, WAIT-3].
-/

namespace OverlapStatesTesting

open Kernel Fixture OverlapStatesProbe

/-! ## The check of a run -/

/-- The arrivals at which the edges lead to a valuation under which a root's
version does not follow the store. -/
def drifted {σ : StateSetting} [DecidableEq σ.Ty] (S : Subject σ) : List String :=
  S.steps.filterMap fun s =>
    match s.value, S.state (SPt.of s.here.frame.point) with
    | some v, some st =>
      if versionsFollow σ st v (S.read s.here) then none else some s!"a version does not follow the store at {label s.here}"
    | _, _ => none

/-- A subject with these sites in place of the judgment's. -/
def withSites {σ : StateSetting} (S : Subject σ) (sites : List SourceSite) : Subject σ :=
  { S with code := { S.code with sites } }

/-- What fails of a run whose members that are calls are to begin at `entries`, in order. -/
def failuresOf {σ : StateSetting} [DecidableEq σ.Ty] (S : Subject σ) (entries : List (String × SPos)) : List String :=
  -- Nested calls enter with a statement member's frame (siteMember).
  let begun := S.run.visits.filterMap fun v => do
    let p := v.frame.point
    guard (p.phase == 0)
    if p.callAct?.isNone then
      let w ← p.inside
      guard (w.region == p.pos)
      let f ← S.code.base.source.fn? p.fn
      let pi ← posInfo f p.pos
      guard (callStatement S.code.base.params S.code.base.source pi.stmt)
    return (p.fn, p.pos)
  let ms := inOrder S.code
  S.failures ++ S.projectionFailures ++ drifted S ++ rowFailures ms S.code ++ frameFailures ms ++
    if begun == entries then [] else [s!"the members begun are {begun}"]

/-- Check the derived sites including nesting, with results kept and released. -/
def derived (what source : String) (sites : List SourceSite) (entries : List (String × SPos)) : List String :=
  match DeclaredPlaces.treeOf source with
  | none => [s!"{what}: the source has no tree"]
  | some tree =>
    ((if (subject tree).code.sites == sites then [] else [s!"the sites are {reprStr (subject tree).code.sites}"]) ++
      failuresOf (subject tree) entries ++
      (failuresOf (subjectReleasing tree) entries).map ("released: " ++ ·)).map (s!"{what}: " ++ ·)

/-! ## Sites beside other sites, joins and invariants -/

def two : List String := ["  let left = 0_u64;", "  let right = 0_u64;"]

/-- Three calls that each write a binding of their own. -/
def threeText : String := text [] (two ++ ["  let last = 0_u64;", "  store(slot: &left, value: 3_u64);",
  "  store(slot: &right, value: 5_u64);", "  store(slot: &last, value: 7_u64);", "  let sum = left +wrap last;"])

/-- Four calls, the third of which writes what the first does: the last
member of one site leads to the launch of the other. -/
def adjacentText : String := text [] (two ++ ["  store(slot: &left, value: 3_u64);", "  store(slot: &right, value: 5_u64);",
  "  store(slot: &left, value: 4_u64);", "  store(slot: &right, value: 6_u64);", "  let sum = left +wrap right;"])

/-- Both arms of a conditional end in a site, and one begins at their join. -/
def armsText (first : String) : String := text [] ([s!"  let left = {first};", "  let right = 0_u64;",
  "  if left == 0_u64 {", "    store(slot: &left, value: 1_u64);", "    store(slot: &right, value: 2_u64);",
  "  } else {", "    store(slot: &left, value: 3_u64);", "    store(slot: &right, value: 4_u64);", "  }",
  "  store(slot: &left, value: 5_u64);", "  store(slot: &right, value: 6_u64);", "  let sum = left +wrap right;"])

/-- A site followed by the invariant that ends its block, whose scope the
way from the last member leaves too. -/
def trailingText : String := text [] ["  let one = 0_u64;", "  if one == 0_u64 {", "    let left = 0_u64;",
  "    let right = 0_u64;", "    store(slot: &left, value: 3_u64);", "    store(slot: &right, value: 5_u64);",
  "    invariant kept: one == 0_u64;", "  }", "  let sum = one +wrap one;"]

/-- A site at the end of an arm at the end of a loop's body. -/
def armInLoopText : String := text [] (two ++ ["  for (i in 0_u64..2_u64) {", "    if i == 1_u64 {",
  "      store(slot: &left, value: i);", "      store(slot: &right, value: 5_u64);", "    }", "  }",
  "  let sum = left +wrap right;"])

/-- An ordinary loop whose body ends in a site that writes the body's own
bindings: the back edge leaves their scope. -/
def backEdgeText : String := text [] ["  let k = 0_u64;", "  loop {", "    if k == 2_u64 {", "      break;", "    }",
  "    set k = k +wrap 1_u64;", "    let left = 0_u64;", "    let right = 0_u64;", "    store(slot: &left, value: k);",
  "    store(slot: &right, value: 5_u64);", "  }"]

def at_ (first : SPos) (count : Nat := 2) : SourceSite := { fn := "main", first, count }
def main (ps : List SPos) : List (String × SPos) := ps.map ("main", ·)

def trailingSites : List SourceSite :=
  let parent := SoloMember.statement [1] [1]
  let a := [1, 0, 0]
  let b := [1, 0, 2]
  let paths : List (List SoloMember) := [[parent, .statement a a], [parent, .statement a [1, 0, 1]],
    [parent, .statement b b], [parent, .statement b [1, 0, 3]]]
  [{ at_ [1] with inner := paths }, { at_ a with outer := [parent] }, { at_ b with outer := [parent] }]

def armSites : List SourceSite :=
  let parent := SoloMember.iteration [2]
  let a := [2, 0, 0, 0, 0]
  let paths : List (List SoloMember) := [[parent, .statement a a], [parent, .statement a [2, 0, 0, 0, 1]]]
  [at_ [0], { fn := "main", first := [2], form := .loop, inner := paths }, { at_ a with outer := [parent] }]

#eval show IO Unit from do
  let bad := derived "three members" threeText [at_ [0] 3, at_ [3] 3] (main [[3], [4], [5]]) ++
    derived "two sites in a row" adjacentText [at_ [0], at_ [2], at_ [4]] (main [[2], [3], [4], [5]]) ++
    derived "a site after sites in both arms, the first taken" (armsText "0_u64")
      [at_ [0], at_ [3], at_ [2, 0, 0], at_ [2, 1, 0]] (main [[2, 0, 0], [2, 0, 1], [3], [4]]) ++
    derived "a site after sites in both arms, the second taken" (armsText "1_u64")
      [at_ [0], at_ [3], at_ [2, 0, 0], at_ [2, 1, 0]] (main [[2, 1, 0], [2, 1, 1], [3], [4]]) ++
    derived "a site before a trailing invariant" trailingText trailingSites
      (main [[1, 0, 2], [1, 0, 3]]) ++
    derived "a site in an arm that ends a loop's body" armInLoopText armSites
      (main [[2, 0, 0, 0, 0], [2, 0, 0, 0, 1]]) ++
    derived "a site before a back edge that leaves a scope" backEdgeText
      [at_ [1, 0, 1] 3, at_ [1, 0, 4]]
      (main [[1, 0, 4], [1, 0, 5], [1, 0, 4], [1, 0, 5]])
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

/-! ## Loops that write a part of a parameter's referent -/

/-- A loop over the parameters `p`, `a` and `b` that runs `extra`, then the
two calls `calls`, whose return the back edge follows. -/
def partText (extra calls : List String) : String :=
  "struct Pair {\n  left: u64;\n  right: u64;\n}\n\nstruct Outer {\n  mark: u64;\n  pair: Pair;\n}\n\n" ++
  "".intercalate (stores.map (· ++ "\n")) ++
  "fn bump(p: &Outer, value: u64) -> result: unit writes(p.pair.left) {\n  set p^.pair.left = value;\n  return unit;\n}\n\n" ++
  "fn turn(p: &Outer, a: &u64, b: &u64) -> result: unit writes(p), writes(a), writes(b) {\n" ++
  "  for (i in 0_u64..2_u64) {\n" ++ "".intercalate ((extra ++ calls).map ("    " ++ · ++ "\n")) ++ "  }\n  return unit;\n}\n\n" ++
  "fn main() -> status: std::process::ExitStatus pure {\n  let inner = Pair(left: 1_u64, right: 7_u64);\n" ++
  "  let p = Outer(mark: 9_u64, pair: inner);\n  let a = 0_u64;\n  let b = 0_u64;\n  turn(p: &p, a: &a, b: &b);\n" ++
  "  let kept = p.pair.right;\n  return std::process::exit_status(code: 0_u8);\n}\n"

def outside : List String := ["store(slot: a, value: i);", "store(slot: b, value: 5_u64);"]

/-- The run of such a loop with its last two statements, from index `first`,
supplied as a site. -/
def part (what : String) (extra calls : List String) (first : Nat) : List String :=
  match DeclaredPlaces.treeOf (partText extra calls) with
  | none => [s!"{what}: the source has no tree"]
  | some tree =>
    let sites : List SourceSite := [{ fn := "turn", first := [0, 0, first], count := 2 }]
    let entries := [("turn", [0, 0, first]), ("turn", [0, 0, first + 1])]
    (failuresOf (withSites (subject tree) sites) (entries ++ entries) ++
      (failuresOf (withSites (subjectReleasing tree) sites) (entries ++ entries)).map ("released: " ++ ·)).map
        (s!"{what}: " ++ ·)

#eval show IO Unit from do
  let bad := part "a field below a field" ["set p^.pair.left = i;"] outside 1 ++
    part "a write on one way through the body" ["if i == 0_u64 {", "  set p^.pair.left = 4_u64;", "}"] outside 1 ++
    part "two fields at two depths" ["set p^.mark = i;", "set p^.pair.right = i;"] outside 2 ++
    part "a field set whole beside a part of it" ["set p^.pair.left = i;", "set p^.pair = Pair(left: 2_u64, right: i);"]
      outside 2 ++
    part "a call given the whole referent that writes a part" ["bump(p: p, value: i);"] outside 1 ++
    part "a loop in the loop" ["for (j in 0_u64..2_u64) {", "  set p^.pair.left = j;", "}"] outside 1 ++
    part "members that write the parts" [] ["store(slot: &p^.pair.left, value: i);", "store(slot: &p^.mark, value: 5_u64);"] 0
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

/-- The run of a loop that sets `pair.left`, with two changes made to its
symbolic code.

- The header lists `pair.right` instead. Its state does not cover the arrival,
  since STATE-1 compares a version with the store at the places the function's
  row names, so `Subject.failures` reports the step.
- The state after the assignment keeps the version its referent had before it,
  and has no row to compare it at. The state covers the arrival then and every
  step passes, so `drifted` alone reports it. -/
def partControl : List String :=
  match DeclaredPlaces.treeOf (partText ["set p^.pair.left = i;"] outside) with
  | none => ["the source has no tree"]
  | some tree =>
    let S := withSites (subject tree) [{ fn := "turn", first := [0, 0, 1], count := 2 }]
    let other := fun (h : HeaderInfo) => { h with writes := h.writes.map fun (r, c) =>
      (r, if c.path == [.field "pair", .field "left"] then { c with path := [.field "pair", .field "right"] } else c) }
    let sym := { S.F.sym with table := S.F.sym.table.map fun (q, i) =>
      (q, match i with | .header e acts h => .header e acts (other h) | i => i) }
    let wrong := { S with F := { S.F with sym }, states := Kernel.statesOf sym srcDerives }
    let after := SPt.of { fn := "turn", pos := [0, 0, 1] }
    let old := (S.state (SPt.of { fn := "turn", pos := [0, 0, 0] })).bind fun st => (S.state after).map fun now =>
      now.roots.foldl (init := now) fun now (r, _) =>
        match now.formal? r, now.rootVer r, st.rootVer r with
        | some _, some new, some ver =>
          if new == ver then now
          else { now.setRoot r ver with
            known := now.known.map fun (x, d) => (x, if x == r then { d with reads := [], writes := [] } else d) }
        | _, _, _ => now
    let stale := { S with states := (old.map (after, ·)).toList ++ S.states }
    (if (drifted S).isEmpty then [] else ["the code as it is drifts"]) ++
      (if wrong.failures.isEmpty then ["a header that lists the other field goes unnoticed"] else []) ++
      (if (drifted stale).isEmpty then ["a version kept from before the assignment goes unnoticed"] else []) ++
      stale.failures.map ("with the version from before the assignment: " ++ ·)

#eval show IO Unit from do
  unless partControl.isEmpty do throw (IO.userError ("\n".intercalate partControl))

/-! ## Supplied sites whose members do not follow each other -/

/-- How the program with the supplied sites ends in order. -/
def endOf (source : String) (sites : List SourceSite) : String :=
  match DeclaredPlaces.treeOf source with
  | none => "the source has no tree"
  | some tree =>
    let code : SiteCode := { base := { source := readSource tree, params := overlapCaseParams }, sites }
    match Kernel.run code {} 2000 with
    | .ended _ _ => "ended"
    | .stopped stops _ => toString (stops.filterMap fun (_, s) => match s with | .stuck why => some why | _ => none)
    | .outOfFuel _ => "out of fuel"

/-- A started call that is joined after the second of three calls. -/
def joinedLast : String := "".intercalate ((stores ++ ["fn give_back(x: u64) -> result: u64 pure waits {", "  return x;", "}", "",
  "fn main() -> status: std::process::ExitStatus pure waits {", "  let left = 0_u64;", "  let right = 0_u64;",
  "  let last = 0_u64;", "  let x = spawn give_back(x: 7_u64);", "  store(slot: &left, value: 1_u64);",
  "  store(slot: &right, value: 2_u64);", "  store(slot: &last, value: x);",
  "  return std::process::exit_status(code: 0_u8);", "}"]).map (· ++ "\n"))

/-- Two calls with an invariant statement between them. -/
def invariantBetween : String := text [] (two ++ ["  let one = 0_u64;", "  store(slot: &left, value: 1_u64);",
  "  invariant kept: one == 0_u64;", "  store(slot: &right, value: 2_u64);"])

def apart : String := "[a member that the next does not directly follow]"

-- The join after the last member is no member's to pass, so the first two
-- calls are a site; the three are none.
#guard endOf joinedLast [] == "ended"
#guard endOf joinedLast [at_ [4]] == "ended"
#guard endOf joinedLast [at_ [4] 3] == apart
#guard endOf invariantBetween [] == "ended"
#guard endOf invariantBetween [at_ [3]] == apart
#guard endOf invariantBetween [at_ [3] 3] == apart

-- Keep the source store fixed and omit the waiting members from the history.
private def innermostOnly (m : Machine SourcePt) : Machine SourcePt :=
  { m.asSource with trace := m.trace.map (m.readEvent m.running) }

#eval show IO Unit from do
  let source := text [] ["  if 0_u64 == 0_u64 {", "    let a = 1_u64;", "    let r = &a;",
    "    if 0_u64 == 0_u64 {", "      let x = r^;", "      let y = r^;", "    }",
    "    let k = 2_u64;", "  }", "  let z = 5_u64;"]
  let some tree := DeclaredPlaces.treeOf source | throw (IO.userError "missing nested reference tree")
  let S := subject tree
  let ms := inOrder S.code
  let n := binderName "r" [0, 0, 1]
  let localName := binderName "a" [0, 0, 0]
  let seen := ms.filterMap fun m => do
    let [(act, w)] := m.running | none
    let st ← m.strand? []
    let f :: _ := st.frames | none
    guard (f.point.phase == 0 && f.act == act && w.region.length == 5 && w.given.contains n)
    let outer ← st.frames.find? fun g => g.point.inside.any fun u => u.region == [0]
    let (j, targets, _) ← lastBind m.trace (.binding outer.act n)
    let original ← m.trace[j]?
    let r := Root.binding w.base n
    let target := Place.binding w.base localName
    let view := m.asStatements S.code
    let old := innermostOnly m
    return (w.region, !m.launchBinding original && targets == [Place.binding outer.act localName] &&
      sameHeld (view.store.root? r) (some (Held.ref target)) &&
      sameHeld (view.store.get? target) (some (.owned (.int 64 false 1))),
      (lastBind old.trace r).isNone && !refValid old.trace r,
      (lastBind view.trace r).any (fun b => b.1 == j && b.2.1 == [target]) && refValid view.trace r)
  let oldDiff := { S with view := innermostOnly }.differs
  unless whole S.code && noneTaken ms && oldDiff.length == 2 &&
      oldDiff.all (fun d => d.what == "valid" && d.name == n) do
    throw (IO.userError s!"innermost-only reference history: {repr oldDiff}")
  unless seen == [([0,0,2,0,0], true, true, true), ([0,0,2,0,1], true, true, true)] &&
      S.differs.isEmpty do
    throw (IO.userError s!"nested reference history: {repr seen}, {repr S.differs}")

-- [REF-2] A move ends the latest binding. Losing that binding also
-- gives false, so remove just the consumption and require validity again.
-- As in movedNested the sites are explicit and the stale use never runs.
#eval show IO Unit from do
  let source := text [] ["  if 0_u64 == 0_u64 {", DerivedSites.array "a" 3, DerivedSites.array "b" 3,
    "    let r = &a;", "    set r = &b;", "    let c = move b;", "    if 0_u64 == 0_u64 {",
    "      let x = 1_u64;", "      if 0_u64 == 1_u64 {", "        let y = r^[0_u64];", "      }",
    "    }", "    let k = 2_u64;", "  }", "  let z = 5_u64;"]
  let some tree := DeclaredPlaces.treeOf source | throw (IO.userError "missing moved rebind tree")
  let S := subject tree (some [at_ [0], at_ [0,0,5], at_ [0,0,5,0,0]])
  let ms := inOrder S.code
  let n := binderName "r" [0,0,2]
  let seen := ms.filterMap fun m => do
    let st ← m.strand? []
    let f :: _ := st.frames | none
    let w ← f.point.inside
    guard (f.point.phase == 0 && w.region.length == 5)
    let outer ← st.frames.find? fun g => g.point.inside.any fun u => u.region == [0]
    let (j, _, _) ← lastBind m.trace (.binding outer.act n)
    let r := Root.binding w.base n
    let b := Place.binding w.base (binderName "b" [0,0,1])
    let h := (m.asStatements S.code).trace
    let kept := h.filter fun e => match invEvOf (fun _ => none) e with
      | some (.consume p) => p != b
      | _ => true
    return (w.region, w.given.contains n, (lastBind h r).any (fun t => t.1 == j && t.2.1 == [b]),
      refValid h r, h.size == kept.size + 1 && refValid kept r)
  unless whole S.code && noneTaken ms &&
      seen == [([0,0,5,0,0], false, true, false, true), ([0,0,5,0,1], true, true, false, true)] do
    throw (IO.userError s!"moved rebind through nested copies: {repr seen}")

end OverlapStatesTesting

namespace LoopSelection

open Kernel Fixture OverlapStatesProbe

local instance : DecidableEq Ty := Ty.decEq

/-- The fixture's body reader uses short aliases for the exit type and function.
At the index event, compare the original store with the store the source sees.
The offset is the only symbol in this question. Its value is fixed even under
a change of the key identities. -/
def inspect (source : String) (pos : SPos) (expected : List Int) : Except String Unit := do
  let some tree := DeclaredPlaces.treeOf source | throw "missing tree"
  let S := subject tree
  let some inp := ReadBodies.Fixtures.inputsFrom (Modules.Fixtures.Forms.headText ++
    source.replace "std::process::" "") | throw "missing typed inputs"
  let .ok bodies := ReadBodies.readLaunched inp S.code.sites | throw "missing body"
  let ms := inOrder S.code
  let mut seen := []
  for m in ms do
    let some st := m.strand? [] | continue
    let f :: _ := st.frames | continue
    if f.point.pos != pos || f.point.phase != 0 then continue
    let some w := f.point.inside | throw "no member"
    unless w.region == pos.dropLast && S.code.iteration w do throw s!"wrong member {w.region}"
    let some (fn, j) := S.code.nodeOf bodies f.point | throw "no node"
    let some b := bodies.prog[fn]? | throw "no function"
    let some node := b.nodes[j]? | throw "no index node"
    let some event := node.evs.head? | throw "missing event"
    let some p := event.places.find? (·.steps.length == 2) | throw "missing index"
    let [.deref, .index ty i] := p.steps | throw "wrong index path"
    let some x := b.syms.lookup i | throw "no offset name"
    let some (.owned (.int 64 false n)) := m.store.get? (Place.binding f.act x) | throw "missing i"
    let q := Query.ltLen i { p with steps := [.deref] }
    let val : Valuation := fun _ => n.toNat
    let .binding name := p.root | throw "expected the local holder"
    let holder := w.place f.act (Place.binding f.act name)
    let some actual := (selStep inp.tc val m.store (.one holder) .deref).bind
        (fun u => selStep inp.tc val m.store u (.index ty i)) | throw "actual path"
    let some viewed := concretize inp.tc val (m.asStatements S.code).store f.readAct p | throw "source path"
    unless (viewed.capture []).same ((actual.capture []).renamed (viewNames m.running)) do
      throw "selected different storage"
    let .ok _ es _ := execRow st.reach (Code.rowAt S.code f.point f.act) m.store [] | throw "no row"
    let .one target := actual | throw "expected element"
    let writes := match event with | .assign .. => true | _ => false
    unless (RowEvent.accesses es).any (fun a =>
        a.place == target && a.kind == (if writes then .write else .read)) do
      throw "selection missing from actual accesses"
    let raw := q.holds inp.tc val m.store f.readAct
    let own := q.holds inp.tc val m.store f.act
    let viewed := q.holds inp.tc val (m.asStatements S.code).store f.readAct
    let answer := prOfStates srcDerives noHeads bodies.prog
      (fun a k => if (a, k) == (fn, j) then S.state (SPt.of f.point) else none) fn j q
    unless w.base == f.readAct && f.act != f.readAct && !i.keyed && answer && !raw && own && viewed do
      throw s!"iteration {n}, derived {answer}, raw {raw}, own {own}, viewed {viewed}"
    seen := seen ++ [n]
  unless seen == expected && noneTaken ms && (ms.getLast?.bind (·.ended)).isSome do
    throw s!"incomplete run, found {seen}"

/-- The two empty ranges have the same exit, one before this run has had
any member and one after an iteration has returned. -/
def emptyRanges : Except String Unit := do
  let empty := ["  for (i in 2_u64..1_u64) {", "    set a[i] = i;", "  }"]
  -- Keep the three loops out of a surrounding run of statements.
  let some tree := DeclaredPlaces.treeOf (text [] ([DerivedSites.array "a" 3] ++ empty ++
    ["  invariant first: 1_u64 == 1_u64;"] ++ DerivedSites.times 1 ["    set a[i] = i;"] ++
    ["  invariant last: 1_u64 == 1_u64;"] ++ empty)) | throw "missing empty ranges"
  let S := subject tree
  let visits := S.run.visits
  let issues := S.failures ++ S.projectionFailures ++ (loopAt "main" [3] [0]).check S.code visits
  unless issues.isEmpty do throw s!"empty ranges {issues}"
  for p in [[1], [5]] do
    let failures := (loopAt "main" p []).check S.code visits
    unless failures.isEmpty do throw s!"empty loop {failures}"
    let some exit := visits.find? (fun x => x.frame.point.pos == p && x.frame.point.phase == leavePhase 1) |
      throw "no exit"
    let name := binderName "i" (p ++ [0])
    let some (.owned (.int 64 false 2)) := exit.raw.store.get? (Place.binding exit.frame.readAct name) |
      throw "empty loop lost its lower bound"
    unless exit.raw.members.isEmpty == (p == [1]) do throw "wrong preceding members"

/-- Check the actual member identities and both readings of the binder. Changing
only the second physical binder must fail the numeric check. -/
def endpoints (lo hi : Nat) (expected : List Int) : Except String Unit := do
  let source := text [] [s!"  for (i in {lo}_u64..{hi}_u64) " ++ "{", "    let x = i;", "  }"]
  let some tree := DeclaredPlaces.treeOf source | throw "missing endpoint tree"
  let S := subject tree
  let target := loopAt "main" [0] expected
  let visits := S.run.visits
  let failures := S.failures ++ S.projectionFailures ++ target.check S.code visits
  unless failures.isEmpty do throw s!"range {lo}..{hi}: {failures}"
  let name := binderName "i" [0, 0]
  let some final := visits.find? (fun x => x.frame.point.pos == [0] && x.frame.point.phase == leavePhase 1) |
    throw "no loop exit"
  unless sameHeld (final.raw.store.root? (.binding final.frame.readAct name))
      (some (.owned (.int 64 false (max lo hi)))) do throw "wrong exit binder"
  if expected.length > 1 then
    let stale := visits.map fun x =>
      if x.frame.point.pos == [0, 0, 0] && x.frame.point.phase == 0 &&
          (x.raw.members.lookup x.frame.origin).any (·.index == 1) then
        let store := x.raw.store.setRoot (.binding x.frame.act name) (some (.owned (.int 64 false lo)))
        { x with raw := { x.raw with store } }
      else x
    let [why] := target.check S.code stale | throw "expected exactly one stale binder"
    unless why.endsWith "wrong binder at iteration 1" do throw s!"unexpected failure {why}"

/-- Two bindings belong to an enclosing member. Only the reference to the
surviving activation may replace its previous value. -/
def handBackTargets : Bool := Id.run do
  let base : ActId := ([], 0)
  let parent : ActId := ([0], 0)
  let own : ActId := ([0, 1], 0)
  let w : MemberAt := ⟨"main", [0, 0], base, [("r", parent), ("q", parent)], [], [], ["r", "q"]⟩
  let old := Held.ref (Place.binding base "a")
  let kept := Held.ref (Place.binding parent "b")
  let localRef := Held.ref (Place.binding own "c")
  let t := bindArgs (bindArgs (bindArgs {} base [("a", .owned (.int 64 false 1))]) parent
    [("r", old), ("q", old), ("b", .owned (.int 64 false 2))]) own
    [("r", kept), ("q", localRef), ("c", .owned (.int 64 false 3))]
  let .ok u _ (.ret []) := execRow {} (w.handBack own) t [] | return false
  return sameHeld (u.root? (.binding parent "r")) (some kept) &&
    sameHeld (u.root? (.binding parent "q")) (some old) && (u.root? (.binding base "r")).isNone

#eval show IO Unit from do
  unless handBackTargets do throw (IO.userError "wrong handback")
  for (lo, hi, expected) in [(4, 6, [4, 5]), (4, 4, []), (2^64 - 2, 2^64 - 1, [18446744073709551614])] do
    if let .error why := endpoints lo hi expected then throw (IO.userError why)
  if let .error why := emptyRanges then throw (IO.userError why)
  let some (_, source, _) := referencePrograms.find? (·.1 == "through an iteration's copy") |
    throw (IO.userError "missing program")
  if let .error why := inspect source [2, 0, 1] [0, 1, 2] then throw (IO.userError why)
  let nested := text [] [DerivedSites.array "a" 2, "  let r = &a;", "  for (i in 0_u64..2_u64) {",
    "    let q = r;", "    for (j in 0_u64..2_u64) {", "      let x = q^[j];", "    }", "  }"]
  if let .error why := inspect nested [2, 0, 1, 0, 0] [0, 1, 0, 1] then throw (IO.userError s!"nested {why}")

end LoopSelection

namespace OrderedSelectionProbe

open Kernel

variable {P T : Type} {g : Root → Root} {ok : Held → Prop} {s t : Store}

theorem cut {D : String → Control P → Prop} {C : Control P → Control P → Prop}
    {r u : Row P} (h : RowAlong g ok D C r u) (p q : P) (i : Nat) :
    RowAlong g ok D (fun _ _ => True) (Row.beforeAccess p i r) (Row.beforeAccess q i u) := by
  induction i generalizing r u with
  | zero => exact .finish trivial
  | succ i ih =>
    cases h with
    | read a k => exact .read a fun v hv => ih (k v hv)
    | consume a b k => exact .consume a b fun v hv => ih (k v hv)
    | write a v hv next => exact .write a v hv (ih next)
    | claim a hu ho k => exact .claim a hu ho fun v hv => ih (k v hv)
    | outside why => exact .outside why
    | refused bad => exact .refused bad
    | finish => exact .finish trivial

theorem prefixes {D : String → Control P → Prop} {C : Control P → Control P → Prop}
    {r u : Row P} (h : RowAlong g ok D C r u) (p q : P) (i : Nat)
    (names : RootMap g) (inj : ∀ a b, g a = g b → a = b) (owned : ∀ v, ok (.owned v))
    {R : StrandReach} (plain : R.redirect = []) (seen : NamedAs g ok s t) :
    ResultAlong g ok D (fun _ _ => True) (execRow R (Row.beforeAccess p i r) s [])
      (execRow R (Row.beforeAccess q i u) t []) :=
  (cut h p q i).run names inj owned plain [] seen

theorem home {m : Machine SourcePt} {xs ys : List (ActId × MemberAt)} {a : ActId} {w : MemberAt}
    (running : m.running = xs ++ (a, w) :: ys) (apart : ∀ y ∈ xs ++ ys, w.ApartFrom a y)
    (x : String) :
    (w.place a (Place.binding a x)).renamed (viewNames m.running) = Place.binding w.base x := by
  obtain ⟨names, fixed⟩ := viewNames_member apart
  rw [running, names]
  change ((w.place a (Place.binding a x)).renamed (w.exchange a)).renamed (viewNames (xs ++ ys)) = _
  rw [w.exchange_place]
  simp only [Place.renamed, Place.binding, w.inBase_own, fixed]

def renamed (g : Root → Root) : Sel → Sel
  | .one p => .one (p.renamed g)
  | .elems b es => .elems ⟨b.toPlace.renamed g, b.keyed⟩ (es.map (Place.renamed g))

theorem capture (sel : Sel) : (renamed g sel).capture [] = (sel.capture []).renamed g := by
  cases sel <;> rfl

theorem word (seen : NamedAs g ok s t) (p : Place) (i : Nat) :
    wordAt t (p.renamed g) i = wordAt s p i := by
  unfold wordAt
  rw [show (p.renamed g).below [i] = (p.below [i]).renamed g from rfl, seen.get]
  cases s.get? (p.below [i]) with
  | none => rfl
  | some h => cases h <;> rfl

theorem index (seen : NamedAs g ok s t) (tc : TypeCells T) (v : Valuation)
    (u : Sel) (ty : T) (i : Sym) :
    selStep tc v t (renamed g u) (.index ty i) =
      (selStep tc v s u (.index ty i)).map (renamed g) := by
  cases u with
  | one p =>
    have eq : descriptor t (p.renamed g) = descriptor s p := by simp only [descriptor, word seen]
    simp only [renamed, selStep, eq]
    cases descriptor s p with
    | none => rfl
    | some d => obtain ⟨n, h, c⟩ := d; rfl
  | elems b es =>
    simp only [renamed, selStep, List.getElem?_map]
    cases es[v i]? <;> rfl

theorem indexed [DecidableEq T] (seen : NamedAs g ok s t) (tc : TypeCells T) (v : Valuation)
    (a : ActId) (x : String) (ty : T) (i : Sym) (q : Place)
    (name : q.renamed g = Place.binding a x) {actual : Sel}
    (hit : (selStep tc v s (.one q) .deref).bind
      (fun u => selStep tc v s u (.index ty i)) = some actual) :
    ∃ viewed, concretize tc v t a ⟨.binding x, [.deref, .index ty i]⟩ = some viewed ∧
      viewed.capture [] = (actual.capture []).renamed g := by
  have deref : selStep tc v t (.one (q.renamed g)) .deref =
      (selStep tc v s (.one q) .deref).map (renamed g) := by
    simp only [selStep, seen.get]
    cases s.get? q with
    | none => rfl
    | some h => cases h <;> rfl
  refine ⟨renamed g actual, ?_, capture _⟩
  change (selStep tc v t (.one (Place.binding a x)) .deref).bind
    (fun u => selStep tc v t u (.index ty i)) = _
  rw [← name, deref]
  cases z : selStep tc v s (.one q) .deref with
  | none => rw [z] at hit; contradiction
  | some u =>
    rw [z] at hit
    exact (index seen tc v u ty i).trans (congrArg (Option.map (renamed g)) hit)

#print axioms prefixes
#print axioms home
#print axioms indexed

open Fixture OverlapStatesProbe

#eval show IO Unit from do
  let source := text [] ["  let x = 1_u64;", "  let y = x;", "  if x == 1_u64 {",
    "    let r = &x;", "    set r = &y;", "    let k = 3_u64;", "    set r^ = k;", "  }",
    "  let z = 5_u64;"]
  let some tree := DeclaredPlaces.treeOf source | throw (IO.userError "no rebinding tree")
  let S := subject tree (some [{ fn := "main", first := [2], count := 2 },
    { fn := "main", first := [2, 0, 1], count := 2 }])
  let r := binderName "r" [2, 0, 0]
  let x := Place.binding ([], 0) (binderName "x" [0])
  let y := Place.binding ([], 0) (binderName "y" [1])
  let ms := inOrder S.code
  let mut owners := []
  let mut resumed := []
  for m in ms do
    let some st := m.strand? [] | continue
    let f :: _ := st.frames | continue
    let some w := f.point.inside | continue
    if w.region == [2, 0, 1] && f.point.phase == memberReturnPhase then
      let dest := w.owner f.act r
      let .ok after es (.ret []) := execRow st.reach (Code.rowAt S.code f.point f.act) m.store [] |
        throw (IO.userError "no return")
      unless dest != f.act && dest != f.readAct &&
          sameHeld (m.store.root? (.binding dest r)) (some (.ref x)) &&
          sameHeld (after.root? (.binding dest r)) (some (.ref y)) &&
          es.any (fun e => match e with
            | .refBind root ts _ => root == .binding dest r && ts == [y]
            | _ => false) do throw (IO.userError "wrong binding at return")
      owners := owners ++ [dest]
    if f.point.pos == [2, 0, 3] && f.point.phase == 0 then
      let g := viewNames m.running
      let holder := w.place f.act (Place.binding f.act r)
      let .ok _ es _ := execRow st.reach (Code.rowAt S.code f.point f.act) m.store [] |
        throw (IO.userError "no resumed row")
      unless holder == Place.binding f.act r && holder.renamed g == Place.binding f.readAct r &&
          sameHeld (m.store.get? holder) (some (.ref y)) &&
          sameHeld ((m.asStatements S.code).store.get? (holder.renamed g)) (some (.ref (y.renamed g))) &&
          (RowEvent.accesses es).any (fun a => a.kind == .write && a.place == y) &&
          !(RowEvent.accesses es).any (fun a => a.kind == .write && a.place == x) do
        throw (IO.userError "wrong target in continuation")
      resumed := resumed ++ [f.act]
  unless owners.length == 1 && owners == resumed && noneTaken ms && (ms.getLast?.bind (·.ended)).isSome do
    throw (IO.userError s!"return and continuation {repr owners}, {repr resumed}")

end OrderedSelectionProbe
