import Whitefoot.CallProof.ReturnOrigins
import Whitefoot.CallProof.Reasons
import Whitefoot.CallProof.HandBackAccess
import Whitefoot.TypingProof
import Fixtures.OverlapStates
import Whitefoot.ArgumentPaths
import Fixtures.ReadBodyRows
import Whitefoot.ReadBodies.Launches
import Whitefoot.OwnProofs.NamedAnswers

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
  let sites : List InnerSite := [
    { first := a, outer := [parent], members := [.statement a a, .statement a [1, 0, 1]] },
    { first := b, outer := [parent], members := [.statement b b, .statement b [1, 0, 3]] }]
  [{ at_ [1] with inner := sites }, { at_ a with outer := [parent] }, { at_ b with outer := [parent] }]

def armSites : List SourceSite :=
  let parent := SoloMember.iteration [2]
  let a := [2, 0, 0, 0, 0]
  let sites : List InnerSite :=
    [{ first := a, outer := [parent], members := [.statement a a, .statement a [2, 0, 0, 0, 1]] }]
  [at_ [0], { fn := "main", first := [2], form := .loop, inner := sites }, { at_ a with outer := [parent] }]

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
def inspectWith (source : String) (pos : SPos) (expected : List Int) (typed : Bool) : Except String Unit := do
  let some tree := DeclaredPlaces.treeOf source | throw "missing tree"
  let S := subject tree
  let some inp := ReadBodies.Fixtures.inputsFrom (Modules.Fixtures.Forms.headText ++
    source.replace "std::process::" "") | throw "missing typed inputs"
  let .ok bodies := ReadBodies.readLaunched inp S.code.sites | throw "missing body"
  -- The state fixture assumes a vacant target. Retain its four-access
  -- assignment and separately execute the body's displacement decision.
  let S := if typed then
      { S with code := { S.code with base := { S.code.base with params :=
        { S.code.base.params with displaced := (bodies.params inp.tc inp.prm).displaced } } } }
    else S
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
    let k := if writes then (if typed then 5 else 3) else 2
    let acc := RowEvent.accesses es
    let some a := acc[k]? | throw s!"missing access {k} of {acc.length}"
    unless a.place == target && a.kind == (if writes then .write else .read) do
      throw s!"wrong access {k}, expected {acc.findIdx (fun z => z.place == target && z.kind == (if writes then .write else .read))}"
    let pr := prOfStates srcDerives noHeads bodies.prog
      (fun a k => if (a, k) == (fn, j) then S.state (SPt.of f.point) else none)
    let some (c, input, nd) := nodeAt? inp.tc bodies.prog pr fn j | throw "missing node input"
    let static := nodeAccesses (keyWidths val) c input nd.evs
    let g := viewNames m.running
    let nodes : NodeMap SourcePt Ty := { node := S.code.nodeOf bodies }
    let start := (m.asStatements S.code).store
    if writes && !typed then
      unless acc.length == 4 && static.length == 6 do throw "unexpected displacement control"
    else
      unless acc.length == static.length do throw s!"counts {acc.length} and {static.length}"
    for l in [:acc.length] do
      let some sa := static[l]? | throw "missing static access"
      let some actualAccess := acc[l]? | throw "missing physical access"
      let .ok now prior _ := execRow st.reach (Row.beforeAccess f.point l
          (Code.rowAt S.code f.point f.act)) m.store [] | throw "missing access prefix"
      let current := now.renamed g
      let types := stackRootTy bodies.prog nodes (readFrames nodes st.frames) current
      let covered := accessMatches inp.tc val start current f.readAct [] (actualAccess.renamed g) sa
      let held := accessHeld c val start current types f.readAct (prior.map (RowEvent.renamed g)) (actualAccess.renamed g) sa
      let vacant := writes && !typed && l == k
      unless (RowEvent.accesses prior).length == l && covered == !vacant && held do
        throw s!"typed {typed}, access {l} at {n}, covered {covered}, held {held}, static count {static.length}"
    let wrong : Valuation := fun _ => if n == 0 then 1 else 0
    let some shifted := concretize inp.tc wrong (m.asStatements S.code).store f.readAct p | throw "wrong index missing"
    if (shifted.capture []).same ((actual.capture []).renamed (viewNames m.running)) then
      throw "a different in-bounds index selected the same slot"
    unless q.answerHolds inp.tc val (m.asStatements S.code).store f.readAct do
      throw "ownership length answer missing"
    let raw := q.holds inp.tc val m.store f.readAct
    let own := q.holds inp.tc val m.store f.act
    let viewed := q.holds inp.tc val (m.asStatements S.code).store f.readAct
    let answer := pr fn j q
    unless w.base == f.readAct && f.act != f.readAct && !i.keyed && answer && !raw && own && viewed do
      throw s!"iteration {n}, derived {answer}, raw {raw}, own {own}, viewed {viewed}"
    seen := seen ++ [n]
  unless seen == expected && noneTaken ms && (ms.getLast?.bind (·.ended)).isSome do
    throw s!"incomplete run, found {seen}"

def inspect (source : String) (pos : SPos) (expected : List Int) : Except String Unit := do
  inspectWith source pos expected false
  inspectWith source pos expected true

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
  let row := w.handBack own
  let .ok u es (.ret []) := execRow {} row t [] | return false
  let [.access rd none, .access wr none, .refBind dest [target] _, .access skip none] := es
    | return false
  unless rd == HandBack.read own "r" && wr == HandBack.write parent "r" &&
    dest == .binding parent "r" && target == Place.binding parent "b" &&
    skip == HandBack.read own "q" do return false
  let some before := row.storeBefore {} (default : SourcePt) t 1 | return false
  let some later := row.storeBefore {} (default : SourcePt) t 2 | return false
  unless sameHeld (before.root? dest) (some old) && sameHeld (later.root? dest) (some kept) do
    return false
  let copy := copyPlace own 0
  let reach : StrandReach := { redirect := [({ toPlace := Place.binding parent "r" }, copy)] }
  let .ok moved events (.ret []) := execRow reach row (t.setRoot copy.root (some old)) []
    | return false
  let [.access _ none, .access redirected none, .refBind physical _ _, .access _ none] := events
    | return false
  unless redirected.place == copy && physical == copy.root &&
    sameHeld (moved.root? dest) (some old) && sameHeld (moved.root? physical) (some kept) do
    return false
  -- An empty range is a reference, even though it records no selected
  -- elements. A value that is none leaves the receiver as it was.
  let source := Root.binding own "r"
  let empty := Held.range (Place.binding parent "b").run []
  let .ok ranged [.access _ none, .access _ none, .refBind root [] _, .access _ none] (.ret []) :=
    execRow {} row (t.setRoot source (some empty)) [] | return false
  unless root == dest && (ranged.dropActivation own).holdsReference dest do return false
  let scalar := Held.owned (.int 64 false 7)
  let .ok raw [.access first none, .access second none] (.ret []) :=
    execRow {} row (t.setRoot source (some scalar)) [] | return false
  unless first == HandBack.read own "r" && second == HandBack.read own "q" &&
    sameHeld (raw.root? dest) (some old) do return false
  let .ok skipped [.access only none] (.ret []) :=
    execRow {} (({ w with bound := ["q"] } : MemberAt).handBack own) t [] | return false
  unless only.kind == .read && only.place == Place.binding own "q" &&
      sameHeld (skipped.root? (.binding parent "q")) (some old) do return false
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

#eval show IO Unit from do
  let nested := text [] [DerivedSites.array "a" 2, "  let r = &a;", "  for (i in 0_u64..2_u64) {",
    "    let q = r;", "    for (j in 0_u64..2_u64) {", "      let x = q^[j];", "    }", "  }"]
  if let .error why := inspect nested [2, 0, 1, 0, 0] [0, 1, 0, 1] then throw (IO.userError s!"nested {why}")

end LoopSelection

namespace OrderedSelection

open Kernel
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
          ((RowEvent.accesses es)[2]?).any (fun a => a.kind == .write && a.place == y) &&
          !(RowEvent.accesses es).any (fun a => a.kind == .write && a.place == x) do
        throw (IO.userError "wrong target in continuation")
      resumed := resumed ++ [f.act]
  unless owners.length == 1 && owners == resumed && noneTaken ms && (ms.getLast?.bind (·.ended)).isSome do
    throw (IO.userError s!"return and continuation {repr owners}, {repr resumed}")

end OrderedSelection

namespace OrderedSelection

open Kernel

/-- Looking only at the program being executed cannot establish the
all-sources displacement law used by the row correspondence. -/
private def otherSource (src : Source) (prm : RowParams) : RowParams :=
  { prm with displaced := fun arg pt a =>
      if arg.aliases.length = src.aliases.length then prm.displaced arg pt a
      else if a.2 = 0 then none else some .vacant }

example (src : Source) (prm : RowParams) :
    (otherSource src prm).displaced src = prm.displaced src ∧
    ¬ RowsAlong.ReaderFollows (otherSource src prm) := by
  constructor
  · funext pt a
    simp [otherSource]
  · intro follows
    have eq := follows.displaced { src with aliases := ("", []) :: src.aliases }
      default ([], 0) ([], 1)
    simp [otherSource] at eq

end OrderedSelection

namespace OrderedAnswers

open Kernel

theorem no_raw_state {C P T : Type} [Code C P] [PointReading P] [DecidableEq T]
    {c : C} {env : Env} {tc : TypeCells T} {pr : Nat → Nat → Query T → Bool}
    {nodes : NodeMap P T} {val : Machine P → Frame P → Valuation}
    {m : Machine P} {viewed : Store} {s st f k j} {q : Query T}
    (running : RunningFrame c env m s st f) (node : nodes f.point = some (k, j))
    (yes : pr k j q = true) (missing : q.answerHolds tc (val m f) m.store f.readAct = false)
    (answers : AnswersIn c env tc pr nodes val m viewed) :
    q.answerHolds tc (val m f) viewed f.readAct = true ∧
      ¬ ProvesHoldsAt c env tc pr nodes val m := by
  refine ⟨InOrder.answerAt answers running node (KeyVals.refl _) yes, ?_⟩
  intro raw
  have bad := raw s st f k j running node _ (KeyVals.refl _) q yes
  rw [missing] at bad
  contradiction

#print axioms no_raw_state

end OrderedAnswers

namespace OrderedSelection
open Kernel

-- The write appends two records. A losing claim and a repeated read
-- append one each. The uninitialized binding is the first failed read.
private def prefixChecks : Bool := Id.run do
  let own : ActId := ([7], 0)
  let base : ActId := ([], 0)
  let g := swapOwner base (fun _ => own)
  let r := Place.binding own "r"
  let x := Place.binding own "x"
  let y := Place.binding own "y"
  let bad := Place.binding own "uninitialized"
  let initial : Store := { acts := [own, base], roots := [(r.root, .ref x),
    (x.root, .owned (.int 64 false 1)), (y.root, .owned (.int 64 false 1))] }
  let failAt : Row Nat := .read bad fun _ => .finish (.goto 1)
  let claim : Row Nat := .claim y (fun _ => none) fun _ => .read y fun _ => failAt
  let row := Row.write r (.ref y) claim
  let .ok now es _ := execRow {} (Row.beforeAccess 0 3 row) initial [] | return false
  let .stuck _ := execRow {} row initial [] | return false
  let .access a none := failAt.attempt {} | return false
  let some v := (now.renamed g).root? (.binding base "r") | return false
  let z := MemberSelections.renamed g (.elems x.run [])
  let pair := MemberSelections.renamed g (.elems x.run [x, y])
  let same := fun (s : Sel) (b : RunBase) (ps : List Place) =>
    (s.capture []).same ((Held.range b ps).renamed g)
  return es.length == 4 && (RowEvent.accesses es).map (·.place) == [r, y, y] &&
    a.place == bad && (row.storeBefore {} 0 initial 4).isNone &&
    (claim.claimed {} now).any (·.same (.owned (.int 64 false 1))) &&
    v.same (.ref (y.renamed g)) && !v.same (.ref (x.renamed g)) &&
    !v.same (.ref y) && same z x.run [] && !same z y.run [] && !same z ⟨x, none⟩ [] &&
    same pair x.run [x, y] && !same pair x.run [y, x]

#eval show IO Unit from do
  unless prefixChecks do throw (IO.userError "ordered prefix, claim, failure or capture mismatch")

end OrderedSelection

namespace OrderedReturnChecks
open Kernel DescribeProof.Loop

private def body : Body Unit := { locals := [("r", (), .ref)] }
private def own : ActId := ([0], 0)
private def outer : Place := Place.binding ([], 0) "a"
private def selfMember : MemberAt := ⟨"main", [0], ([], 0), [], [], [], ["r", "r"]⟩
private def held (es : List Place) : Held := .range outer.run es
private def before (es : List Place) : Store :=
  ({} : Store).setRoot (.binding own "r") (some (held es))

private theorem classified (es : List Place) :
    ReturnValue body (fun _ => some false) "r" (held es) :=
  ⟨⟨(), rfl⟩, .elems outer.run es, rfl, rfl⟩

example : ¬ ReturnValue body (fun _ => some true) "r" (held []) := by
  rintro ⟨_, z, sel, kind⟩
  obtain rfl := Option.some.inj sel
  cases kind

example (different : RunBase) (ne : different ≠ outer.run) :
    (held []).sel? ≠ some (.elems different []) := by
  intro eq
  have same : Sel.elems outer.run [] = .elems different [] := Option.some.inj eq
  exact ne (Sel.elems.inj same).1.symm

variable (tc : TypeCells Unit)
  (word : ∀ v, fitsTy tc tc.word v = true ↔ v.isInt 64 false = true)

include word in
example : fitsTy tc tc.word (.int 64 false (↑(2 ^ 64 : Nat))) ≠ true := by
  intro fits
  exact (Nat.lt_irrefl _) ((lengthWord word (2 ^ 64)).mp fits)

include word in
example : fitsTy tc tc.word (.int 64 false (↑(2 ^ 64 - 1 : Nat))) = true :=
  (lengthWord word (2 ^ 64 - 1)).mpr (by decide)

include word in
private theorem repeated (es : List Place) (few : es.length < 2 ^ 64) :
    RowAnswers tc {} (Row.handBackEach (P := SourcePt) own (selfMember.owner own) ["r", "r"])
      [some (.run false), some (.run false)] (before es) := by
  refine handBackAnswers (b := body) (runs := fun _ => some false) (w := selfMember)
    (own := own) (ns := ["r", "r"]) (t := before es) (r := {}) (tc := tc) rfl ?_
  intro x mem v get
  have eq : x = "r" := by simpa using mem
  subst x
  rw [before, Store.root?_setRoot_self] at get
  cases get
  exact (classified es).admits word few

include word in
example : RowAnswers tc {} (Row.handBackEach (P := SourcePt) own (selfMember.owner own) ["r", "r"])
    [some (.run false), some (.run false)] (before []) :=
  repeated tc word [] (by decide)

include word in
example : RowAnswers tc {} (Row.handBackEach (P := SourcePt) own (selfMember.owner own) ["r", "r"])
    [some (.run false), some (.run false)] (before [outer]) :=
  repeated tc word [outer] (by decide)

end OrderedReturnChecks

namespace HandBackChecks
open Kernel

private def parent : ActId := ([], 0)
private def child : ActId := ([0], 0)
private def owner (_ : String) := parent
private def body : Body Unit := { locals := [("r", (), .ref)] }
private def row : Row SourcePt := Row.handBackEach child owner ["r"]
private def target (act : ActId) := Held.ref (Place.binding act "x")
private def beforeRow (act : ActId) :=
  bindArgs (bindArgs {} parent [("r", Held.ref (Place.binding parent "old"))]) child [("r", target act)]
private def reads := [RowEvent.access (HandBack.read child "r") none]

private theorem shape : MemberEndRow child row := ⟨owner, ["r"], rfl⟩

example : row ≠ .finish (.ret []) := by intro eq; cases eq

example (r : StrandReach) (s : Store) (why : String)
    (stuck : execRow r row s [] = .stuck why) : ¬ L6Stuck why :=
  (CallProof.row_reason shape.ends stuck).resolve_left id

private theorem checked (tc : TypeCells Unit) (act : ActId) (after : Store) (es : List RowEvent)
    (steps : HandBack.Steps child owner {} ["r"] (beforeRow act) [] after es) :
    execRow {} row (beforeRow act) [] = .ok after es (.ret []) ∧
      HandBackReads tc [body] (fun _ _ => none) {} child (beforeRow act) row := by
  refine ⟨HandBack.Steps.run rfl steps, .inr ⟨owner, "r", [], after, es, 0, body, rfl, rfl, steps, rfl, ?_, ?_⟩⟩
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨(), rfl⟩
  · intro h _ get
    have eq : some (target act) = some h := get
    obtain rfl := Option.some.inj eq
    refine ⟨True.intro, ?_⟩
    by_cases leaves : HandBack.departing child (target act) = true
    · simp only [ite_eq_left leaves]
      exact True.intro
    · simp only [ite_eq_right leaves]
      exact fun _ _ _ => True.intro

example (tc : TypeCells Unit) :
    execRow {} row (beforeRow child) [] = .ok (beforeRow child) reads (.ret []) ∧
      HandBackReads tc [body] (fun _ _ => none) {} child (beforeRow child) row :=
  checked tc child _ _ (.skip (v := target child) rfl rfl rfl (.done _ _))

private def written := (beforeRow parent).setRoot (.binding parent "r") (some (target parent))
private def events := reads ++ RowEvent.ofWrite (HandBack.write parent "r") (Place.binding parent "r") (target parent)

-- The same stores and traces as the typing controls. The access index
-- counts only accesses, while ofWrite also records the new binding.
example : CallProof.HandBackVisit {} child parent "r" reads 0
    (HandBack.read child "r") (beforeRow child) :=
  ⟨[], [], target child, rfl, rfl, .inl ⟨rfl, rfl, rfl, rfl⟩⟩

example : CallProof.HandBackVisit {} child parent "r" events 0
    (HandBack.read child "r") (beforeRow parent) :=
  ⟨[], [], target parent, rfl, rfl,
    .inr ⟨rfl, rfl, ⟨written, rfl⟩, rfl, .inl ⟨rfl, rfl⟩⟩⟩

example : CallProof.HandBackVisit {} child parent "r" events 1
    (HandBack.write parent "r") (beforeRow parent) :=
  ⟨[], [], target parent, rfl, rfl,
    .inr ⟨rfl, rfl, ⟨written, rfl⟩, rfl, .inr ⟨rfl, rfl⟩⟩⟩

private theorem one_access (a : Access) (q : Place) (v : Held) :
    (RowEvent.accesses (RowEvent.ofWrite a q v)).length = 1 := by
  unfold RowEvent.ofWrite
  split <;> rfl

/-- The write has access number 1 and no other. -/
private theorem wrong_index {n : Nat} {now : Store} (ne : n ≠ 1) :
    ¬ CallProof.HandBackVisit {} child parent "r" events n (HandBack.write parent "r") now := by
  rintro ⟨pre, tail, v, _, _, ⟨_, _, _, same⟩ | ⟨_, _, _, eq, ⟨_, same⟩ | ⟨place, _⟩⟩⟩
  · have kind : AccessKind.write = .read := congrArg Access.kind same
    cases kind
  · have kind : AccessKind.write = .read := congrArg Access.kind same
    cases kind
  · have count : 2 = (RowEvent.accesses pre).length + 1 + 1 + (RowEvent.accesses tail).length := by
      have h := congrArg (fun es => (RowEvent.accesses es).length) eq
      simp only [RowEvent.accesses_append, List.length_append, one_access] at h
      exact h
    omega

/-- The child's own binding does not receive the value. -/
private theorem wrong_receiver {n : Nat} {now : Store} :
    ¬ CallProof.HandBackVisit {} child parent "r" events n (HandBack.write child "r") now := by
  rintro ⟨pre, tail, v, _, _, ⟨_, _, _, same⟩ | ⟨_, _, _, _, ⟨_, same⟩ | ⟨_, same⟩⟩⟩
  · have kind : AccessKind.write = .read := congrArg Access.kind same
    cases kind
  · have kind : AccessKind.write = .read := congrArg Access.kind same
    cases kind
  · have root : Root.binding child "r" = .binding parent "r" := congrArg (fun a => a.place.root) same
    have act : (([0], 0) : ActId) = ([], 0) := (Root.binding.inj root).1
    cases act

private def recorded (act : ActId) :=
  reads ++ RowEvent.ofWrite (HandBack.write parent "r") (Place.binding parent "r") (target act)

/-- The targets that the records bind. -/
private def bound (es : List RowEvent) : List (List Place) :=
  es.filterMap fun
    | .refBind _ ts _ => some ts
    | .access _ _ => none

/-- The value written is the one the private binding holds. The records of
another value are no visit at any access number. -/
private theorem wrong_value {held shown : ActId} (ne : held ≠ shown)
    (stays : HandBack.departing child (target held) = false) {n : Nat} {a : Access} :
    ¬ CallProof.HandBackVisit {} child parent "r" (recorded shown) n a (beforeRow held) := by
  rintro ⟨pre, tail, v, _, get, rest⟩
  have value : some (target held) = some v := get
  obtain rfl := Option.some.inj value
  rcases rest with ⟨leaves, _⟩ | ⟨_, _, _, eq, _⟩
  · rw [stays] at leaves
    cases leaves
  · have mem : [Place.binding held "x"] ∈ bound (recorded shown) := by
      rw [eq]
      simp only [bound, List.filterMap_append]
      exact List.mem_append_left _ (List.mem_append_right _
        (show _ ∈ [[Place.binding held "x"]] from List.mem_singleton.mpr rfl))
    have same : [Place.binding held "x"] = [Place.binding shown "x"] :=
      List.mem_singleton.mp (show _ ∈ [[Place.binding shown "x"]] from mem)
    have root : Root.binding held "x" = .binding shown "x" := congrArg Place.root (List.cons.inj same).1
    exact ne (Root.binding.inj root).1

-- The store holds the parent's place and the records show a sibling's, and the
-- other way round.
example {n : Nat} {a : Access} :
    ¬ CallProof.HandBackVisit {} child parent "r" (recorded ([1], 0)) n a (beforeRow parent) :=
  wrong_value (by intro eq; cases eq) rfl

example {n : Nat} {a : Access} :
    ¬ CallProof.HandBackVisit {} child parent "r" events n a (beforeRow ([1], 0)) :=
  wrong_value (held := ([1], 0)) (shown := parent) (by intro eq; cases eq) rfl

example (tc : TypeCells Unit) :
    execRow {} row (beforeRow parent) [] = .ok written events (.ret []) ∧
      HandBackReads tc [body] (fun _ _ => none) {} child (beforeRow parent) row :=
  checked tc parent _ _ (.put (v := target parent) rfl rfl rfl rfl (.done _ _))

example (tc : TypeCells Unit) :
    HandBackReads tc [body] (fun _ _ => none) {} child {} (Row.handBackEach (P := SourcePt) child owner []) :=
  .inl rfl

/-- The common result control does not erase the first read or
let a write to the child's binding stand in for the parent's. -/
example (act : ActId) (u : Store) : execRow {} row (beforeRow act) [] ≠ .ok u [] (.ret []) := by
  intro ran
  have steps : HandBack.Steps child owner {} ["r"] (beforeRow act) [] u [] :=
    (HandBack.stepsOfRun rfl (show execRow {} (Row.handBackEach (P := SourcePt) child owner ["r"])
      (beforeRow act) [] = .ok u [] (.ret []) from ran)).2
  cases steps with
  | skip _ _ _ rest => cases rest
  | put _ _ _ _ rest => cases rest

example (u : Store) :
    execRow {} row (beforeRow parent) [] ≠ .ok u
      (reads ++ RowEvent.ofWrite (HandBack.write child "r") (Place.binding child "r") (target parent)) (.ret []) := by
  intro wrong
  have steps : HandBack.Steps child owner {} ["r"] (beforeRow parent) [] written events :=
    .put (v := target parent) rfl rfl rfl rfl (.done _ _)
  have right : execRow {} row (beforeRow parent) [] = .ok written events (.ret []) :=
    HandBack.Steps.run rfl steps
  have same := (RowResult.ok.inj (right.symm.trans wrong)).2.1
  have owners := congrArg (fun es => (RowEvent.accesses es).map (fun a => a.place.root)) same
  change [Root.binding child "r", Root.binding parent "r"] =
    [Root.binding child "r", Root.binding child "r"] at owners
  cases owners

example (s u : Store) (es : List RowEvent) (pt : SourcePt) :
    execRow {} row s [] ≠ .ok u es (.goto pt) := by
  intro ran
  have returned := shape.ends.exec ran
  cases returned

end HandBackChecks
