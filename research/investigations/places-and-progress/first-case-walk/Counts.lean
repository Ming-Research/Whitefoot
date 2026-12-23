import Std.Data.HashSet
import Fixtures.FirstCase

/-!
# A measurement for item #1175's research, not a check

This file walks every interleaving of the first concurrent case natively and
reports what it counts as error messages, so that one run of the proof check
returns the numbers. It is removed once the numbers are in the research
record (`research/investigations/places-and-progress/FIRST-CASE-PROOF.md`).
-/

namespace FirstCaseWalkProbe

open Kernel FirstCaseProbe

/-- What a walk of every interleaving counts. -/
structure Tally where
  nodes : Nat := 0
  finals : Nat := 0
  ended : Nat := 0
  depth : Nat := 0
  out : Bool := false
  racy : Nat := 0
  usesEnv : Nat := 0
  bad : Nat := 0
  stuckNodes : Nat := 0
  stuck : List String := []
  pairs : Std.HashSet Nat := {}

/-- Whether the next step of a strand reads the environment beyond its
orders and exhaustion: an overlap site, a host call or an input. -/
def usesEnv (c : SourceCodeK) (m : Machine SourcePt) (s : StrandId) : Bool :=
  match m.strand? s with
  | none => false
  | some st =>
    if st.completed || !st.pending.isEmpty then false
    else
      match st.mode, st.frames with
      | .host _ _, _ => true
      | .run, f :: _ =>
        match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
        | .ok _ _ (.overlap _ _ _) => true
        | .ok _ _ (.host _ _) => true
        | .ok _ _ (.hostNow _ _) => true
        | .ok _ _ (.input _ _) => true
        | _ => false
      | _, _ => false

/-- The reasons of the strands stuck at a machine. -/
def stuckOf (c : SourceCodeK) (env : Env) (m : Machine SourcePt) : List String :=
  m.strands.filterMap fun st =>
    match stepStrand c env m st.id with
    | .stop (.stuck why) => some why
    | _ => none

/-- The steps the root context and the started context have taken, as one
number. -/
def key (m : Machine SourcePt) : Nat :=
  let steps := fun (s : StrandId) => ((m.strand? s).map (·.steps)).getD 0
  steps [] * 1000 + steps [0]

/-- Walk every interleaving from `m`, at most `fuel` steps deep. -/
def tally (c : SourceCodeK) (env : Env) (want : Machine SourcePt → Bool) :
    Nat → Nat → Machine SourcePt → Tally → Tally
  | 0, _, _, t => { t with out := true }
  | fuel + 1, d, m, t =>
    let next := m.strands.filterMap fun st => stepBy c env m st.id
    let stuck := stuckOf c env m
    let fresh : List String := (stuck.filter fun w => !t.stuck.contains w).eraseDups
    let reads : Nat := (m.strands.filter fun st => usesEnv c m st.id).length
    let t : Tally :=
      { t with nodes := t.nodes + 1, depth := max t.depth d,
               stuckNodes := t.stuckNodes + (if stuck.isEmpty then 0 else 1),
               stuck := fresh ++ t.stuck, usesEnv := t.usesEnv + reads,
               pairs := t.pairs.insert (key m) }
    if next.isEmpty then
      { t with finals := t.finals + 1,
               ended := t.ended + (if m.ended.isSome then 1 else 0),
               racy := t.racy + (if races m.trace then 1 else 0),
               bad := t.bad + (if want m then 0 else 1) }
    else next.foldl (fun t m' => tally c env want fuel (d + 1) m' t) t

/-- The first characters of a text. -/
def shorten (n : Nat) (s : String) : String := String.ofList (s.toList.take n)

/-- A tally as text. -/
def report (name : String) (t : Tally) : String :=
  s!"{name}: nodes={t.nodes} finals={t.finals} ended={t.ended} depth={t.depth} out={t.out} " ++
    s!"pairs={t.pairs.size} racy={t.racy} usesEnv={t.usesEnv} bad={t.bad} stuckNodes={t.stuckNodes}\n" ++
    s!"stuck={shorten 180 (reprStr t.stuck)}"

/-- Fail with a text, so that the check's summary shows it. -/
def say (text : String) : IO Unit := throw (IO.userError text)

/-- Whether a machine ended with status 0. -/
def endedZero (m : Machine SourcePt) : Bool :=
  match m.ended with
  | some h => h == .owned (exitStatusValue 0)
  | none => false

/-- Whether a final machine of the first case is the one `FirstCaseProgress`
describes. -/
def wantFirst (m : Machine SourcePt) : Bool :=
  endedZero m && eventsInOrder m.trace.toList firstCaseOrder

/-- The tally of the first case to a depth. -/
def firstTo (fuel : Nat) : Tally :=
  tally firstCaseCode firstCaseEnv wantFirst fuel 0 (Machine.start firstCaseCode) {}

#eval say (report "first, whole" (firstTo 400))
#eval say s!"first, nodes above depth 8, 12, 16, 20, 24, 28: {(firstTo 8).nodes} {(firstTo 12).nodes} {(firstTo 16).nodes} {(firstTo 20).nodes} {(firstTo 24).nodes} {(firstTo 28).nodes}"

/-- The first case with `2_u64 / value^` in the started context's block,
with or without that statement's guard. -/
def variantText (guarded : Bool) : String :=
  String.join <| firstCaseLines.map fun l =>
    (if l == "    set value^ = 2_u64;" then "    set value^ = 2_u64 / value^;"
     else if !guarded && l == "  atomic value = &cell when value^ != 0_u64 {" then "  atomic value = &cell {"
     else l) ++ "\n"

/-- The tally of a variant. -/
def variantTally (guarded : Bool) : Option Tally :=
  (sourceOf (variantText guarded)).map fun src =>
    let c : SourceCodeK := { source := src, params := firstCaseParams }
    tally c firstCaseEnv endedZero 400 0 (Machine.start c) {}

#eval say (match variantTally true with
  | some t => report "division, guarded" t
  | none => "division, guarded: no derivation tree")
#eval say (match variantTally false with
  | some t => report "division, no guard" t
  | none => "division, no guard: no derivation tree")

/-- The bindings of the root context's first activation that an arrival's
store holds otherwise than its entry store. -/
def rootBindingsChanged (a : ArrivalAt Fixture.sourceStateSetting) : List Root :=
  a.store.roots.filterMap fun (r, h) =>
    match r with
    | .binding act _ => if act == (([], 0) : ActId) && a.entry.root? r != some h then some r else none
    | _ => none

/-- The bindings of the started context's activation an arrival's store
holds. -/
def childBindings (a : ArrivalAt Fixture.sourceStateSetting) : List Root :=
  a.store.roots.filterMap fun (r, _) =>
    match r with
    | .binding act _ => if act == (([0], 0) : ActId) then some r else none
    | _ => none

/-- The arrivals `arrivalsOf` reads of the interpreter's execution. -/
def arrivals : List (SourcePt × ArrivalAt Fixture.sourceStateSetting) :=
  firstArrivals (headerPreds preheaderThenUpdate)

#eval say (match arrivals.find? (·.1 == sp "wait_until_set" [0, 0, 0]) with
  | some (_, a) => s!"F1 child block entry: root bindings differing from the child's entry store: {reprStr (rootBindingsChanged a)}"
  | none => "F1 child block entry: no such arrival")
#eval say s!"F1 root arrivals, each the number of child bindings its store holds: {reprStr ((arrivals.filter (·.1.fn == "main")).map fun (_, a) => (childBindings a).length)}"

/-- The lines of `tests/conformance/cases/share-pos-guard-progress-through-relay.wf`. -/
def relayText : String := String.join <| [
  "fn consume(cell: Shared<u8>, total: Shared<u8>) -> result: unit pure waits {",
  "  let seen = 0_u8;",
  "  atomic value = &cell when value^ != 0_u8 {",
  "    set seen = value^;",
  "  }",
  "  atomic sum = &total {",
  "    set sum^ = seen;",
  "  }",
  "  return unit;",
  "}",
  "",
  "fn relay(cell: Shared<u8>, total: Shared<u8>) -> result: unit pure waits {",
  "  consume(cell: move cell, total: move total);",
  "  return unit;",
  "}",
  "",
  "fn run(cell: &Shared<u8>, total: &Shared<u8>) -> result: unit reads(cell), reads(total) waits {",
  "  let watched = shared_share::<u8>(shared: cell);",
  "  let summed = shared_share::<u8>(shared: total);",
  "  spawn relay(cell: move watched, total: move summed);",
  "  atomic value = &cell^ {",
  "    set value^ = 7_u8;",
  "  }",
  "  return unit;",
  "}",
  "",
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let cell = shared_new::<u8>(value: 0_u8);",
  "  let total = shared_new::<u8>(value: 0_u8);",
  "  run(cell: &cell, total: &total);",
  "  let code = 0_u8;",
  "  atomic sum = &total {",
  "    set code = sum^;",
  "  }",
  "  return std::process::exit_status(code: code);",
  "}"].map (· ++ "\n")

/-- The first case's parameters with the releases of the relay case: the
return of `consume` releases both its parameters, and the return of `main`
its two handles. -/
def relayParams : Params :=
  { firstCaseParams with
    release := fun pt act gone =>
      (gone.filter fun b =>
        (pt.fn == "consume" && (b == "cell" || b == "total")) ||
          (pt.fn == "main" && (b == binderName "cell" [0] || b == binderName "total" [1]))).map
        fun b => (Place.binding act b, Owned.handles) }

#eval say (match sourceOf relayText with
  | some src =>
    let c : SourceCodeK := { source := src, params := relayParams }
    match Kernel.run c {} 4000 with
    | .ended h m => s!"relay: ended, status 7 = {h == .owned (exitStatusValue 7)}, steps {(m.strands.map (·.steps))}, events {m.trace.size}"
    | .stopped stops _ => s!"relay: stopped {shorten 300 (reprStr stops)}"
    | .outOfFuel _ => "relay: out of fuel"
  | none => "relay: no derivation tree")

end FirstCaseWalkProbe
