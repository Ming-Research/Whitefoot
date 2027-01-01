import Fixtures.SuppliedSites
import Fixtures.DerivedSites
import Fixtures.MemberOrigins
import Fixtures.MemberReads

namespace Probe.WordCalls

open Kernel Probe Probe.ConcurrencyCounterexamples Probe.Concurrency Probe.ConcurrencyPremises Probe.MemberOrigins

-- The member's claim precedes the publication. Even with no further
-- access, the creation alone requires confinement at the later cut.
def checkEscape (env : Env) (s : StrandId) : Bool :=
  let c := privateVerdict true
  let sched := [[], s, s, s]
  ((afterSteps c env sched).any fun m =>
    wordCallsIn verdictJudges verdictSites.view m && m.privateWord [0] (.word ([0], 0))) &&
  (afterSteps c env (sched ++ [s])).any fun m =>
    let created := {m with trace := m.trace.filter fun e => e.kind == .create ([0], 0)}
    ownRootB [0] (.word ([0], 0)) && !wordCallsIn verdictJudges verdictSites.view created &&
      !wordCallsIn verdictJudges verdictSites.view m

#guard checkEscape takeAll [0]
#guard checkEscape {} []
#guard [takeAll, ({} : Env)].all fun env =>
  wordCallsIn verdictJudges verdictSites.view (machineOf (run (privateVerdict false) env)) &&
    !wordCallsIn pathJudges MemberReads.site.view (machineOf (run (MemberReads.code .word) env 40))

#guard indirectPrivacy true 0 true && indirectPrivacy true 1 false

open DerivedSites Kernel.Prelude

-- The boundary of the helper mentions only the nominal wrapper. Its
-- shared state is a separate root, outside the walk of owned parts.
def parcel (claim : Bool) := [
  "nocopy struct Parcel {",
  "  state: Shared<DecisionCell>;",
  "}",
  "fn wrap_cell() -> result: Parcel pure {",
  "  let cell = decision_cell_new();"] ++
  (if claim then ["  let verdict = claim_written(cell: &cell);"] else []) ++ [
  "  let state = shared_new::<DecisionCell>(value: move cell);",
  "  let bundle = Parcel(state: move state);",
  "  return move bundle;",
  "}"] ++ CallForms.mainOf ["  let saved = wrap_cell();", "  let second = 1_u64;", CallForms.exits "0_u8"]

def boxed := programOf (parcel false)

#guard (boxed.fn? "wrap_cell").isSome
#guard boundaryNodesOf boxed "wrap_cell" == []

-- A direct type argument reaches the cell. Hiding the same type
-- behind a nominal field changes the answer of the boundary reader.
def direct := programOf [
  "fn wrap_cell() -> result: Shared<DecisionCell> pure {",
  "  let cell = decision_cell_new();",
  "  let state = shared_new::<DecisionCell>(value: move cell);",
  "  return move state;",
  "}"]

#guard (direct.fn? "wrap_cell").isSome && boundaryNodesOf direct "wrap_cell" == [.type 0]

-- Check every cut through the first definition of saved. Use the
-- launch recorded by the linked run for the view in both orders.
def escaped (c : LinkedCode SourcePt) (sites : SiteCode) (env : Env) (taken claim : Bool) :
    Nat → Machine (CallPoint SourcePt) → Bool
  | 0, _ => false
  | n + 1, m =>
    let x := LinkedPoints.machineOf m
    let V := viewsAt sites sites.launchView x
    let w : ObjId := ([0], 0)
    let saved := Root.binding ([], 0) (binderName "saved" [0])
    if !handlesCountedAt x then false
    else if (x.store.root? saved).any (fun h => h.handleList.contains ([0], 1)) then
      x.members.contains ([0], ⟨[], 0, 0, taken⟩) && (V [] 0).permits sites.judges &&
      ((V [] 0).member 0).accesses.any (fun u => u.defines && !u.own && u.use.writes) &&
      !sites.judges.writesHandle ((V [] 0).member 0) &&
      (x.trace.toList.any (fun e => match e.kind with
        | .access a => a.shared && a.place.root == .word w && e.origin == [0]
        | _ => false)) == claim &&
      !sites.judges.reachesWord ((V [] 0).member 0).calls &&
      !x.privateWord [0] (.word w) && x.trace.toList.any (fun e => e.kind == .create w && e.origin == [0]) &&
      !races x.trace && (x.store.handleContainers w).contains ([0], 1) && !wordCallsIn sites.judges V x
    else (x.store.root? saved).isNone && wordCallsIn sites.judges V x &&
      (nextMachines c env m).head?.any (escaped c sites env taken claim n)

def publication (taken claim : Bool) : Option Bool := do
  let env := { CallForms.answering [(([], 0), Fixture.statusV 0)] with overlap := fun _ _ => taken }
  let l ← CallForms.link (FirstCaseCorners.textOf (parcel claim))
    ([("decision_cell_new", [], [])] ++ (if claim then [("claim_written", [], [])] else []) ++
      [("shared_new", [Ty.prelude "DecisionCell"], [])])
    [("main", binderName "saved" [0])] env
  let c := l.code.withSites l.src l.prm
  let sites := siteCodeOf {source := l.src, params := l.prm}
  guard (sites.sites.any fun s => s.fn == "main" && s.first == [0] && s.count == 2)
  return escaped c sites env taken claim 100 (Machine.start c)

#guard publication true false == some true
#guard publication false false == some true
#guard publication true true == some true
#guard publication false true == some true

end Probe.WordCalls
