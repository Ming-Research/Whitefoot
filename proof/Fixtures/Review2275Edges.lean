import Fixtures.WordCalls
import Whitefoot.ConcurrencyProof.WordCalls

namespace Review2275
open Kernel Kernel.WordOrigins

-- The typing premise gives no information at all when no launch is taken.
example {C P Q T : Type} [Code C P] (c : C) (env : Env)
    (v : P → SiteView Q) (den : Machine P → Frame P → PlaceReading Q)
    (tc : TypeCells T) (typeOf : Q → Option T) (outside : T → Prop)
    (decl : Machine P → Root → Option T) (no : ∀ y i, env.overlap y i = false) :
    MemberWritesTyped c env v den tc typeOf outside decl := by
  intro u last s past free step m n src y k i e a before atStep after mem taken
  obtain ⟨b, ⟨_, _, _, _, _, _, yes, _⟩, _⟩ :=
    LaunchAccesses.sharedLaunch before mem mem taken taken rfl rfl
  rw [no] at yes
  contradiction

-- What can be derived using ONLY the specified successor's data?
example {T Q : Type} {env : Env} {J : Judges Q} {code : Started SiteCode}
    {ty : SourceTyping} {v : SourcePt → SiteView Q} {tc : TypeCells T}
    {decl : Machine SourcePt → Root → Option T} {m : Machine SourcePt}
    (checks : WaitPoints.Checks code.code ty) (tells : ViewsTellWaits code.code v)
    (history : History code env m tc decl)
    (regions : Regions code env J (viewsAt code v m) m tc decl) :
    WaitsInViewIn code J (viewsAt code v m) env m ↔
      ∀ n, PassesThrough code env m n → PrivateCreations J (viewsAt code v m) n :=
  ⟨fun h => (atEndpoint history regions).mp h.2, fun h =>
    ⟨siteCode_waitingRowsIn checks tells m, (atEndpoint history regions).mpr h⟩⟩

-- Compare an omitted outside access to a local one, independently of publication.
open Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.MemberOrigins
#guard [takeAll, ({} : Env)].all fun env =>
  let outside := machineOf (run (MemberReads.code .word) env 40)
  let localRun := machineOf (run (privateVerdict false) env)
  let onlyCreated := {outside with trace := outside.trace.filter fun e => e.kind == .create firstObject}
  wordCallsIn pathJudges MemberReads.site.view onlyCreated &&
    !wordCallsIn pathJudges MemberReads.site.view outside &&
    wordCallsIn verdictJudges verdictSites.view localRun &&
    localRun.trace.toList.any fun e => match e.kind with
      | .access a => a.shared && ownRootB [0] a.place.root && e.origin == [0]
      | _ => false

-- Artificial resolver to exercise SiteCode's inline object rows.
-- The one-argument make_word is NOT the supplied decision_cell_new.
-- No claim of source acceptance or reader correspondence.
def inlineCode : Option SiteCode := do
  let lines := ([
    "nocopy struct Parcel {", "  state: Shared<DecisionCell>;", "}",
    "fn wrap_cell() -> result: Parcel pure {",
    "  let cell = make_word(value: 0_u8);",
    "  let state = make_state(value: move cell);",
    "  let bundle = Parcel(state: move state);",
    "  return move bundle;", "}"] ++
    CallForms.mainOf ["  let saved = wrap_cell();", "  let second = 1_u64;", CallForms.exits "0_u8"])
  let l ← CallForms.link (FirstCaseCorners.textOf lines) [] [("main", binderName "saved" [0])]
  let src := l.src
  let prm := l.prm
  return siteCodeOf {source := src, params := {prm with callee := fun s p =>
    match p with
    | ["make_word"] => .object (.create .word Owned.handles)
    | ["make_state"] => .object (.create .shared Owned.handles)
    | _ => prm.callee s p}}

def inlineEscape (take : Bool) : Bool := Id.run do
  let some inlineSite := inlineCode | return false
  let c : Started SiteCode := ⟨inlineSite, {}, EntryStart.formed_empty⟩
  let env : Env := {overlap := fun _ _ => take}
  let mut m := Machine.start c
  for _ in [:50] do
    let some n := (nextMachines c env m).head? | return false
    let V := viewsAt c inlineSite.launchView n
    if m.members.isEmpty && !n.members.isEmpty then
      if !n.members.contains ([0], ⟨[], 0, 0, take⟩) || !wordCallsIn inlineSite.judges V n then return false
    if !wordCallsIn inlineSite.judges V n then
      return n.members.contains ([0], ⟨[], 0, 0, take⟩) &&
        (V [] 0).permits inlineSite.judges &&
        (m.store.root? (.binding ([], 0) (binderName "saved" [0]))).isNone &&
        !inlineSite.judges.reachesWord ((V [] 0).member 0).calls &&
        (n.store.handleContainers ([0], 0)).contains ([0], 1) &&
        !n.privateWord [0] (.word ([0], 0)) &&
        (n.store.root? (.binding ([], 0) (binderName "saved" [0]))).any
          (fun h => h.handleList.contains ([0], 1)) &&
        !races n.trace && handlesCountedAt n
    m := n
  return false

#guard inlineEscape false
#guard inlineEscape true
end Review2275
