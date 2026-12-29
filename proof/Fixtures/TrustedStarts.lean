import Fixtures.CalleeNames
import Fixtures.SuppliedCallConditions
import Fixtures.EntryStartTesting
import Fixtures.SafetyControls
import Fixtures.ArgumentPaths

/-! # Entry storage and the first supplied frame

Keep the chosen schedule with the evidence for each prefix. A linked point
projected to SourcePt is useful for reading the declaration, but its row
need not be the one SiteCode executes. -/

namespace TrustedStarts
open Kernel Kernel.Prelude CallForms SuppliedCallStates OwnFixture.EntryArguments
open OwnFixture.EntryStartTesting

local instance : DecidableEq Ty := Ty.decEq

private def byte : Ty := .int 8 false
private def handle : Ty := .prelude "Shared" [.u64]

def retained (hidden : Bool) : EntryStart :=
  let inner : StartObject := ⟨.shared, 1, .int 64 false 7, releaseWalk actual Ty.u64⟩
  let outer : StartObject := if hidden then ⟨.frozen, 1, .handle ([], 0), releaseWalk actual handle⟩
    else ⟨.frozen, 1, .int 64 false 7, releaseWalk actual Ty.u64⟩
  { caller := [("k", .handle ([], if hidden then 1 else 0))]
    objects := if hidden then [inner, outer] else [outer] }

/-- This observation depends only on what the machine holds. No change of
the types assigned to the caller or the objects changes it. -/
theorem hidden_at_entry {C P : Type} [Code C P] (c : C) :
    ¬ FrozenHoldsNoShared (startWith c (retained true) : Machine P) := by
  intro safe
  have bad := safe (.frozen ([], 1)) (.owned (.handle ([], 0))) rfl ⟨([], 1), Or.inl rfl⟩
  exact Bool.false_ne_true bad.symm

example : (retained true).Formed := formed_of_check (by decide +kernel)
example : (retained false).Formed := formed_of_check (by decide +kernel)

example : startValue actual (retained true).objects (fun i => if i = 0 then .u64 else handle)
    (.prelude "Frozen" [handle]) (.handle ([], 1)) = true := by decide +kernel
example : startValue actual (retained false).objects (fun _ => .u64)
    (.prelude "Frozen" [.u64]) (.handle ([], 0)) = true := by decide +kernel

/-- Apply the definitions field at the very first ready point of an
activation. No return, later step or execution-wide progress is needed. -/
theorem stuck_entry {R : Reader} {permits : HostPermits} {src : SourceProgram} {env : Env}
    {input : EntryStart} {m : Machine SourcePt} {s : StrandId} {st : Strand SourcePt}
    {f : Frame SourcePt} {fn : String} {sig : EntrySig (R.setting src)}
    {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}
    (running : RunningFrom (R.code src) env (R.startOf src input) m s st f)
    (entry : (R.layout src).entry fn = some f.point)
    (mark : (R.layout src).supplied f.point = some fn)
    (decl : R.declaration src fn = some (sig, ty, written))
    (meets : EntryMeets (R.setting src) sig
      (arrivalRead (R.setting src) (R.history src) referentBinding none s f m))
    (stuck : stepStrand (R.code src) env m s = .stop (.stuck whyUnlinked)) :
    ¬ R.TrustedBase permits src env input := by
  intro base
  exact (base.definitions m m s s st st f f fn sig ty written running entry mark
    (.refl m) running rfl mark decl meets).1 whyUnlinked stuck

private def walk {C P : Type} [Code C P] (c : C) (env : Env) (start : Machine P) :
    Nat → { m : Machine P // Reaches c env start m } → List { m : Machine P // Reaches c env start m }
  | 0, m => [m]
  | n + 1, m =>
    let next := m.val.strands.findSome? fun st =>
      match step : stepBy c env m.val st.id with
      | some u => some (⟨u, m.property.tail (s := .strand st.id) step⟩ :
          { m : Machine P // Reaches c env start m })
      | none => none
    m :: match next with
      | none => []
      | some u => walk c env start n u

private def traceFrom {C P : Type} [Code C P] (c : C) (env : Env) (input : EntryStart) :
    List (Machine P) :=
  let start := startWith c input
  (walk c env start 64 ⟨start, .refl _⟩).map Subtype.val

private def given : EntryStart :=
  { args := [("h", .owned (.handle ([], 0)))]
    objects := [⟨.shared, 1, codeV 5, releaseWalk actual byte⟩] }

example : given.Formed := formed_of_check (by decide +kernel)

private def test (direct : Bool) : SuppliedCallStates.Prog :=
  { what := "close the only handle", env := ends 0 5
    text := if direct then
      (startedClose.replace "main()" "main(h: Shared<u8>)").replace
        "  let h = shared_new::<u8>(value: 5_u8);\n" ""
      else startedClose
    picks := if direct then closePicks.drop 1 else closePicks
    tys := [("h", .owned (shared byte)), ("r", .owned (optional byte)), ("n", .owned byte), ("v", .owned byte)] }

private def meetsAt (p : SuppliedCallStates.Prog) (l : Linked) (name : String)
    (m : Machine SourcePt) (s : StrandId) (f : Frame SourcePt) : Bool :=
  ((p.declared l.src name).any fun d =>
    let sig : EntrySig p.setting := { fn := name, params := d.ctx.params.map fun (x,t) => (x,t,false)
                                      contract := d.contract, ctx := d.ctx }
    let a := arrivalRead p.setting ValidityDigest.ofTrace referentBinding none s f m
    let args := d.ctx.params.filterMap fun (x, _) => (m.store.get? (.binding f.act x)).map (x, ·)
    SafetyControls.meetsChecked sig args a)

private def inspectClose (direct : Bool) : Option (List String) := do
  let p := test direct
  let l ← p.linked
  let input := if direct then given else {}
  let c : SiteCode := ⟨⟨l.src, l.prm⟩, []⟩
  let layout := CalleeNames.layoutOf l
  let bare := traceFrom c p.env input
  let linked := (traceFrom l.code p.env input).map machineOf
  let i := if direct then 0 else 1
  let fn := s!"shared_close#{i}"
  let stops := bare.flatMap fun m => (readyOf m).filterMap fun (s,f) =>
    match stepStrand c p.env m s with
    | .stop (.stuck why) =>
      let name := (layout.supplied f.point).getD "missing"
      some s!"{name} {why} entry={layout.entry name == some f.point} meets={meetsAt p l name m s f} child={!s.isEmpty}"
    | _ => none
  let runs := SuppliedCallConditions.definitionRuns l linked i
  let checks := runs.map fun ((m,s,f), (_,_,rs)) =>
    let value := (p.declared l.src fn).bind fun d => closedState? p.setting.toRelSetting d.resultTy (packResults rs)
    s!"child={!s.isEmpty} entry={layout.entry fn == some f.point} mark={layout.supplied f.point == some fn} site={(
      layout.site f.point).isSome} meets={meetsAt p l fn m s f} state={value == some (codeV 5)}"
  return stops ++ checks ++ [s!"host={hostCalls (linked.getLast?.map (·.trace.toList) |>.getD []) ==
    [("std::process::exit_status", [codeV 5])]}"]

#eval inspectClose false
#eval inspectClose true

/-! A reference to the last occupied slot, the first spare slot and the
first slot past capacity. All three have the same admitted root. -/
private def element (i : Nat) : EntryStart :=
  { caller := [("k", OwnFixture.storage 3 4 0
      [some (OwnFixture.u 1), some (OwnFixture.u 2), some (OwnFixture.u 3), none])]
    args := passes "r" (slotOf i) }

private def selected (i : Nat) : Bool :=
  startSelects actual (element i) (fun _ => sized "Slots" 4) (fun _ => .unit)
    { params := [("r", .u64, .ref)] } "r" .u64 (.ref (slotOf i))

#guard [2,3,4].all fun i => formedCheck (element i)
#eval [2,3,4].map selected

open ArgumentPathCases Probe Probe.Calls in
example : ¬ Entry.call.Made
    (bnd [refP "v", refP "w"] [ent .reads "v" [], ent .writes "w" [.part .last]])
    (usual.states "f" 0) (fun _ => 3) (Entry.storeOf 5) Entry.entered := by
  intro h
  have refused : (eff5Check (Entry.call.state.withRow (Boundary.outside : Boundary FTy Clause))
      (bnd [refP "v", refP "w"] [ent .reads "v" [], ent .writes "w" [.part .last]])
      callsDirect).isSome = true := by decide +kernel
  exact (Option.isSome_iff_exists.mp refused).elim fun _ eq => by
    rw [show callsDirect = Entry.call.site from rfl, h.judged] at eq
    cases eq

end TrustedStarts
