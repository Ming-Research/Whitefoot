import Fixtures.SafetyControls
import Whitefoot.Determinism

/-! # Checking an initial state under first-step exhaustion

EXEC-8 leaves the entry frame ready. Even without a transition, a host
or supplied row there would still owe its initial-frame conditions. -/

namespace EntryExhaustion
open Kernel Kernel.SafetyControls

def env : Env := { exhaust := fun _ _ => true }

variable {R : Reader} {src : SourceProgram} {start : EntryStart}
  {m : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}

theorem only_start (reach : Reaches (R.code src) env (R.startOf src start) m) :
    m = R.startOf src start := by
  cases reach with
  | refl => rfl
  | step _ _ _ _ step _ =>
    have bad : true = false := stepAt_unexhausted step
    cases bad

def initial (R : Reader) (src : SourceProgram) (start : EntryStart) : Strand SourcePt :=
  { id := [], frames := [R.entryFrame src start] }

theorem ready (run : RunningFrom (R.code src) env (R.startOf src start) m s st f) :
    m = R.startOf src start ∧ st = initial R src start ∧ f = R.entryFrame src start := by
  obtain ⟨reach, _, lookup, _, _, rest, frames⟩ := run
  obtain rfl := only_start reach
  have mem : st ∈ [initial R src start] := List.mem_of_find?_eq_some lookup
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨rfl, rfl, (List.cons.inj frames).1.symm⟩

def localRow (R : Reader) (src : SourceProgram) (start : EntryStart) : Bool :=
  let f := R.entryFrame src start
  match execRow (initial R src start).reach (Code.rowAt (R.code src) f.point f.act)
      (R.startOf src start).store [] with
  | .ok _ _ (.host ..) | .ok _ _ (.input ..) => false
  | .ok .. => true
  | _ => false

/-- The five startup obligations before the exclusion of shared handles
inside frozen contents. Keep them testable even for the excluded start. -/
structure Original (R : Reader) (permits : HostPermits) (src : SourceProgram) (start : EntryStart) : Prop where
  entry : (∃ sig, R.entrySig src = some sig ∧ Receives sig.params start.args ∧
      EntryMeets (R.setting src) sig (arrivalOf R src start) ∧
      WritesNoFrozen (R.setting src) sig (arrivalOf R src start)) ∧
    StartFormed (R.cells src) (R.bodies src)[0]? start
      (StatesMeet (σ := R.setting src) (R.ownType src) (R.history src (R.startOf src start).trace)
        (R.startOf src start).store start) ((R.bodies src).constants (Code.consts (R.code src)))
  host : HostMeets permits (R.setting src) (R.history src) (R.declaration src) (R.hostArguments src)
    (R.inputTy src) (R.code src) env (R.startOf src start)
  supplied : SuppliedConfined (R.code src) (R.functions src) (R.layout src)
  definitions : SuppliedMeets (R.setting src) (R.history src) (R.declaration src) (R.layout src) (R.code src) env
    (R.startOf src start)
  choice : PermittedLaunches (R.code src) env (R.judges src) (R.views src) (R.startOf src start)

theorem Original.trusted {permits : HostPermits} (old : Original R permits src start)
    (frozen : HandleOrigin.FrozenContents start) : R.TrustedBase permits src env start :=
  ⟨old.entry, old.host, old.supplied, old.definitions, old.choice, frozen⟩

/-- Each premise is checked on this reader's own code and this start.
Acceptance remains a separate judgment on the source. -/
theorem original {permits : HostPermits}
    (checked : entryChecked R src start = true)
    (formed : StartFormed (R.cells src) (R.bodies src)[0]? start
      (StatesMeet (σ := R.setting src) (R.ownType src) (R.history src (R.startOf src start).trace)
        (R.startOf src start).store start) ((R.bodies src).constants (Code.consts (R.code src))))
    (historyOK : permits (Kernel.history (R.startOf src start).trace))
    (confined : SuppliedConfined (R.code src) (R.functions src) (R.layout src))
    (ordinary : (R.layout src).supplied (R.entryFrame src start).point = none)
    (row : localRow R src start = true) :
    Original R permits src start where
  entry := ⟨entry_of_checked checked, formed⟩
  host := {
    histories := fun _ reach => (only_start reach).symm ▸ historyOK
    outcomes := by
      intro m s st f store events fn args waits dest writes next sig ty written run host
      obtain ⟨rfl, rfl, rfl⟩ := ready run
      unfold localRow at row
      dsimp only at row
      rw [host] at row
      cases row
    inputs := by
      intro m s st f store events dest next ty run input
      obtain ⟨rfl, rfl, rfl⟩ := ready run
      unfold localRow at row
      dsimp only at row
      rw [input] at row
      cases row
    status := by intro n h stop; cases stop }
  supplied := confined
  definitions := by
    intro m₀ m s₀ s st₀ st f₀ f fn sig ty written run _ mark
    rw [(ready run).2.2, ordinary] at mark
    cases mark
  choice := by
    intro m st f members cells next _ _ overlap
    cases overlap

/-- Each premise is checked on this reader's own code and this start.
Acceptance remains a separate judgment on the source. -/
theorem trusted {permits : HostPermits}
    (checked : entryChecked R src start = true)
    (formed : StartFormed (R.cells src) (R.bodies src)[0]? start
      (StatesMeet (σ := R.setting src) (R.ownType src) (R.history src (R.startOf src start).trace)
        (R.startOf src start).store start) ((R.bodies src).constants (Code.consts (R.code src))))
    (frozen : HandleOrigin.FrozenContents start)
    (historyOK : permits (Kernel.history (R.startOf src start).trace))
    (confined : SuppliedConfined (R.code src) (R.functions src) (R.layout src))
    (ordinary : (R.layout src).supplied (R.entryFrame src start).point = none)
    (row : localRow R src start = true) :
    R.TrustedBase permits src env start :=
  (original checked formed historyOK confined ordinary row).trusted frozen

end EntryExhaustion
