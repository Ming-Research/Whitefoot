module

public import Whitefoot.DescribeProof.FormalsApart
public import Whitefoot.DescribeProof.MeasureCells
public import Whitefoot.DescribeProof.TransferShapes
public import Whitefoot.DescribeProof.VersionsKept
public import Whitefoot.StateProof.MeasuredArrival
public import Whitefoot.DescribeProof.MeasurePrefixes
public import Whitefoot.StateProof.MeasuredHeader

/-! # One activation in one execution, and the rules of its source

A machine turn can visit several symbolic points. They share one history,
including the last machine, even when that machine can launch the first
overlapping iteration. -/

@[expose] public section


namespace Kernel.StateProof
open Extend DescribeProof ReferentVersions

/-- An execution up to its turn `n`, before any member may overlap, and the
activation followed along it. -/
structure MeasureHistory (R : Reader) (src : SourceProgram) where
  start : EntryStart
  received : start.Formed
  env : Env
  ms : Nat → Machine SourcePt
  n : Nat
  run : RunTo (R.started src start received) env ms n
  noneTaken : NoneTaken (ms n)
  strand : StrandId
  act : ActId

variable {R : Reader} {src : SourceProgram}

/-- What the fold along an activation's edges asks of a source program and its
setting. -/
structure MeasureRules (R : Reader) (src : SourceProgram) : Prop where
  accepts : R.Accepts src
  reads : R.Reads src
  laws : StateLaws (R.setting src)

theorem MeasureRules.cells (rules : MeasureRules R src) : SourceCells (R.setting src) := rules.reads.cells

theorem MeasureRules.sources (rules : MeasureRules R src) : MeasureSources (R.setting src) := rules.cells.sources

theorem MeasureRules.theory (rules : MeasureRules R src) :
    (R.setting src).theorySup = ObligationProblem.sup (R.setting src).toRelSetting := rules.reads.least

/-- Acts keep the value of every node there before them. -/
theorem ActInputs.keeps {σ : StateSetting} (laws : StateLaws σ) {s : State σ} {acts : List (Act σ)}
    {a b : ArrivalAt σ} {v w : SValuation} (trace : ActInputs σ s acts a b v w) :
    s.WellFormed = true → s.actsFormed acts = true → KeepsInputs s v w := by
  induction trace with
  | nil => exact fun _ _ _ _ => rfl
  | cons fresh _ output _ _ ih =>
    intro wf ok
    simp only [State.actsFormed, Bool.and_eq_true] at ok
    obtain ⟨sub, next⟩ := Identities.perform_ok laws wf ok.1
    intro n hn
    have eq := output.1 n hn
    rw [evalAll_supply _ _ _ fresh] at eq
    exact eq.trans (Identities.keeps_down wf next sub (ih next ok.2) n hn)

/-- What an edge keeps of the state after its acts, it keeps of the state
it left. -/
theorem ActInputs.keeps_after {σ : StateSetting} (laws : StateLaws σ) {s : State σ} {acts : List (Act σ)}
    {a b : ArrivalAt σ} {v w z : SValuation} (trace : ActInputs σ s acts a b v w) (wf : s.WellFormed = true)
    (ok : s.actsFormed acts = true) (after : KeepsInputs (s.applyAll acts) w z) : KeepsInputs s v z := by
  obtain ⟨sub, next⟩ := Identities.acts_ok laws acts s wf ok
  exact Identities.keeps_trans (trace.keeps laws wf ok) (Identities.keeps_down wf next sub after)

end Kernel.StateProof
