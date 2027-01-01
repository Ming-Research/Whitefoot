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

namespace Measured

variable {σ : StateSetting} {s : State σ} {a b : ArrivalAt σ} {v : SValuation}
  {prior out : SValuation → Prop} {acts : List (Act σ)}

/-- Follow the exact cuts on an edge. Only the finish uses the saved
permission. It adds no measure demand and keeps the intermediate
arrival's constants by the actual write. -/
private theorem afterCuts {first last : ExchangeOrigin.Cut σ}
    (h : Measured first.st first.arrival first.admits v) (laws : StateLaws σ) (cells : SourceCells σ)
    (run : ActsTaken.At first acts last) (ok : first.st.actsFormed acts = true)
    (shape : ∀ act ∈ acts, EdgeShape act) :
    ∃ w, Measured last.st last.arrival last.admits w ∧ KeepsInputs first.st v w := by
  induction acts generalizing first v with
  | nil =>
    cases run.empty
    exact ⟨_, h, Identities.keeps_refl _ _⟩
  | cons act rest ih =>
    obtain ⟨op, mid, rfl, step, tail⟩ := run.uncons
    have state : mid.st = first.st.perform op.raw :=
      (show ActsTaken.At first [op.raw] mid from ⟨[op], rfl, step⟩).state
    simp only [State.actsFormed, Bool.and_eq_true] at ok
    have formed : first.st.actsFormed [op.raw] = true := by simp [State.actsFormed, ok.1]
    obtain ⟨sub, wf⟩ := Identities.perform_ok laws h.wf.wellFormed ok.1
    have next : ∃ u, Measured (first.st.perform op.raw) mid.arrival mid.admits u ∧
        KeepsInputs first.st v u := by
      cases op with
      | act action =>
        obtain ⟨u, measured, trace, _⟩ := h.afterActs laws cells (step.forget (acts := [action])) formed
          (fun x hx => shape x (List.mem_cons.mpr (.inl (List.mem_singleton.mp hx))))
        exact ⟨u, measured, trace.keeps laws h.wf.wellFormed formed⟩
      | finish site =>
        obtain ⟨u, input, cov, keep, entry, constants⟩ :=
          finish_input laws h.wf.wellFormed ok.1 step h.input h.covered
        have no : NoDemand first.st (first.st.perform site.last) := NoDemand.through _ _ _ _ _ _ _
        refine ⟨u, h.advance (wellFormed_iff.mp wf) sub (acts_carried laws h.wf formed)
          keep entry constants input cov ?_, keep⟩
        exact fun p hp => h.typed.inherited h.wf (wellFormed_iff.mp wf) sub keep (no p hp)
    obtain ⟨u, measured, keep⟩ := next
    rw [← state] at measured
    obtain ⟨w, done, kept⟩ := ih measured tail (by rw [state]; exact ok.2)
      (fun x hx => shape x (List.mem_cons_of_mem _ hx))
    rw [state] at kept
    exact ⟨w, done, Identities.keeps_trans keep (Identities.keeps_down h.wf.wellFormed wf sub kept)⟩

theorem afterEdge (h : Measured s a prior v) (laws : StateLaws σ) (cells : SourceCells σ)
    (taken : ActsTaken.Edge σ s acts a b prior out) (ok : s.actsFormed acts = true)
    (shape : ∀ act ∈ acts, EdgeShape act) :
    ∃ w, Measured (s.applyAll acts) b out w ∧ KeepsInputs s v w :=
  afterCuts h laws cells taken ok shape

end Measured

end Kernel.StateProof
