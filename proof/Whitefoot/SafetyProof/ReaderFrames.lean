module

public import Whitefoot.SafetyProof.SelectedLanding
public import Whitefoot.SafetyProof.JointInduction
public import Whitefoot.SafetyProof.EdgeFacts

/-! # The incoming frame stage on each choice of actual sources -/

@[expose] public section


namespace Kernel.JointInduction
open PrefixInduction ReadyArrivalsProof

variable {C P T : Type} [Code C P] [PointReading P] [DecidableEq T] {Q : Realized C P T}
  {σ : StateSetting} {D : Parts P σ} {m : Machine P} {xs : List (Machine P)}

/-- Only choices on the given list are quantified here. In particular no
row at the last machine is required. -/
def FramesOn (Q : Realized C P T) (m : Machine P) (xs : List (Machine P)) : Prop :=
  ∀ ms ss n, SelectedPrefix Q.code Q.env ms ss n → ms n = m → prior ms n = xs → Q.InputsOn ms ss n

theorem FramesOn.counted (h : FramesOn Q m xs) (ex : Execution Q.code Q.env (m :: xs)) :
    HandlesCountedIn m := by
  obtain ⟨ms, run, last, hist⟩ := indexed ex
  obtain ⟨ss, path⟩ := SelectedPrefix.select run
  have land := h ms ss _ path last hist
  rw [← last]
  exact (land.arrival (Nat.le_refl _)).counted

abbrev CaptureEdge (Q : Realized C P T) (u : Machine P) (src : StepSource) (v : Machine P) :=
  CapturesKeptOn Q.code Q.env Q.tc Q.pr Q.prog Q.nodeOf Q.val u v src

/-- These are the source obligations before adding the answers derived
from the joint measurement and separation stages. -/
structure RowInputs (Q : Realized C P T) (u : Machine P) : Prop where
  rows : RowsRealizeAt Q.code Q.env Q.tc Q.pr Q.prog Q.nodeOf Q.val u
  walks : CreationsWalkAt Q.code Q.env Q.tc Q.prog Q.nodeOf u
  host : HostValuesFitAt Q.code Q.env Q.tc Q.pr Q.prog Q.nodeOf Q.val u
  machine : MachineFacts Q.code Q.env Q.tc Q.pr Q.prog Q.nodeOf u
  keeps : RowsKeepHandlesAt Q u
  exits : ExitsWalkTheirTypeAt Q u
  bare : HostValuesHoldNoHandleAt Q u
  starts : StartsWalkTheirTypeAt Q u

/-- The landing on a longer prefix uses the *same* source function,
including in the return and pending witnesses of the count. -/
structure FrameRules (Q : Realized C P T) : Prop where
  checks : Q.run.Static
  constants : constantsHeld Q.tc Q.prog (Machine.start Q.code).store = true
  entries : ∀ m, Q.run.EntryNodes m

/-- The same source choice is used for each strict predecessor and its
outgoing edge. The destination has no turn obligation. -/
theorem framesFromPast (rules : FrameRules Q) (free : Q.MemberFree)
    (source : ∀ u ys, D.outgoing u ys → Q.TurnInputs u)
    (carries : ∀ u ys src v, Execution Q.code Q.env (u :: ys) → D.outgoing u ys →
      stepAt Q.code Q.env u src = some v → NoneTaken v → CaptureEdge Q u src v)
    (past : Past D Q.code Q.env m) : FramesOn Q m xs := by
  intro ms ss n path last hist
  subst m xs
  refine ⟨path, free, rules.checks, rules.constants, ?_, ?_, fun _ _ => rules.entries _⟩
  · intro i lt
    exact source _ _ (PrefixInduction.Before.along path.run past lt).outgoing
  intro i lt
  exact carries _ _ _ _ (actual (path.cut (Nat.le_of_lt lt)).run)
    (PrefixInduction.Before.along path.run past lt).outgoing (path.taken i lt)
    (free.noneTaken (path.cut (k := i+1) lt).reaches)

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed}

/-- Range sizes in the store are distinct from the count of handles. -/
theorem readerLanding (h : StaticPremises w permits src env start received)
    (ranges : RangesCounted (R.started src start received) env)
    (unread : FrozenUnread (P := SourcePt) (R.started src start received) env)
    {ms : Nat → Machine SourcePt} {ss : Nat → StepSource} {n : Nat}
    (path : SelectedPrefix (R.started src start received) env ms ss n)
    (frames : FramesOn (w.realized src env start received) (ms n) (prior ms n)) :
    LandsOn w permits src env start received ms ss n :=
  ⟨h, frames ms ss n path rfl rfl,
    fun _ le => ranges _ (path.cut le).reaches, fun _ le => (unread _ (path.cut le).reaches).1⟩

#print axioms framesFromPast
#print axioms readerLanding

end Kernel.JointInduction
