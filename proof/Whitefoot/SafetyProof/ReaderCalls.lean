module

public import Whitefoot.SafetyProof.ReaderFrames
public import Whitefoot.SafetyProof.ReaderAnswers
public import Whitefoot.SafetyProof.ReaderRace

/-! # Argument separation and judgments on the Reader's selected execution -/

@[expose] public section


namespace Kernel.JointInduction
open PrefixInduction ReadyArrivalsProof CallProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {w : Witness R} {permits : HostPermits}

/-- Fix the layout, entry call and reading once for all turns. -/
structure ReaderCalls (w : Witness R) (src : SourceProgram) (start : EntryStart)
    (received : start.Formed) where
  entry : EntryCall R.BodyTy
  reading : RunReading SourcePt R.OverlapPlace R.BodyTy
  basis : letI := R.bodyTypes src
    CallBasis (R.functions src) (R.started src start received) (w.realization src) entry
      (R.cells src) (R.answers src) w.views w.nodeOf.node w.ownVal

namespace ReaderCalls
variable (B : ReaderCalls w src start received)
  {m : Machine SourcePt} {xs : List (Machine SourcePt)}

def Separated (env : Env) : SourceStage :=
  letI := R.bodyTypes src
  fun m xs => ∀ ms ss n, SelectedPrefix (R.started src start received) env ms ss n →
    ms n = m → prior ms n = xs →
    SeparatedAt (R.functions src) (R.started src start received) (w.realization src)
      (R.judges src) B.reading env B.entry ms n

def Answered (env : Env) : SourceStage :=
  letI := R.bodyTypes src
  fun m xs => ∀ ms ss n, SelectedPrefix (R.started src start received) env ms ss n →
    ms n = m → prior ms n = xs →
    CallsAt (R.functions src) (R.started src start received) (w.realization src)
      (R.judges src) B.reading env B.entry (R.cells src) (R.answers src) w.nodeOf.node w.ownVal ms n

/-- The source of a beginning and the positions of its operands use the
same prefix as the ownership landing. No current state answer is needed. -/
def Inputs (permits : HostPermits) (env : Env) : Prop :=
  letI := R.bodyTypes src
  ∀ ms ss n, LandsOn w permits src env start received ms ss n →
    NoneTaken (ms n) → HandlesCountedIn (ms n) → ¬ Race (ms n).trace → HandlesInOrder (ms n) →
    SelectedIncoming (R.functions src) (R.started src start received) (w.realization src)
      (R.judges src) B.reading env B.entry ms n ss

theorem separate {D : Parts SourcePt (R.setting src)}
    (h : StaticPremises w permits src env start received)
    (ranges : RangesCounted (R.started src start received) env)
    (unread : FrozenUnread (P := SourcePt) (R.started src start received) env)
    (inputs : B.Inputs permits env)
    (previous : ∀ u ys, D.answers u ys → B.Answered env u ys)
    (none_ : NoneTaken m) (past : Past D (R.started src start received) env m)
    (frames : FramesOn (w.realized src env start received) m xs)
    (counted : HandlesCountedIn m) (free : ¬ Race m.trace) (order : HandlesInOrder m) :
    B.Separated env m xs := by
  letI := R.bodyTypes src
  intro ms ss n path last hist
  subst m xs
  have land := readerLanding h ranges unread path frames
  refine separateStep B.basis path.run none_ ?_
    (incomingOfSelected path (inputs ms ss n land none_ counted free order))
  intro i lt
  have earlier := Before.along path.run past lt
  exact previous _ _ earlier.answers ms ss i (path.cut (Nat.le_of_lt lt)) rfl rfl

/-- The valuation used by both sets of answers is the witness's reading
of the frame. The path proof above is preserved through this stage. -/
theorem finish (separated : B.Separated env m xs)
    (state : StateAnswersAt (R.started src start received) env (R.cells src)
      (R.answers src) w.nodeOf.node w.ownVal m) : B.Answered env m xs := by
  letI := R.bodyTypes src
  intro ms ss n path last hist
  subst m xs
  exact (separated ms ss n path rfl rfl).finish B.basis state

#print axioms separate
#print axioms finish

end ReaderCalls
end Kernel.JointInduction
