import Whitefoot.ArgumentPaths
import Whitefoot.OwnProofs.RowCuts

/-!
# The answers a verdict of OWN-7 stands on

`judgeLoc` asks whether two places are apart only of places at the roots of
the two locations it compares, so its verdict stays where every other such
answer is left out (`judgeLoc_atRoots`). `callsJudgedTruly` gives the premise
`CallsJudgedTrulyAt` where every answer of the state is true.
-/

namespace Kernel
namespace CallProof

open RowComparison

variable {T K C P : Type}

/-- The answers `given`, with those whether two places are apart kept only for
places at the roots `a` and `b`. -/
def atRoots (given : Query T → Bool) (a b : SRoot) : Query T → Bool
  | .apart p q => given (.apart p q) && ((p.root == a && q.root == b) || (p.root == b && q.root == a))
  | q => given q

theorem atRoots_given {given : Query T → Bool} {a b : SRoot} {q : Query T} (h : atRoots given a b q = true) :
    given q = true := by
  cases q <;> first
    | exact h
    | exact (Bool.and_eq_true_iff.mp h).1

theorem atRoots_roots {given : Query T → Bool} {a b : SRoot} {p q : RPlace T}
    (h : atRoots given a b (.apart p q) = true) : (p.root = a ∧ q.root = b) ∨ (p.root = b ∧ q.root = a) := by
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2 with h | h
  · exact .inl ⟨eq_of_beq (Bool.and_eq_true_iff.mp h).1, eq_of_beq (Bool.and_eq_true_iff.mp h).2⟩
  · exact .inr ⟨eq_of_beq (Bool.and_eq_true_iff.mp h).1, eq_of_beq (Bool.and_eq_true_iff.mp h).2⟩

theorem noApart_atRoots (given : Query T → Bool) (a b : SRoot) : noApart (atRoots given a b) = noApart given := by
  funext q
  cases q <;> rfl

section
variable [DecidableEq T] {tc : TypeCells T} {given : Query T → Bool}

theorem steps_atRoots (a b : SRoot) (base : RPlace T) (as bs : List (StepR T)) (same : Bool) :
    judgeSteps tc (atRoots given a b) base as bs same = judgeSteps tc given base as bs same := by
  rw [← noApart_steps, noApart_atRoots, noApart_steps]

theorem judge_atRoots {a b : SRoot} {p q : RPlace T} (h : (p.root = a ∧ q.root = b) ∨ (p.root = b ∧ q.root = a)) :
    judge tc (atRoots given a b) p q = judge tc given p q := by
  have says : atRoots given a b (.apart p q) = given (.apart p q) := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [atRoots]
  unfold judge
  rw [steps_atRoots, says]

theorem before_atRoots {a b : SRoot} {p q : RPlace T}
    (h : (p.root = a ∧ q.root = b) ∨ (p.root = b ∧ q.root = a)) :
    separatedBefore tc (atRoots given a b) p q = separatedBefore tc given p q := by
  unfold separatedBefore
  dsimp only
  rw [judge_atRoots (p := p.take _) (q := q.take _) h]

/-- The verdict on two locations asks whether places are apart only of places
at the two locations' roots. -/
theorem judgeLoc_atRoots (l l' : Loc T) :
    judgeLoc tc (atRoots given l.known.root l'.known.root) l l' = judgeLoc tc given l l' := by
  cases l with
  | path p =>
    cases l' with
    | path q => exact judge_atRoots (.inl ⟨rfl, rfl⟩)
    | cover a t s m =>
      have same : separatedBefore tc (atRoots given p.root a.root) a p = separatedBefore tc given a p :=
        before_atRoots (.inr ⟨rfl, rfl⟩)
      show judgeLoc tc (atRoots given p.root a.root) _ _ = _
      simp only [judgeLoc, same]
  | cover a t s m =>
    cases l' with
    | path q =>
      have same : separatedBefore tc (atRoots given a.root q.root) a q = separatedBefore tc given a q :=
        before_atRoots (.inl ⟨rfl, rfl⟩)
      show judgeLoc tc (atRoots given a.root q.root) _ _ = _
      simp only [judgeLoc, same]
    | cover b u s' m' =>
      have same : separatedBefore tc (atRoots given a.root b.root) a b = separatedBefore tc given a b :=
        before_atRoots (.inl ⟨rfl, rfl⟩)
      show judgeLoc tc (atRoots given a.root b.root) _ _ = _
      simp only [judgeLoc, same, steps_atRoots]

end

/-- A state's answer with a row's beside it is the state's own, but for whether
two places are apart. -/
theorem own_answer [DecidableEq T] [ContractReads K] {o : OverlapAt T} {self : Boundary T K} {q : Query T}
    (no : q.isApart = false) (h : (o.withRow self).pr q = true) : o.pr q = true := by
  cases q <;> first
    | exact h
    | cases no

/-- Where every answer of the states is true, those that separate a call's
arguments are. -/
theorem callsJudgedTruly [DecidableEq T] [ContractReads K] [Code C P] {c : C} {env : Env} {prog : Prog T K}
    {r : Realization T P} {m : Machine P} (answers : AnswersHoldAt c env r m) : CallsJudgedTrulyAt c env prog r m :=
  fun s st fr fn i f _ _ _ _ _ _ _ run at_ _ _ _ _ _ _ sep =>
    ⟨((r.states fn i).withRow f.boundary).pr,
      fun q yes => ⟨yes, fun no => answers s st fr fn i q run at_.site (own_answer no yes)⟩, sep⟩

end CallProof
end Kernel
