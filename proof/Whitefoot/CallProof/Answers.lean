module

public import Whitefoot.ArgumentPaths
public import Whitefoot.OwnProofs.RowCuts

/-!
# The answers a verdict of OWN-7 stands on

`judgeLoc` asks whether two places are apart only of places at the roots of
the two locations it compares, so its verdict stays where every other such
answer is left out (`judgeLoc_atRoots`). `callsJudgedTruly` gives the premise
`CallsJudgedTrulyAt` where every answer of the state is true.
-/

@[expose] public section


namespace Kernel
namespace CallProof

open RowComparison

variable {T K C P : Type}

/-- The answers `ans`, with those whether two places are apart kept only for
places at the roots `a` and `b`. -/
def atRoots (ans : Query T → Bool) (a b : SRoot) : Query T → Bool
  | .apart p q => ans (.apart p q) && ((p.root == a && q.root == b) || (p.root == b && q.root == a))
  | q => ans q

theorem atRoots_given {ans : Query T → Bool} {a b : SRoot} {q : Query T} (h : atRoots ans a b q = true) :
    ans q = true := by
  cases q <;> first
    | exact h
    | exact (Bool.and_eq_true_iff.mp h).1

theorem atRoots_roots {ans : Query T → Bool} {a b : SRoot} {p q : RPlace T}
    (h : atRoots ans a b (.apart p q) = true) : (p.root = a ∧ q.root = b) ∨ (p.root = b ∧ q.root = a) := by
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2 with h | h
  · exact .inl ⟨eq_of_beq (Bool.and_eq_true_iff.mp h).1, eq_of_beq (Bool.and_eq_true_iff.mp h).2⟩
  · exact .inr ⟨eq_of_beq (Bool.and_eq_true_iff.mp h).1, eq_of_beq (Bool.and_eq_true_iff.mp h).2⟩

theorem noApart_atRoots (ans : Query T → Bool) (a b : SRoot) : noApart (atRoots ans a b) = noApart ans := by
  funext q
  cases q <;> rfl

section
variable [DecidableEq T] {tc : TypeCells T} {ans : Query T → Bool}

theorem steps_atRoots (a b : SRoot) (base : RPlace T) (as bs : List (StepR T)) (same : Bool) :
    judgeSteps tc (atRoots ans a b) base as bs same = judgeSteps tc ans base as bs same := by
  rw [← noApart_steps, noApart_atRoots, noApart_steps]

theorem judge_atRoots {a b : SRoot} {p q : RPlace T} (h : (p.root = a ∧ q.root = b) ∨ (p.root = b ∧ q.root = a)) :
    judge tc (atRoots ans a b) p q = judge tc ans p q := by
  have says : atRoots ans a b (.apart p q) = ans (.apart p q) := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [atRoots]
  unfold judge
  rw [steps_atRoots, says]

theorem before_atRoots {a b : SRoot} {p q : RPlace T}
    (h : (p.root = a ∧ q.root = b) ∨ (p.root = b ∧ q.root = a)) :
    separatedBefore tc (atRoots ans a b) p q = separatedBefore tc ans p q := by
  unfold separatedBefore
  dsimp only
  rw [judge_atRoots (p := p.take _) (q := q.take _) h]

/-- The verdict on two locations asks whether places are apart only of places
at the two locations' roots. -/
theorem judgeLoc_atRoots (l l' : Loc T) :
    judgeLoc tc (atRoots ans l.known.root l'.known.root) l l' = judgeLoc tc ans l l' := by
  cases l with
  | path p =>
    cases l' with
    | path q => exact judge_atRoots (.inl ⟨rfl, rfl⟩)
    | cover a t s m =>
      have same : separatedBefore tc (atRoots ans p.root a.root) a p = separatedBefore tc ans a p :=
        before_atRoots (.inr ⟨rfl, rfl⟩)
      show judgeLoc tc (atRoots ans p.root a.root) _ _ = _
      simp only [judgeLoc, same]
  | cover a t s m =>
    cases l' with
    | path q =>
      have same : separatedBefore tc (atRoots ans a.root q.root) a q = separatedBefore tc ans a q :=
        before_atRoots (.inl ⟨rfl, rfl⟩)
      show judgeLoc tc (atRoots ans a.root q.root) _ _ = _
      simp only [judgeLoc, same]
    | cover b u s' m' =>
      have same : separatedBefore tc (atRoots ans a.root b.root) a b = separatedBefore tc ans a b :=
        before_atRoots (.inl ⟨rfl, rfl⟩)
      show judgeLoc tc (atRoots ans a.root b.root) _ _ = _
      simp only [judgeLoc, same, steps_atRoots]

end

/-- A state's answer with a row's beside it is the state's own, but for whether
two places are apart. -/
theorem own_answer [DecidableEq T] [TypeSys T] [ContractReads K] {o : OverlapAt T} {self : Boundary T K} {q : Query T}
    (no : q.isApart = false) (h : (o.withRow self).pr q = true) : o.pr q = true := by
  cases q <;> first
    | exact h
    | cases no

/-- The row gives the ownership answer wherever the two paths stand.
For two reference parameters it needs only that both are kept.
The prefix conclusions of `RowApartOn` remain available separately. -/
theorem rowAnswer [DecidableEq T] [TypeSys T] [ContractReads K] {self : Boundary T K}
    {o : OverlapAt T} {val : Valuation} {now : Store} {act : ActId} {p q : RPlace T}
    {ok : String → Prop} (rows : RowApartOn ok self o val now act)
    (kept : RootsKept ok p.root q.root) (yes : rowApart self o p q = true) :
    (Query.apart p q).answerHolds o.tc val now act = true := by
  apply Bool.or_eq_true_iff.mpr
  by_cases both : (Loc.boundedAt o.tc val now act (.path p) && Loc.boundedAt o.tc val now act (.path q)) = true
  · right
    cases hp : concretize o.tc val now act p with
    | none => simp [Query.holds, hp]
    | some x =>
      cases hq : concretize o.tc val now act q with
      | none => simp [Query.holds, hp, hq]
      | some y =>
        have plain : (!p.hasDeref && !q.hasDeref) = true := (Bool.and_eq_true_iff.mp yes).1
        obtain ⟨np, nq⟩ := Bool.and_eq_true_iff.mp plain
        obtain ⟨bp, bq⟩ := Bool.and_eq_true_iff.mp both
        have held (r : RPlace T) (nd : (!r.hasDeref) = true) (b : Loc.boundedAt o.tc val now act (.path r) = true) :
            r.heldAt o.tc val now act = true :=
          Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨nd, (Bool.and_eq_true_iff.mp b).1⟩,
            (Bool.and_eq_true_iff.mp b).2⟩
        exact query_of_apart hp hq ((rows p q _ _ y kept
          (.inl yes) (.inl rfl) (.inl rfl) ⟨held q nq bq, hq⟩).1 x ⟨held p np bp, hp⟩)
  · exact .inl (by simp only [Bool.eq_false_iff.mpr both, Bool.not_false])

/-- Where every answer of the states is true, those that separate a call's
arguments are. -/
theorem callsJudgedTruly [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] [PointReading P] {c : C} {env : Env} {prog : Prog T K}
    {r : Realization T P} {m : Machine P} (answers : AnswersHoldAt c env r m) : CallsJudgedTrulyAt c env prog r m :=
  fun s st fr fn i f _ _ _ _ _ _ _ run at_ _ _ _ _ _ _ sep =>
    ⟨((r.states fn i).withRow f.boundary).pr,
      fun q yes => ⟨yes, fun no => answers s st fr fn i q run at_.site (own_answer no yes)⟩, sep⟩

end CallProof
end Kernel
