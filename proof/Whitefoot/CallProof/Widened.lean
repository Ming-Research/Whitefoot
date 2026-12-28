import Whitefoot.CallProof.Removals
import Whitefoot.ViewsProof.DuringCall

/-!
# A call's verdict on what its paths reach during the call [EFF-5, WIN-2]

A row that names a window's last element, or the slot after it, stands for
every filled slot, or every free one, that the call's removals or appends reach
(`stepsDuringCall`). The judgment that separated two paths separates them read
so too (`judgeLoc_widen`), by the same answers of the state, and by the answer
that two places are apart taken of the two as reached (`widened`). What the
rows say of a store for a pair read either way is `RowsReach`.
-/

namespace Kernel
namespace CallProof

open Joins RowComparison

variable {T : Type}

/-! ## Steps read alike stay so -/

theorem shape_during (a : StepR T) : a.duringCall.shape = a.shape.duringCall := by
  cases a <;> rfl

theorem steps_shape : ∀ ts : List (StepR T),
    (stepsDuringCall ts).map StepR.shape = stepsDuringCall (ts.map StepR.shape)
  | [] => rfl
  | [a] => congrArg (fun b => [b]) (shape_during a)
  | a :: b :: ts => congrArg (a.shape :: ·) (steps_shape (b :: ts))

theorem syms_during (v : Valuation) (a : StepR T) : a.duringCall.syms.map v = a.syms.map v := by
  cases a <;> rfl

theorem steps_syms (v : Valuation) : ∀ ts : List (StepR T),
    (stepsDuringCall ts).map (fun s => s.syms.map v) = ts.map fun s => s.syms.map v
  | [] => rfl
  | [a] => congrArg (fun b => [b]) (syms_during v a)
  | a :: b :: ts => congrArg (a.syms.map v :: ·) (steps_syms v (b :: ts))

theorem from_during {many : Bool} {ts us : List (StepR T)} (h : SameFrom many ts us) :
    SameFrom many (stepsDuringCall ts) (stepsDuringCall us) := by
  induction ts generalizing us many with
  | nil =>
    cases us with
    | nil => exact trivial
    | cons => cases h
  | cons a ts ih =>
    cases us with
    | nil => cases h
    | cons b us =>
      obtain ⟨here, after⟩ := h
      cases ts with
      | nil =>
        cases us with
        | cons => cases after
        | nil =>
          refine ⟨?_, trivial⟩
          rcases here with shape | ⟨many, both⟩
          · left
            cases a <;> cases b <;> simp_all [StepR.shape, StepR.duringCall]
          · right
            cases a <;> cases b <;> first
              | exact ⟨many, both⟩
              | cases both
      | cons a' ts =>
        cases us with
        | nil => cases after
        | cons b' us => exact ⟨here, ih after⟩

/-- Of steps read alike, the second read as a call reaches them where the first
are. -/
theorem from_reached {many : Bool} {v w : Valuation} {ts us ts' : List (StepR T)} (shapes : SameFrom many ts us)
    (vals : SamePositions v w ts us) (h : StepsReached ts ts') :
    ∃ us', StepsReached us us' ∧ SameFrom many ts' us' ∧ SamePositions v w ts' us' := by
  rcases h with rfl | rfl
  · exact ⟨us, .inl rfl, shapes, vals⟩
  · refine ⟨_, .inr rfl, from_during shapes, ?_⟩
    unfold SamePositions at vals ⊢
    rw [steps_syms, steps_syms, vals]

/-- `from_reached` of steps of one shape. -/
theorem shapes_reached {v w : Valuation} {ts us ts' : List (StepR T)} (shapes : SameShapes ts us)
    (vals : SamePositions v w ts us) (h : StepsReached ts ts') :
    ∃ us', StepsReached us us' ∧ SameShapes ts' us' ∧ SamePositions v w ts' us' := by
  rcases h with rfl | rfl
  · exact ⟨us, .inl rfl, shapes, vals⟩
  · refine ⟨_, .inr rfl, ?_, ?_⟩
    · unfold SameShapes at shapes ⊢
      rw [steps_shape, steps_shape, shapes]
    · unfold SamePositions at vals ⊢
      rw [steps_syms, steps_syms, vals]

theorem reached_append {us us' : List (StepR T)} (front : List (StepR T)) (h : StepsReached us us') :
    StepsReached (front ++ us) (front ++ us') := by
  rcases h with rfl | rfl
  · exact .inl rfl
  · cases us with
    | nil => exact .inl rfl
    | cons a us =>
      refine .inr ?_
      induction front with
      | nil => rfl
      | cons b front ih =>
        cases front with
        | nil => rfl
        | cons c front => exact congrArg (b :: ·) ih

/-- `l'` is location `l`, or `l` as a call reaches it. -/
inductive LocReached : Loc T → Loc T → Prop
  | path {r : SRoot} {ts ts' : List (StepR T)} : StepsReached ts ts' → LocReached (.path ⟨r, ts⟩) (.path ⟨r, ts'⟩)
  | cover {a : RPlace T} {t : Nat × String} {s s' : List (StepR T)} {measured : Crossed} : StepsReached s s' →
      LocReached (.cover a t s measured) (.cover a t s' measured)

theorem extend_reached (l : Loc T) {us us' : List (StepR T)} (h : StepsReached us us') :
    LocReached (l.extend us) (l.extend us') := by
  cases l with
  | path p => exact .path (reached_append p.steps h)
  | cover a t s m => exact .cover (reached_append s h)

/-! ## The judgment -/

variable [DecidableEq T] {tc : TypeCells T} {ans : Query T → Bool}

theorem reached_deref {ts ts' : List (StepR T)} (h : StepsReached ts ts') (nd : .deref ∉ ts) : .deref ∉ ts' := by
  rcases h with rfl | rfl
  · exact nd
  · intro mem
    refine nd (List.contains_iff_mem.mp ?_)
    rw [← ViewsProof.stepsDuringCall_deref]
    exact List.contains_iff_mem.mpr mem

/-- Answers, with the one that two places are apart given of each pair read as
a call reaches it too. -/
noncomputable def widened (ans : Query T → Bool) : Query T → Bool
  | .apart P Q => @decide (∃ p q : RPlace T, ans (.apart p q) = true ∧ P.root = p.root ∧ Q.root = q.root ∧
      StepsReached p.steps P.steps ∧ StepsReached q.steps Q.steps) (Classical.propDecidable _)
  | q => ans q

omit [DecidableEq T] in
theorem widened_apart {P Q : RPlace T} : widened ans (.apart P Q) = true ↔
    ∃ p q : RPlace T, ans (.apart p q) = true ∧ P.root = p.root ∧ Q.root = q.root ∧
      StepsReached p.steps P.steps ∧ StepsReached q.steps Q.steps := by
  unfold widened
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

omit [DecidableEq T] in
theorem noApart_widened : noApart (widened ans) = noApart ans := by
  funext q
  cases q <;> rfl

theorem steps_widened (as bs : List (StepR T)) (base : RPlace T) (same : Bool) :
    judgeSteps tc (widened ans) base as bs same = judgeSteps tc ans base as bs same := by
  rw [← noApart_steps, noApart_widened, noApart_steps]

/-- Two locations the judgment separates stay so as a call reaches them. -/
theorem judgeLoc_widen {l r l' r' : Loc T} (hl : LocReached l l') (hr : LocReached r r')
    (h : judgeLoc tc ans l r = .disjoint) : judgeLoc tc (widened ans) l' r' = .disjoint := by
  have before : ∀ {a q a' q' : RPlace T}, a'.root = a.root → q'.root = q.root → StepsReached a.steps a'.steps →
      StepsReached q.steps q'.steps → separatedBefore tc ans a q = true →
      separatedBefore tc (widened ans) a' q' = true := by
    intro a q a' q' ra rq ha hq sep
    refine ViewsProof.separatedBefore_reached steps_widened ra rq ha hq sep fun _ _ says => widened_apart.mpr
      ⟨_, _, says, ra, rq, ?_, ?_⟩
    · rw [ha.length, hq.length]
      exact ha.take _
    · rw [ha.length, hq.length]
      exact hq.take _
  cases hl with
  | @path root ts ts' hp =>
    cases hr with
    | @path other us us' hq =>
      exact ViewsProof.judge_reached (p := ⟨root, ts⟩) (q := ⟨other, us⟩) (p' := ⟨root, ts'⟩) (q' := ⟨other, us'⟩)
        steps_widened rfl rfl hp hq h fun _ _ says =>
          widened_apart.mpr ⟨⟨root, ts⟩, ⟨other, us⟩, says, rfl, rfl, hp, hq⟩
    | @cover b u s s' m hs =>
      have sep : separatedBefore tc ans b ⟨root, ts⟩ = true := by
        by_cases e : separatedBefore tc ans b ⟨root, ts⟩ = true
        · exact e
        · simp [judgeLoc, e] at h
      exact ite_eq_left (before (a := b) (q := ⟨root, ts⟩) (a' := b) (q' := ⟨root, ts'⟩) rfl rfl (.inl rfl) hp sep)
  | @cover a t s s' m hs =>
    cases hr with
    | @path root ts ts' hq =>
      have sep : separatedBefore tc ans a ⟨root, ts⟩ = true := by
        by_cases e : separatedBefore tc ans a ⟨root, ts⟩ = true
        · exact e
        · simp [judgeLoc, e] at h
      exact ite_eq_left (before (a := a) (q := ⟨root, ts⟩) (a' := a) (q' := ⟨root, ts'⟩) rfl rfl (.inl rfl) hq sep)
    | @cover b u w w' m' hw =>
      by_cases eq : t = u
      · subst u
        simp only [judgeLoc, beq_self_eq_true, ite_true] at h ⊢
        rw [steps_widened]
        exact ViewsProof.judgeSteps_reached hs hw h
      · have ne : ¬(t == u) = true := fun e => eq (beq_iff_eq.mp e)
        have sep : separatedBefore tc ans a b = true := by
          by_cases e : separatedBefore tc ans a b = true
          · exact e
          · simp [judgeLoc, eq, e] at h
        exact (ite_eq_right ne).trans
          (ite_eq_left (before (a := a) (q := b) (a' := a) (q' := b) rfl rfl (.inl rfl) (.inl rfl) sep))

/-! ## The rows' answers -/

section
variable {val : Valuation} {entry now : Store} {act : ActId}

/-- What the first place selects is apart from what the second does, and the
second clears the storage of each part of the first. -/
def Separate (tc : TypeCells T) (val : Valuation) (now : Store) (act : ActId) (p q : RPlace T) : Prop :=
  ∀ y, q.Stands tc val now act y →
    (∀ x, p.Stands tc val now act x → x.Apart y) ∧ ∀ k z, (p.take k).Stands tc val now act z → y.clears z

/-- Each two places the answers hold apart are separate in a store, in either
order, and as a call reaches them too. -/
def RowsReach (tc : TypeCells T) (ans : Query T → Bool) (val : Valuation) (now : Store) (act : ActId) : Prop :=
  ∀ (p q : RPlace T) (ps qs : List (StepR T)), ans (.apart p q) = true → StepsReached p.steps ps →
    StepsReached q.steps qs → Separate tc val now act ⟨p.root, ps⟩ ⟨q.root, qs⟩ ∧
      Separate tc val now act ⟨q.root, qs⟩ ⟨p.root, ps⟩

/-- Answers as part L4's comparison reads them, where each two places they hold
apart are separate. -/
theorem facts_of (cells : LawfulCells tc) (held : heldWellFormed now act = true)
    (answers : ∀ q, q.isApart = false → ans q = true → q.holds tc val entry act = true)
    (sep : ∀ p q, ans (.apart p q) = true → Separate tc val now act p q ∧ Separate tc val now act q p) :
    RowFacts tc ans val entry now act ∧ RowsClear tc ans val now act := by
  have rows : ∀ {p q : RPlace T} {y : Sel}, (ans (.apart p q) = true ∨ ans (.apart q p) = true) →
      Cut tc val now act q y → (∀ x, Cut tc val now act p x → x.Apart y) ∧
        ∀ k z, concretize tc val now act (p.take k) = some z → Cut tc val now act (p.take k) z → y.clears z := by
    intro p q y says hy
    obtain ⟨v, sv, ev⟩ := cut_stands hy
    have both : Separate tc val now act p q := says.elim (fun h => (sep _ _ h).1) fun h => (sep _ _ h).2
    obtain ⟨one, two⟩ := both v sv
    refine ⟨fun x hx => ?_, fun k z hz cz => ?_⟩
    · obtain ⟨u, su, eu⟩ := cut_stands hx
      exact apart_under (one u su) eu ev
    · obtain ⟨u, su, _⟩ := cut_stands cz
      have same : u = z := Option.some.inj (su.2.symm.trans hz)
      subst same
      exact clears_under (two k u su) ev
  exact ⟨⟨cells, held, answers, fun p q x y hp hx hy => (rows (.inl hp) hy).1 x hx⟩,
    fun p q k z y hp hz cz hy => (rows hp hy).2 k z hz cz⟩

/-- The same of the answers taken of each pair as a call reaches it. -/
theorem facts_widened (facts : RowFacts tc ans val entry now act) (reach : RowsReach tc ans val now act) :
    RowFacts tc (widened ans) val entry now act ∧ RowsClear tc (widened ans) val now act := by
  refine facts_of facts.cells facts.held (fun q no yes => facts.answers q no ?_) fun P Q yes => ?_
  · cases q <;> first
      | exact yes
      | cases no
  · obtain ⟨p, q, says, rp, rq, hp, hq⟩ := widened_apart.mp yes
    have := reach p q P.steps Q.steps says hp hq
    rw [← rp, ← rq] at this
    exact this

end

end CallProof
end Kernel
