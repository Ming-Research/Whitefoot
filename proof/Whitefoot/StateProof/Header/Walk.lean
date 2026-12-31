module

public import Whitefoot.StateProof.Header.Indices

/-! # Ownership checks along a plain header path (REF-1) -/

@[expose] public section


namespace Kernel.HeaderPaths

variable {T : Type} [DecidableEq T] {tc : TypeCells T} {val : Valuation}
  {s : Store} {rt : Root → Option T} {z : Sel} {ps : List (StepR T)} {q : Place}

/-- The only steps paired by Spine. -/
def plainStep : StepR T → Bool
  | .field .. | .payload .. | .index .. => true
  | _ => false

inductive Walk (tc : TypeCells T) (val : Valuation) (s : Store) (rt : Root → Option T) :
    Sel → List (StepR T) → Place → Prop where
  | done {p} : Walk tc val s rt (.one p) [] p
  | step {x y a rest p} :
    plainStep a = true → selStep tc val s x a = some y →
    x.stepBound tc val s a = true → x.stepShaped tc val s a = true →
    RowEdit.slotBase tc s rt x a = true →
    Walk tc val s rt y rest p → Walk tc val s rt x (a :: rest) p

def replay (tc : TypeCells T) (val : Valuation) (s : Store) (z : Sel)
    (ps : List (StepR T)) : Option Sel :=
  ps.foldl (fun acc a => acc.bind fun x => selStep tc val s x a) (some z)

theorem Walk.finish (h : Walk tc val s rt z ps q) :
    replay tc val s z ps = some (.one q) ∧ basesTyped tc val s rt (some z) ps = true := by
  induction h with
  | done => exact ⟨rfl, rfl⟩
  | step _ move _ _ base _ ih =>
    rw [replay, List.foldl_cons, Option.bind_some, move, basesTyped, base, move, Bool.true_and]
    exact ih

theorem Walk.before (h : Walk tc val s rt z ps q) {n : Nat} {a : StepR T}
    (ha : ps[n]? = some a) :
    ∃ x, replay tc val s z (ps.take n) = some x ∧ plainStep a = true ∧
      x.stepBound tc val s a = true ∧ x.stepShaped tc val s a = true := by
  induction h generalizing n with
  | done => simp at ha
  | @step x y b rest p kind move bound shape _ _ ih =>
    cases n with
    | zero =>
      have eq : b = a := Option.some.inj ha
      subst a
      exact ⟨x, rfl, kind, bound, shape⟩
    | succ n =>
      rw [List.take_succ_cons, replay, List.foldl_cons, Option.bind_some, move]
      exact ih (n := n) (by simpa using ha)

theorem Walk.checks {act : ActId} {p : RPlace T}
    (h : Walk tc val s rt z p.steps q) (start : rootSel s act p.root = some z) :
    concretize tc val s act p = some (.one q) ∧
    (Loc.path p).boundedAt tc val s act = true ∧
    (Loc.path p).knownTyped tc val s rt act = true := by
  have atStep : ∀ n a, p.steps[n]? = some a →
      ∃ x, concretize tc val s act (p.take n) = some x ∧ plainStep a = true ∧
        x.stepBound tc val s a = true ∧ x.stepShaped tc val s a = true := by
    intro n a ha
    simp only [concretize, RPlace.take, start]
    exact h.before ha
  refine ⟨by rw [concretize, start]; exact h.finish.1, ?_, ?_⟩
  · apply Bool.and_eq_true_iff.mpr
    constructor
    · unfold boundedIn
      apply List.all_eq_true.mpr
      intro n _
      simp only [Loc.known]
      cases ha : p.steps[n]? with
      | none => rfl
      | some a =>
        obtain ⟨x, reached, kind, bound, _⟩ := atStep n a ha
        cases a <;> try rfl
        all_goals try contradiction
        case index t i =>
          simp only [Query.holds, lenOf, reached]
          cases x with
          | elems => exact bound
          | one b =>
            simp only [Sel.stepBound, Sel.len?] at bound
            cases hw : wordAt s b Layout.len <;> simp [hw] at bound ⊢
            exact bound
    · unfold shapedAlong
      apply List.all_eq_true.mpr
      intro n _
      simp only [Loc.known]
      cases ha : p.steps[n]? with
      | none => rfl
      | some a =>
        obtain ⟨x, reached, _, _, shape⟩ := atStep n a ha
        simp [reached, shape]
  · change basesTyped tc val s rt (rootSel s act p.root) p.steps = true
    rw [start]
    exact h.finish.2

end Kernel.HeaderPaths
