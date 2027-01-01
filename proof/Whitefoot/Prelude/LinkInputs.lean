module

public import Whitefoot.Prelude.LinkedSites

/-! # Execution inputs and link failure

Keep the outer option. Failure, an empty table and a table of entries
without continuations are three different observations. -/

@[expose] public section


namespace Kernel.Prelude

variable {P : Type}

def phase (d : Definition P) : Bool := d.after.isSome

/-- Each side computes its own phase. Comparing the two definitions
themselves would unfold every row before finding that they differ. -/
private theorem same_some {a b : Definition P} {v : Bool} (left : phase a = v) (right : phase b = v) :
    (some a).map phase = (some b).map phase := congrArg some (left.trans right.symm)

private theorem same_none {α : Type} {a b : Option α} (left : a = none) (right : b = none) :
    a = b := left.trans right.symm

local macro "same_phase" : tactic => `(tactic| first
  | exact same_none rfl rfl
  | exact same_some (v := true) rfl rfl
  | exact same_some (v := false) rfl rfl)

private theorem object_phases (tc uc : TypeCells Ty) (fn : Fn Ty RelClause)
    (p : BoundaryParam Ty) (entry next : P) :
    (supplyObject tc fn p entry next).map phase =
      (supplyObject uc fn p entry next).map phase := by
  have op : (objectOp fn.name (releaseWalk tc p.type)).isSome =
      (objectOp fn.name (releaseWalk uc p.type)).isSome := by
    cases hf : function? fn.name with
    | none => simp [objectOp, hf]
    | some f =>
      simp only [objectOp, hf, Option.bind_eq_bind, Option.bind_some]
      split <;> rfl
  unfold supplyObject
  dsimp only
  cases l : objectOp fn.name (releaseWalk tc p.type) <;>
    cases r : objectOp fn.name (releaseWalk uc p.type) <;>
    rw [l, r] at op
  · split
    · same_phase
    split
    · same_phase
    split
    · same_phase
    split <;> same_phase
  · cases op
  · cases op
  · same_phase

private theorem window_phases (tc uc : TypeCells Ty) (fn : Fn Ty RelClause)
    (types : List Ty) (row : WindowRow) (entry next : P) :
    (supplyWindow tc fn types row entry next).map phase =
      (supplyWindow uc fn types row entry next).map phase := by
  unfold supplyWindow
  dsimp only
  split
  · split <;> split <;> same_phase
  · rfl

private theorem named_phases (tc uc : TypeCells Ty) (left right : Inputs)
    (fn : Fn Ty RelClause) (entry next : P) :
    (supplyNamed tc left fn entry next).map phase =
      (supplyNamed uc right fn entry next).map phase := by
  unfold supplyNamed
  split <;> same_phase

private theorem fallback_phases {a b l r : Option (Definition P)}
    (obj : a.map phase = b.map phase) (rest : l.map phase = r.map phase) :
    (match a with | some d => some d | none => l).map phase =
      (match b with | some d => some d | none => r).map phase := by
  cases a <;> cases b
  · exact rest
  · cases obj
  · cases obj
  · exact obj

private theorem supply_phases (inv : Inventory) (left right : Inputs)
    (fn : Fn Ty RelClause) (types : List Ty) (consts : List CArg) (entry next : P) :
    (supply (executionCells inv left) left fn types consts entry next).map phase =
      (supply (executionCells inv right) right fn types consts entry next).map phase := by
  let object := fun (tc : TypeCells Ty) => match fn.boundary.params with
    | [p] => supplyObject tc fn p entry next
    | _ => none
  have same : (object (executionCells inv left)).map phase =
      (object (executionCells inv right)).map phase := by
    unfold object
    split
    · exact object_phases _ _ _ _ _ _
    · rfl
  unfold supply
  split
  · dsimp only
    refine fallback_phases same ?_
    split
    · exact window_phases _ _ _ _ _ _ _
    · cases h : fn.boundary.results.head? with
      | none => exact same_none rfl rfl
      | some result =>
        have eq : construction (P := P) (executionCells inv left) fn.name types consts result =
            construction (executionCells inv right) fn.name types consts result := by
          unfold construction
          split <;> rfl
        simp only [Option.bind_some, eq]
        split
        · same_phase
        · exact named_phases _ _ _ _ _ _ _
  · rfl

private theorem mapM_phases {α β γ : Type} (f g : α → Option β) (view : β → γ)
    (same : ∀ x, (f x).map view = (g x).map view) (xs : List α) :
    (xs.mapM f).map (List.map view) = (xs.mapM g).map (List.map view) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, List.mapM_cons]
    have head := same x
    cases hf : f x <;> cases hg : g x <;> rw [hf, hg] at head
    · rfl
    · cases head
    · cases head
    · have eq := Option.some.inj head
      cases lt : xs.mapM f <;> cases rt : xs.mapM g <;> rw [lt, rt] at ih
      · rfl
      · cases ih
      · cases ih
      · have rest := Option.some.inj ih
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some,
          List.map_cons, eq, rest]

/-- Input-dependent walks and reports do not decide whether an instance
can be built or whether it has a second row. -/
theorem linkDefinitions_phases (inv : Inventory) (left right : Inputs) (apps : List Application)
    (enter resume : Nat → P) :
    (linkDefinitions inv left apps enter resume).map (List.map fun d => d.after.isSome) =
      (linkDefinitions inv right apps enter resume).map (List.map fun d => d.after.isSome) := by
  unfold linkDefinitions
  cases h : (guard (apps.map (·.id)).Nodup : Option Unit) with
  | none => exact same_none rfl rfl
  | some u =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    apply mapM_phases
    rintro ⟨app, i⟩
    dsimp only
    cases hs : specializationOf app.name app.types app.consts inv with
    | none => exact same_none rfl rfl
    | some sel =>
      simp only [Option.bind_some]
      have same := supply_phases inv left right sel.fn app.types sel.consts (enter i) (resume i)
      cases l : supply (executionCells inv left) left sel.fn app.types sel.consts (enter i) (resume i) <;>
        cases r : supply (executionCells inv right) right sel.fn app.types sel.consts (enter i) (resume i) <;>
        rw [l, r] at same <;> exact same

theorem LinkedSites.source_independent (inv : Inventory) (left right : Inputs)
    (prm : RowParams) (src : Source) (apps : List Application) (calls : List ((String × Nat) × CallName)) :
    (LinkedSites.ofSource inv left prm src apps calls).map (·.sites.base.source) =
      (LinkedSites.ofSource inv right prm src apps calls).map (·.sites.base.source) := by
  have same := linkDefinitions_phases inv left right apps suppliedPt resumePt
  unfold LinkedSites.ofSource sourceDefinitions
  cases l : linkDefinitions inv left apps suppliedPt resumePt <;>
    cases r : linkDefinitions inv right apps suppliedPt resumePt <;> rw [l, r] at same
  · exact same_none rfl rfl
  · cases same
  · cases same
  · exact congrArg some (sourceWithDefinitions_eq l r src calls)

end Kernel.Prelude
