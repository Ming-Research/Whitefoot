module

public import Whitefoot.SiteStates

/-! # Withholding the consequences of an unproved call [PAR-1, CALL-6] -/

@[expose] public section


namespace Kernel.CallInfo

variable {σ : StateSetting} (info : CallInfo σ)

/-- Withholding preserves the ordered invariant requirements of the parameters. -/
theorem withoutPosts_requirements : ((invariantPositions σ.toRelSetting info.withoutPosts.ctx).filter
    (·.2.2 == .requirement)) =
    ((invariantPositions σ.toRelSetting info.ctx).filter (·.2.2 == .requirement)) := by
  unfold invariantPositions
  simp only [withoutPosts, List.filter_append]
  congr 1
  have noReq : ∀ ctx : PlaceCtx σ.toRelSetting,
      (if ctx.supplied then [] else
        ctx.results.flatMap (fun (x, ty) => (σ.carries ty).map fun c => (x, c, PlaceKind.postcondition)) ++
        ctx.params.flatMap fun (x, ty) =>
          if ctx.written.contains x then
            (((σ.referent ty).map σ.carries).getD []).map fun c => (x, c, PlaceKind.postcondition)
          else []).filter (·.2.2 == .requirement) = [] := by
    intro ctx
    rw [List.filter_eq_nil_iff]
    intro p hp
    split at hp
    · cases hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨⟨x, ty⟩, _, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
      intro bad; cases bad
    · obtain ⟨⟨x, ty⟩, _, hp⟩ := List.mem_flatMap.mp hp
      dsimp only at hp
      split at hp
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
        intro bad; cases bad
      · cases hp
  exact (noReq info.withoutPosts.ctx).trans (noReq info.ctx).symm

/-- The projection on a continuation changes no requirement of the call. -/
theorem withoutPosts_owed (args : List Term) :
    info.withoutPosts.owed args = info.owed args := by
  have same := info.withoutPosts_requirements
  unfold owed invariantsOwedAtCall entryInvariants sig
  rw [same]
  rfl

/-- The two kinds of postcondition are both absent. -/
theorem withoutPosts_carried : info.withoutPosts.carriedPosts = [] := by
  unfold carriedPosts
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro p hp
  simp [withoutPosts, invariantPositions] at hp
  obtain ⟨_, _, _, _, h | h⟩ := hp <;>
    obtain ⟨_, _, rfl⟩ := h <;> intro bad <;> cases bad

theorem withoutPosts_clauses : info.withoutPosts.returnClauses = [] := by
  unfold returnClauses
  rw [withoutPosts_carried]
  rfl

private theorem fold_unchanged {α β : Type} (xs : List α) (op : β → α → β) (b : β)
    (h : ∀ x, op b x = b) : xs.foldl op b = b := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, h, ih]

/-- A withheld call still writes every place in its row and delivers
the same result. With no postconditions, no extra observations are needed. -/
theorem withoutPosts_delivers (st : State σ) :
    callContinuation σ st info.withoutPosts =
      (callValued σ st info).addValue info.result (callResult σ st info) info.resultTy := by
  have read : (callReadMap σ st info.withoutPosts).1 =
      (callValued σ st info).addValue info.result (callResult σ st info) info.resultTy := by
    unfold callReadMap
    rw [withoutPosts_clauses]
    dsimp only
    rw [fold_unchanged]
    · rfl
    · intro pair
      cases pair
      rfl
  unfold callContinuation
  rw [withoutPosts_clauses]
  unfold ContractMeasures.posts
  rw [withoutPosts_carried]
  exact read

end Kernel.CallInfo
