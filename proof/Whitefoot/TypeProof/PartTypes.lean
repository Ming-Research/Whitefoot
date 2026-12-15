import Whitefoot.TypeProof.Finite
import Whitefoot.TypeProof.Subst
import Whitefoot.Chapter6Statements

/-! # Finiteness of owned part types

A step from a nominal commutes with substitution. A path can also
reach a type parameter and then continue inside its actual argument.
-/

namespace Kernel.L3

variable {inv : Inventory} {id : DeclId} {ts : List Ty} {cs : List CArg} {t u : Ty}

theorem find_mem {d : Decl} (found : inv.find? id = some d) : (id, d) ∈ inv.decls := by
  unfold Inventory.find? at found
  obtain ⟨⟨i, decl⟩, get, rfl⟩ := Option.map_eq_some_iff.mp found
  have e : i = id := by simpa using List.find?_some get
  subst i
  exact List.mem_of_find?_eq_some get

namespace PartTypes

private def Fields (p : PartsCell) : Prop := p = .fieldsOwned ∨ p = .payloadFieldsOwned

private theorem named_not_fields {r : TypeRow} (h : namedRow id [] = some r) :
    ¬ Fields r.parts := by
  unfold namedRow at h
  split at h <;> (try split at h) <;> cases h <;> unfold Fields <;> decide

/-- Only a runtime capacity can be absent. Such a row selects no fields. -/
private theorem field_domain (decls : Declarations inv) (arity : Arity inv id ts cs)
    (cell : Fields (rowOf inv (.named id ts cs)).parts) :
    ∃ d, inv.find? id = some d ∧ ∀ f ∈ d.allFields,
      Applied inv f.ty ∧ Scoped ts.length cs.length f.ty := by
  obtain ⟨d, hd, types, hc⟩ := arity
  rcases hc with consts | ⟨rfl, r, s, hr, _⟩
  · refine ⟨d, hd, ?_⟩
    rw [types, consts]
    exact decls.2.2.2 id d (find_mem hd)
  · rw [rowOf, hr] at cell
    exact (named_not_fields hr cell).elim

private theorem step_cases (edge : u ∈ ownedStepTys inv (.named id ts cs)) :
    (Fields (rowOf inv (.named id ts cs)).parts ∧
      u ∈ declFieldTys inv (.named id ts cs) ts cs) ∨
    u ∈ ts ∨ ∃ v ∈ ts, u = v.option := by
  rw [ownedStepTys] at edge
  cases e : (rowOf inv (.named id ts cs)).parts <;> rw [e, partsStepTys] at edge
  case fieldsOwned => exact .inl ⟨.inl rfl, edge⟩
  case payloadFieldsOwned => exact .inl ⟨.inr rfl, edge⟩
  case elementsOwned => exact .inr (.inl (List.mem_of_mem_take edge))
  case contentOwned => exact .inr (.inl (List.mem_of_mem_take edge))
  case entriesOwned =>
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp edge
    exact .inr (.inr ⟨v, List.mem_of_mem_take hv, rfl⟩)
  all_goals cases edge

private theorem option_arity (program : ProgramInventory inv) (x : Ty) :
    Arity inv (.prelude "Option") [x] [] := by
  obtain ⟨own, eq⟩ := program
  let d : Decl :=
    { kind := .enum, tparams := [.none],
      variants := [{ name := "None" }, { name := "Some", fields := [{ name := "value", ty := .param 0 }] }] }
  refine ⟨d, ?_, rfl, .inl rfl⟩
  unfold Inventory.find?
  rw [eq]
  rfl

variable {n c : Nat}

private theorem step_applied (decls : Declarations inv)
    (ok : Applied inv t ∧ Scoped n c t) (edge : u ∈ ownedStepTys inv t) :
    Applied inv u ∧ Scoped n c u := by
  cases t with
  | named i us ds =>
    obtain ⟨arity, args⟩ := applied_named.mp ok.1
    obtain ⟨types, consts⟩ := scoped_named.mp ok.2
    rcases step_cases edge with ⟨cell, field⟩ | mem | ⟨v, hv, rfl⟩
    · obtain ⟨d, hd, fields⟩ := field_domain decls arity cell
      simp only [declFieldTys, Inventory.declOf, hd] at field
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp field
      exact ⟨(fields f hf).1.subst args ds, (fields f hf).2.subst types consts⟩
    · exact ⟨args _ mem, types _ mem⟩
    · exact ⟨applied_named.mpr ⟨option_arity decls.1 v, by simpa using args v hv⟩,
        scoped_named.mpr ⟨by simpa using types v hv, by simp⟩⟩
  | _ => cases edge

theorem ownedPart_applied (decls : Declarations inv)
    (ok : Applied inv t ∧ Scoped n c t) (path : OwnedPart inv t u) :
    Applied inv u ∧ Scoped n c u := by
  unfold OwnedPart at path
  induction path with
  | refl => exact ok
  | step _ _ _ edge _ ih => exact ih (step_applied decls ok edge)

private theorem namedRow_map (i : DeclId) (ds : List CArg) (f : CArg → CArg) :
    namedRow i (ds.map f) = namedRow i ds := by
  cases ds with
  | nil => rfl
  | cons a as =>
    rw [List.map_cons]
    unfold namedRow
    split <;> first | rfl | (split <;> first | rfl | contradiction)

/-- Only the fields case needs scope. All other nonempty cells take a
prefix of the type arguments, possibly wrapping its elements in Option. -/
theorem ownedStep_subst (decls : Declarations inv) (ok : Applied inv (.named id ts cs))
    (σ : List Ty) (ρ : List CArg) :
    ownedStepTys inv ((Ty.named id ts cs).subst σ ρ) =
      (ownedStepTys inv (.named id ts cs)).map (Ty.subst σ ρ) := by
  have row : rowOf inv (.named id (ts.map (Ty.subst σ ρ)) (cs.map (CArg.subst ρ))) =
      rowOf inv (.named id ts cs) := by simp only [rowOf, namedRow_map]
  have fields (cell : Fields (rowOf inv (.named id ts cs)).parts) :
      declFieldTys inv (.named id (ts.map (Ty.subst σ ρ)) (cs.map (CArg.subst ρ)))
          (ts.map (Ty.subst σ ρ)) (cs.map (CArg.subst ρ)) =
        (declFieldTys inv (.named id ts cs) ts cs).map (Ty.subst σ ρ) := by
    obtain ⟨d, hd, domain⟩ := field_domain decls (applied_named.mp ok).1 cell
    simp only [declFieldTys, Inventory.declOf, hd, List.map_map]
    exact List.map_congr_left fun f hf => (subst_comp σ ρ (domain f hf).2).symm
  simp only [Ty.subst, substList_eq_map, ownedStepTys, row]
  cases e : (rowOf inv (.named id ts cs)).parts
  case fieldsOwned => exact fields (.inl e)
  case payloadFieldsOwned => exact fields (.inr e)
  all_goals cases ts <;> rfl

theorem ownedPart_subst (decls : Declarations inv) (ok : Applied inv t ∧ Scoped n c t)
    (σ : List Ty) (ρ : List CArg) (path : OwnedPart inv (t.subst σ ρ) u) :
    ∃ v, OwnedPart inv t v ∧ (u = v.subst σ ρ ∨
      ∃ j, v = .param j ∧ OwnedPart inv (σ.getD j (.param j)) u) := by
  unfold OwnedPart at path
  generalize eq : Ty.subst σ ρ t = start at path
  induction path generalizing t with
  | refl => exact ⟨t, Reach.refl _, .inl eq.symm⟩
  | step x y z edge rest ih =>
    subst x
    cases t with
    | param j =>
      exact ⟨_, Reach.refl _, .inr ⟨j, rfl, Reach.step _ _ _ edge rest⟩⟩
    | named i us ds =>
      rw [ownedStep_subst decls ok.1] at edge
      obtain ⟨v, hv, ev⟩ := List.mem_map.mp edge
      obtain ⟨w, hw, choice⟩ := ih (step_applied decls ok hv) ev
      exact ⟨w, Reach.step _ _ _ hv hw, choice⟩
    | _ => simp [Ty.subst, ownedStepTys] at edge

end PartTypes
end Kernel.L3
