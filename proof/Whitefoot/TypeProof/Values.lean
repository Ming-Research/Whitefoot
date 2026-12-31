module

public import Whitefoot.StatementsL3

/-! # Value equality and release

A successful comparison identifies the two trees. The converse needs the
equality type hypothesis, since a float does not even compare equal to itself
with `eqValue`. Both reflexivity and absence of release work pass from a
value's type to the parts that the value actually holds.
-/

@[expose] public section


namespace Kernel

mutual
/-- Two values that compare equal are one value. -/
theorem eqValue_same (a b : Owned) (h : eqValue a b = true) : a = b := by
  cases a <;> cases b <;> simp [eqValue, and_assoc] at h ⊢
  all_goals first | exact h | exact ⟨h.1, h.2.1, eqParts_same _ _ h.2.2⟩

theorem eqParts_same (ps qs : Parts) (h : eqParts ps qs = true) : ps = qs := by
  cases ps <;> cases qs <;> simp [eqParts] at h ⊢
  · exact eqParts_same _ _ h
  · exact ⟨eqValue_same _ _ h.1, eqParts_same _ _ h.2⟩
end

variable {inv : Inventory} {t : Ty} {ts : List Ty} {ps : Parts}

private theorem held_owned {u : Ty} (held : u ∈ holdingStepTys inv t) :
    u ∈ ownedStepTys inv t := by
  unfold holdingStepTys at held
  split at held
  · simp at held
  · exact held

private theorem fields_held {d : DeclId} {cs : List CArg} {fas : List FnTy} {decl : Decl} {fs : List Field}
    (lookup : inv.find? d = some decl)
    (row : (rowOf inv (.named d ts cs fas)).parts = .fieldsOwned ∨
      (rowOf inv (.named d ts cs fas)).parts = .payloadFieldsOwned)
    (fields : fs ⊆ decl.allFields) :
    fs.map (fun f => f.ty.subst ts cs fas) ⊆ holdingStepTys inv (.named d ts cs fas) := by
  have steps : holdingStepTys inv (.named d ts cs fas) =
      decl.allFields.map (fun f => f.ty.subst ts cs fas) := by
    rcases row with r | r <;>
      simp [holdingStepTys, hasZeroElementCapacity, ownedStepTys, r, partsStepTys,
        declFieldTys, Inventory.declOf, lookup]
  rw [steps]
  intro u hu
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hu
  exact List.mem_map.mpr ⟨f, fields hf, rfl⟩

private theorem elements_held (inv : Inventory) (e : Ty) (n : Nat) :
    List.replicate n e ⊆ holdingStepTys inv (.named (.prelude "Array") [e] [.lit n] []) := by
  intro u hu
  cases n with
  | zero => simp at hu
  | succ n =>
    rw [(List.mem_replicate.mp hu).2]
    change e ∈ [e]
    exact List.mem_cons_self

def ValueFacts (inv : Inventory) (t : Ty) (v : Owned) : Prop :=
  (IsEqType inv [] t → eqValue v v = true) ∧
  (¬ ReleaseWorks inv [] t → v.handles = [] ∧ v.allocations = 0)

def PartsFacts (inv : Inventory) (ts : List Ty) (ps : Parts) : Prop :=
  ((∀ u ∈ ts, IsEqType inv [] u) → eqParts ps ps = true) ∧
  ((∀ u ∈ ts, ¬ ReleaseWorks inv [] u) → ps.handles = [] ∧ ps.allocations = 0)

private theorem aggregate_facts (tag : Nat) (parts : PartsFacts inv ts ps)
    (held : ts ⊆ holdingStepTys inv t) : ValueFacts inv t (.agg false tag ps) := by
  constructor
  · intro eq
    have same := parts.1 fun u hu w path =>
      eq w (Reach.step t u w (held_owned (held hu)) path)
    simp [eqValue, same]
  · intro quiet
    have none : ∀ u ∈ ts, ¬ ReleaseWorks inv [] u := by
      rintro u hu ⟨w, path, action⟩
      exact quiet ⟨w, Reach.step t u w (held hu) path, action⟩
    obtain ⟨handles, allocs⟩ := parts.2 none
    simp [Owned.handles, Owned.allocations, handles, allocs]

private theorem typed_facts {v : Owned} (typed : HasType inv t v) : ValueFacts inv t v := by
  refine @HasType.rec inv (fun t v _ => ValueFacts inv t v) (fun ts ps _ => PartsFacts inv ts ps)
    ?int ?float ?unit ?struct_ ?fieldless ?enum_ ?array ?box ?handle ?nil ?cons t v typed
  case int =>
    intro bits signed x _
    exact ⟨fun _ => by simp [eqValue], fun _ => ⟨rfl, rfl⟩⟩
  case float =>
    intro f bits x width _
    refine ⟨fun eq => ?_, fun _ => ⟨rfl, rfl⟩⟩
    have h := eq _ (Reach.refl _)
    subst width
    cases f <;> change false = true at h <;> contradiction
  case unit => exact ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
  case struct_ =>
    intro d ts cs fas decl ps lookup row _ parts
    exact aggregate_facts 0 parts (fields_held lookup (.inl row) (fun _ hf =>
      List.mem_append_left _ hf))
  case fieldless =>
    intro d ts cs fas _ _
    exact ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
  case enum_ =>
    intro d ts cs fas decl tag variant ps lookup row selected _ parts
    refine aggregate_facts tag parts (fields_held lookup (.inr row) ?_)
    intro f hf
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨variant, Decl.mem_variantsByTag (List.mem_of_getElem? selected), hf⟩)
  case array =>
    intro e n ps _ parts
    have slots := aggregate_facts 0 parts (elements_held inv e n)
    constructor
    · intro eq
      simpa [Owned.arrayParts, u64V, eqValue, eqParts] using slots.1 eq
    · intro quiet
      simpa [Owned.arrayParts, u64V, Owned.handles, Parts.handles, Owned.allocations,
        Parts.allocations] using slots.2 quiet
  case box =>
    intro e v _ _
    constructor
    · intro eq
      have h := eq _ (Reach.refl _)
      change false = true at h
      contradiction
    · exact fun quiet => False.elim (quiet ⟨_, Reach.refl _, rfl⟩)
  case handle =>
    intro t o row
    refine ⟨fun _ => by simp [eqValue], fun quiet => False.elim (quiet ⟨t, Reach.refl _, ?_⟩)⟩
    simp [releaseAction, row]
  case nil => exact ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
  case cons =>
    intro t ts v ps _ _ head tail
    constructor
    · intro eq
      have first := head.1 (eq t List.mem_cons_self)
      have rest := tail.1 fun u hu => eq u (List.mem_cons_of_mem _ hu)
      simp [eqParts, first, rest]
    · intro quiet
      obtain ⟨vh, va⟩ := head.2 (quiet t List.mem_cons_self)
      obtain ⟨ph, pa⟩ := tail.2 fun u hu => quiet u (List.mem_cons_of_mem _ hu)
      simp [Parts.handles, Parts.allocations, vh, va, ph, pa]

theorem eqValueIsIdentity : EqValueIsIdentity := by
  intro inv t a b _ typed _ eq
  refine ⟨eqValue_same a b, ?_⟩
  rintro rfl
  exact (typed_facts typed).1 eq

theorem releaseCellCovers : ReleaseCellCovers := by
  intro inv t v _ typed quiet
  obtain ⟨handles, allocs⟩ := (typed_facts typed).2 quiet
  simp [Owned.releaseWork, handles, allocs]

end Kernel
