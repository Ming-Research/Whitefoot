module

public import Whitefoot.TypeProof.Interface
public import Whitefoot.TypeProof.Subst

/-! # The rows of the type property table

Row selection depends on the declaration and the presence of a capacity.
The capability implications follow the paths each column reads.
-/

@[expose] public section


namespace Kernel

theorem tableNamesDistinct : TableNamesDistinct := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem prelude_row (n : String) (cs : List CArg) :
    (namedRow (.prelude n) cs).isSome = true ↔ n ∈ Prelude.opaqueNames := by
  constructor
  · intro h
    unfold namedRow at h
    split at h <;> simp_all [Prelude.opaqueNames]
  · intro h
    simp only [Prelude.opaqueNames, List.mem_cons, List.not_mem_nil, or_false] at h
    repeat' (apply Or.elim h <;> intro h)
    all_goals subst n; cases cs <;> rfl

/-- The host declarations and the appendix row list their names in different orders. -/
private theorem host_row (p : String) :
    p ∈ Rows.hostNames ↔ ∃ d, (DeclId.host p, d) ∈ Host.decls ∧ d.fields = [] := by
  let names := Rows.hostNames.map DeclId.host
  let ids := (Host.decls.filter fun x => x.2.fields.isEmpty).map Prod.fst
  have cover : names.all ids.contains = true ∧ ids.all names.contains = true := by
    dsimp only [names, ids]
    decide +kernel
  have listed : p ∈ Rows.hostNames ↔ DeclId.host p ∈ names := by simp [names]
  rw [listed]
  constructor
  · intro h
    have mem := List.contains_iff_mem.mp (List.all_eq_true.mp cover.1 _ h)
    obtain ⟨⟨id, d⟩, hd, eq⟩ := List.mem_map.mp mem
    change id = .host p at eq
    subst id
    exact ⟨d, (List.mem_filter.mp hd).1, List.isEmpty_iff.mp (List.mem_filter.mp hd).2⟩
  · rintro ⟨d, hd, empty⟩
    have mem : DeclId.host p ∈ ids :=
      List.mem_map.mpr ⟨(.host p, d), List.mem_filter.mpr ⟨hd, List.isEmpty_iff.mpr empty⟩, rfl⟩
    exact List.contains_iff_mem.mp (List.all_eq_true.mp cover.2 _ mem)

theorem everyTypeOneRow : EveryTypeOneRow := by
  refine ⟨?_, host_row⟩
  intro id cs
  cases id with
  | prelude n => rw [prelude_row]; simp
  | program m n =>
    have h : namedRow (.program m n) cs = none := by cases cs <;> rfl
    simp [h]
  | host p =>
    have h : namedRow (.host p) cs =
        (if Rows.hostNames.contains p then some Rows.host else none) := by cases cs <;> rfl
    rw [h]
    split <;> simp_all

theorem cellsCommuteWithSubstitution : CellsCommuteWithSubstitution := by
  intro inv t σ ρ φ ht
  cases t with
  | param k => exact (ht k rfl).elim
  | named id ts cs fs => simp only [Ty.subst, rowOf, L3.namedRow_map]
  | run b e => cases b <;> rfl
  | _ => rfl

/-! ## Copy, Drop and equality -/

/-- Only Shared can make Drop follow an extra edge to the state. -/
private theorem nominal_cells (inv : Inventory) (id : DeclId) (ts : List Ty) (cs : List CArg) (fs : List FnTy) :
    let r := rowOf inv (.named id ts cs fs)
    (r.copy = .byParts ∨ (r.copy = .no ∧ r.eq = .no ∧ id = .prelude "Array")) ∧
      (r.eq = .byParts ∨ r.eq = .no) ∧ (r.drop = .byParts ∨ id = .prelude "Shared") := by
  simp only [rowOf]
  split
  · rename_i r hr
    unfold namedRow at hr
    split at hr <;> try split at hr
    all_goals cases hr <;> refine ⟨by first | exact .inl rfl | exact .inr ⟨rfl, rfl, rfl⟩, by decide, ?_⟩
    all_goals first | exact Or.inl rfl | exact Or.inr rfl
  · split
    · unfold classRow
      repeat' split
      all_goals exact ⟨.inl rfl, .inl rfl, .inl rfl⟩
    · exact ⟨.inl rfl, .inl rfl, .inl rfl⟩

private theorem local_capabilities (inv : Inventory) (ctx : List Bound) (t : Ty)
    (program : L3.ProgramInventory inv) :
    (eqLocal inv ctx t = true → copyLocal inv ctx t = true) ∧
    (copyLocal inv ctx t = true → dropLocal inv ctx t = true ∧ stateStepTys inv t = []) := by
  cases t with
  | int b s =>
    have cells : (rowOf inv (.int b s)).copy = .yes ∧ (rowOf inv (.int b s)).drop = .yes := by
      unfold rowOf
      split <;> first | contradiction | exact ⟨rfl, rfl⟩
    simp [copyLocal, dropLocal, stateStepTys, cells.1, cells.2]
  | float b =>
    have cells : (rowOf inv (.float b)).copy = .yes ∧ (rowOf inv (.float b)).drop = .yes := by
      unfold rowOf
      split <;> first | contradiction | exact ⟨rfl, rfl⟩
    simp [copyLocal, dropLocal, stateStepTys, cells.1, cells.2]
  | unit => exact ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
  | run b e => cases b <;> exact ⟨fun h => h, fun h => ⟨h, rfl⟩⟩
  | param k =>
    have grants (b : Bound) :
        (b.grantsEq = true → b.grantsCopy = true) ∧
        (b.grantsCopy = true → b.grantsDrop = true) := by cases b <;> decide
    have h := grants (boundOf ctx k)
    exact ⟨h.1, fun cp => ⟨h.2 cp, rfl⟩⟩
  | named id ts cs fs =>
    obtain ⟨copy | ⟨copy, noEq, _⟩, eq, drop⟩ := nominal_cells inv id ts cs fs
    rotate_left
    · exact ⟨fun h => by simp [eqLocal, noEq] at h, fun h => by simp [copyLocal, copy] at h⟩
    constructor
    · rcases eq with eq | eq <;> simp [eqLocal, copyLocal, copy, eq]
    · intro cp
      have plain : inv.modifierOf (.named id ts cs fs) = .none := by
        simpa [copyLocal, copy] using cp
      rcases drop with drop | rfl
      · simp [dropLocal, stateStepTys, drop, plain]
      · obtain ⟨own, decls⟩ := program
        unfold Inventory.modifierOf at plain
        rw [Inventory.declOf, Inventory.find?, decls] at plain
        change Modifier.nocopy = .none at plain
        contradiction

theorem equalityTypeIsCopy : EqualityTypeIsCopy := by
  intro inv ctx t program eq u path
  exact (local_capabilities inv ctx u program).1 (eq u path)

theorem copyImpliesDrop : CopyImpliesDrop := by
  intro inv ctx t program copy u path
  induction path with
  | refl t => exact ((local_capabilities inv ctx t program).2 (copy t (Reach.refl t))).1
  | step t v u edge _ ih =>
    have noState := ((local_capabilities inv ctx t program).2 (copy t (Reach.refl t))).2
    have owned : v ∈ ownedStepTys inv t := by simpa [dropStepTys, noState] using edge
    exact ih fun w path => copy w (Reach.step t v w owned path)

theorem modifierRemovesCapability : ModifierRemovesCapability := by
  intro inv m n d found
  let t := ownInstance (.program m n) d
  have cells := nominal_cells inv (.program m n)
    ((List.range d.tparams.length).map Ty.param) ((List.range d.cparams).map CArg.param)
    ((List.range d.fparams).map FnTy.param)
  have copy : (rowOf inv t).copy = .byParts := cells.1.resolve_right (by intro h; cases h.2.2)
  have drop : (rowOf inv t).drop = .byParts := cells.2.2.resolve_right (by intro h; cases h)
  have modifier : inv.modifierOf t = d.modifier := by
    simp [Inventory.modifierOf, t, ownInstance, Inventory.declOf, found]
  constructor
  · intro removed cp
    exact removed (by simpa [copyLocal, copy, modifier] using cp t (Reach.refl t))
  · intro linear dp
    have root := dp t (Reach.refl t)
    simp [dropLocal, drop, modifier, linear] at root

/-! ## The two columns read by the heap walk -/

theorem heapProjection : HeapProjection := by
  intro inv pr r t decoded
  refine ⟨?_, by simp [L3.withRows, decoded]⟩
  simp only [L3.withRows, decoded, Option.any_some, L3.OwnHeap, List.any_eq_true,
    Bool.or_eq_true, beq_iff_eq, or_assoc]
  constructor
  · rintro ⟨c, mem, rfl | rfl | rfl⟩
    · exact .inl mem
    · exact .inr (.inl mem)
    · exact .inr (.inr mem)
  · rintro (mem | mem | mem)
    · exact ⟨_, mem, .inl rfl⟩
    · exact ⟨_, mem, .inr (.inl rfl)⟩
    · exact ⟨_, mem, .inr (.inr rfl)⟩

end Kernel
