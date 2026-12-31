module

public import Whitefoot.Safety
public import Whitefoot.OwnProofs.RowOperands
public import Whitefoot.RelSubstitution

/-! # Transport of the entry's checks across installation of constants -/

@[expose] public section


namespace Kernel.EntryBindings

variable {C P T : Type} [Code C P] {c : C} {prog : OwnProgram T}

/-- Even when several bodies name the same constant, every occurrence
uses the value at that name in the installed code. -/
theorem root_eq {r : Root}
    (declared : ∀ x, r = .constant x →
      ∃ t v, (x, t, v) ∈ prog.constants (Code.consts (P := P) c)) :
    (startStore (prog.constants (Code.consts c)) (Code.entryStart c)).root? r =
      (Machine.start c : Machine P).store.root? r := by
  let s := startStore (prog.constants (Code.consts (P := P) c)) (Code.entryStart c)
  change s.root? r = _
  cases lookup : s.root? r with
  | some h =>
    rcases List.mem_append.mp (EntryStart.mem_of_lookup lookup) with held | named
    · exact (Machine.start_root?_of_holds (EntryStart.holds_of_mem held)).symm
    obtain ⟨⟨x, t, v⟩, mem, eq⟩ := List.mem_map.mp named
    change (Root.constant x, Held.owned v) = (r, h) at eq
    cases eq
    obtain ⟨b, _, found⟩ := List.mem_flatMap.mp mem
    obtain ⟨⟨y, u⟩, _, get⟩ := List.mem_filterMap.mp found
    obtain ⟨w, value, same⟩ := Option.map_eq_some_iff.mp get
    change (y, u, w) = (x, t, v) at same
    cases same
    exact (Machine.start_root?_of_mem (RelSubst.mem_of_lookup value)).symm
  | none =>
    have absent : ∀ h, (r, h) ∉ s.roots := by
      intro h mem
      unfold Store.root? at lookup
      cases found : s.roots.find? (·.1 == r) with
      | none => exact List.find?_eq_none.mp found _ mem (by simp)
      | some a => simp [found] at lookup
    cases get : (Machine.start c : Machine P).store.root? r with
    | none => rfl
    | some h =>
      exfalso
      rcases Machine.start_root?_some get with held | ⟨x, _, _, eq, _⟩
      · exact absent h (List.mem_append_left _ (EntryStart.mem_of_holds held))
      obtain ⟨t, v, mem⟩ := declared x eq
      exact absent (.owned v) (List.mem_append_right _
        (List.mem_map.mpr ⟨(x, t, v), mem, by simp [eq]⟩))

/-- The same placement check applies to a declared constant, a caller
binding or an object. The range anchor matters even with no elements. -/
theorem placed [DecidableEq T] {tc : TypeCells T} {b : Body T} {ct : String → T} {ot : Nat → T}
    {x : String} {t : T} {h : Held} {z : Sel}
    (typed : StartTyped tc (some b) (prog.constants (Code.consts (P := P) c)) (Code.entryStart c) ct ot)
    (param : (x, t, BindMode.ref) ∈ b.params) (arg : (x, h) ∈ (Code.entryStart c).args)
    (sel : h.sel? = some z)
    (declared : ∀ y, (RowOperands.anchor z).root = .constant y →
      ∃ u v, (y, u, v) ∈ prog.constants (Code.consts c)) :
    argPlaced tc (Machine.start c : Machine P).store
      (startRootTy (prog.constants (Code.consts c)) ct ot) b x t z = true := by
  have check := (Bool.and_eq_true_iff.mp (typed.refs b rfl x t param h arg)).1
  have eq := root_eq (c := c) (prog := prog) declared
  unfold argPlaced
  rw [← RowOperands.typed_congr (x := z) eq, ← RowOperands.placed_congr (x := z) eq]
  simpa [sel, argPlaced] using check

end Kernel.EntryBindings
