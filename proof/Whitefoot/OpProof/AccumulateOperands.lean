module

public import Whitefoot.OpProof.Accumulate
public import Whitefoot.Concurrency

/-!
# The operands of a row with an accumulation identity [PAR-4, OP-17]

A row that has an accumulation identity at a type takes both its operands of one
type, so where it has a value and one operand is of the type, the other is too
(`identityRow`). With the identity laws that gives what a cell's accumulation
needs of the row: it is lawful at the type, its value at two operands of the type
is the family's combination, and it has no value at an operand of another type
(`accumulating_apply`). A value of such a type is an integer or a `Bool`, and owns
no allocation (`accumulated_plain`). #2186 uses these to prove what the members
of a derived site leave in the cells they accumulate.
-/

@[expose] public section


namespace Kernel

namespace Accumulate

theorem val_type {t it : IntTy} {a z : Int} (h : t.val a = it.val z) : t = it := by
  have h : Owned.int t.bits t.signed a = .int it.bits it.signed z := h
  injection h with bits signed _
  have self := IntTy.ofShape?_self t
  rw [bits, signed, IntTy.ofShape?_self it] at self
  exact (Option.some.inj self).symm

theorem int2Total_operands {o o' : Op} {v : IntTy → Int → Int → Int} {fs : FactCtx → List ResultFact}
    {ident : IntTy → Option Int} {inv : Inventory} (it : IntTy) (x y w : Owned)
    (h : (int2Total o v fs ident).eval o' [] [x, y] = some w) :
    HasType inv it.ty x ↔ HasType inv it.ty y := by
  cases d : int2? [x, y] with
  | none =>
    have none_ : (int2Total o v fs ident).decode o' [] [x, y] = none := d
    unfold ScalarRow.eval at h
    rw [none_] at h
    cases h
  | some p =>
    obtain ⟨t', a, b⟩ := p
    obtain ⟨same, ha, hb⟩ := int2?_some d
    cases same
    have key : ∀ a b, t'.mem b = true → HasType inv it.ty (t'.val a) → HasType inv it.ty (t'.val b) := by
      intro a b hb h
      obtain ⟨z, eq, _⟩ := hasType_int_iff.mp h
      obtain rfl := val_type eq
      exact hasType_int_iff.mpr ⟨b, rfl, hb⟩
    exact ⟨key a b hb, key b a ha⟩

theorem boolOf_some {x : Owned} {p : Bool} (h : boolOf? x = some p) : x = Owned.bool p := by
  unfold boolOf? at h
  split at h
  · cases h
    rfl
  · cases h
    rfl
  · cases h

theorem bool2_operands {o : Op} (own : List (String × Decl)) (x y w : Owned)
    (h : rowBool2.eval o [] [x, y] = some w) :
    HasType (Inventory.of own) Ty.bool x ↔ HasType (Inventory.of own) Ty.bool y := by
  cases a : boolOf? x with
  | none => simp [ScalarRow.eval, rowBool2, a] at h
  | some p =>
    cases b : boolOf? y with
    | none => simp [ScalarRow.eval, rowBool2, a, b] at h
    | some q =>
      rw [boolOf_some a, boolOf_some b]
      exact ⟨fun _ => hasType_bool own q, fun _ => hasType_bool own p⟩

/-- A row that gives a family is its spelling's one row, at an integer type or at
`Bool`, and produces no handle even on operands outside that type. -/
theorem identityRowValues {own : List (String × Decl)} {o : Op} {t : Ty} {fam : Family}
    (h : Family.ofRow (Inventory.of own) o t = some fam) :
    ∃ row, Op.rows o = [row] ∧ ((∃ it : IntTy, t = it.ty) ∨ t = Ty.bool) ∧
      (∀ d, (row.value o d).handles = []) ∧
      ∀ x y w, row.eval o [] [x, y] = some w →
        (HasType (Inventory.of own) t x ↔ HasType (Inventory.of own) t y) := by
  unfold Family.ofRow at h
  cases hs : o.select? (Inventory.of own) [] [] [t, t] with
  | none => rw [hs] at h; simp at h
  | some p =>
    obtain ⟨row, rt⟩ := p
    rw [hs] at h
    have hid : (row.identity o t).isSome = true := by
      cases hi : row.identity o t with
      | none => simp [hi] at h
      | some _ => rfl
    obtain ⟨hmem, hops, _⟩ := Op.select?_some hs
    refine ⟨row, ?_⟩
    clear h hs
    simp only [scalarRows, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    all_goals first
      | exact (Bool.false_ne_true hid).elim
      | (obtain ⟨it, rfl, _⟩ := int2Total_identity_isSome hid
         obtain rfl := int2Total_ops hops
         exact ⟨rfl, .inl ⟨it, rfl⟩, fun _ => rfl, int2Total_operands it⟩)
      | (obtain rfl := eq_bool_of_beq (rowBool2_identity_isSome hid)
         simp [rowBool2] at hops
         rcases hops with rfl | rfl | rfl
         all_goals exact ⟨rfl, .inr rfl, fun _ => rfl, bool2_operands own⟩)

/-- A row that gives a family is its spelling's one row, at an integer type or at
`Bool`, and has a value only where both operands are of the type or neither is. -/
theorem identityRow {own : List (String × Decl)} {o : Op} {t : Ty} {fam : Family}
    (h : Family.ofRow (Inventory.of own) o t = some fam) :
    ∃ row, Op.rows o = [row] ∧ ((∃ it : IntTy, t = it.ty) ∨ t = Ty.bool) ∧
      ∀ x y w, row.eval o [] [x, y] = some w →
        (HasType (Inventory.of own) t x ↔ HasType (Inventory.of own) t y) := by
  obtain ⟨row, rows, ty, _, both⟩ := identityRowValues h
  exact ⟨row, rows, ty, both⟩

/-- The combination of a family is its row's value. -/
theorem ofRow_comb {inv : Inventory} {o : Op} {t : Ty} {row : ScalarRow} {fam : Family} (rows : Op.rows o = [row])
    (h : Family.ofRow inv o t = some fam) : ∃ e, fam = .op e (rowComb row o) := by
  unfold Family.ofRow at h
  cases sel : o.select? inv [] [] [t, t] with
  | none =>
    rw [sel] at h
    cases h
  | some p =>
    obtain ⟨row', rt⟩ := p
    have one : row' = row := by
      unfold Op.select? at sel
      obtain ⟨x, mem, made⟩ := List.exists_of_findSome?_eq_some sel
      rw [rows] at mem
      obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp made
      cases same
      exact List.mem_singleton.mp mem
    subst one
    rw [sel] at h
    dsimp only at h
    split at h
    · obtain ⟨e, _, same⟩ := Option.map_eq_some_iff.mp h
      exact ⟨e, same.symm⟩
    · cases h

/-- What an accumulation takes of a row that gives a family. -/
theorem accumulating_apply {own : List (String × Decl)} {o : Op} {t : Ty} {fam : Family}
    (h : Family.ofRow (Inventory.of own) o t = some fam) :
    ∃ e comb, fam = .op e comb ∧ (AccRow.mk comb e).Lawful (HasType (Inventory.of own) t) ∧
      (∀ x y, HasType (Inventory.of own) t x → HasType (Inventory.of own) t y →
        o.apply [] [x, y] = some (comb x y)) ∧
      ∀ x y w, o.apply [] [x, y] = some w →
        (HasType (Inventory.of own) t x ↔ HasType (Inventory.of own) t y) := by
  obtain ⟨row, rows, _, both⟩ := identityRow h
  obtain ⟨e, comb, fam', typed, laws⟩ := accumulationIdentityLaws own o t fam h
  obtain rfl : fam = .op e comb := Option.some.inj (h.symm.trans fam')
  obtain ⟨e', same⟩ := ofRow_comb rows h
  obtain rfl : comb = rowComb row o := by
    injection same
  refine ⟨e, rowComb row o, rfl, ⟨typed, fun a b ha hb => (laws a b a ha hb ha).2.1,
    fun a b c ha hb hc => (laws a b c ha hb hc).2.2.2.2.2, fun a b ha hb => (laws a b a ha hb ha).2.2.2.2.1,
    fun a ha => (laws a a a ha ha ha).2.2.1⟩, ?_, ?_⟩
  · intro x y hx hy
    obtain ⟨w, value⟩ := Option.isSome_iff_exists.mp (laws x y x hx hy hx).1
    have direct := value
    rw [Op.apply_single rows] at direct
    rw [value]
    unfold rowComb
    rw [direct]
    rfl
  · intro x y w value
    rw [Op.apply_single rows] at value
    exact both x y w value

/-- A value of a type a row has an accumulation identity at owns no
allocation. -/
theorem accumulated_plain {own : List (String × Decl)} {o : Op} {t : Ty} {fam : Family}
    (h : Family.ofRow (Inventory.of own) o t = some fam) {v : Owned} (typed : HasType (Inventory.of own) t v) :
    v.allocations = 0 := by
  obtain ⟨_, _, ⟨it, rfl⟩ | rfl, _⟩ := identityRow h
  · obtain ⟨z, rfl, _⟩ := hasType_int_iff.mp typed
    simp [IntTy.val, Owned.allocations]
  · obtain ⟨b, rfl⟩ := bool_of_hasType typed rfl
    cases b <;> simp [Owned.bool, Owned.allocations, Parts.allocations]

end Accumulate

/-- What the operation table gives at a row of a spelling, with no type
argument. -/
theorem tableOperation_ok {row : String} {o : Op} (spelled : OpFamily.ofSpelling? row = some (.op o))
    {vs : List Owned} {v : Owned} : tableOperation row [] vs = .ok v ↔ o.apply [] vs = some v := by
  have none_ : ([] : List String).mapM numTyNamed? = some [] := rfl
  unfold tableOperation
  rw [spelled]
  dsimp only
  rw [none_]
  dsimp only
  cases o.apply [] vs with
  | some w => simp
  | none =>
    cases o.domainAt [] vs with
    | none => simp
    | some b => cases b <;> simp

end Kernel
