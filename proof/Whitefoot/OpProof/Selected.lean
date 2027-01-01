module

public import Whitefoot.OpProof.FactsOther
public import Whitefoot.OpProof.JudgedDomain

/-!
# The row a family applies is the one its types select [OP-17]

A family's table entry has one row, but for the conversions, whose written pair of
types selects one of several. The operand values select a row by the same pair
(`Op.apply`). So where the family gives a value at some operands, the row its types
select gives it (`apply_selected`), and so does the operation table
(`table_family`).
-/

@[expose] public section


namespace Kernel

private theorem one_row {o : Op} (conv : o ≠ .cvt) (cast : o ≠ .reinterpret) : o.rows.length = 1 := by
  cases o <;> first
    | rfl
    | exact absurd rfl conv
    | exact absurd rfl cast

private theorem cvtRow_class {k : ConvClass} {fs : FactCtx → List ResultFact} {rte : FactCtx → DomRoute}
    {o : Op} {targs : List Ty} {vs : List Owned} (h : ((cvtRow k fs rte).decode o targs vs).isSome = true) :
    ∃ s d : NumTy, targs = [s.ty, d.ty] ∧ convClass s d = k := by
  obtain ⟨⟨s, d, a⟩, h⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨read, is⟩ := FactsOther.cvtRow_decode h
  exact ⟨s, d, (decodeConv_operand read).1, is⟩

private theorem ints_apart {targs : List Ty} {s d : IntTy} {s' d' : NumTy} (ints : intPair? targs = some (s, d))
    (nums : numPair? targs = some (s', d')) : reinterpretFloatPair s' d' = false := by
  rcases targs with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
  · cases ints
  · cases ints
  · unfold intPair? at ints
    unfold numPair? at nums
    dsimp only at ints nums
    cases first : NumTy.ofTy? a with
    | none =>
      rw [first] at ints
      cases ints
    | some x =>
      cases second : NumTy.ofTy? b with
      | none =>
        rw [first, second] at ints
        cases x <;> cases ints
      | some y =>
        rw [first, second] at ints nums
        cases x <;> cases y <;> first
          | (cases nums; rfl)
          | cases ints
  · cases ints

private theorem int_cast {inv : Inventory} {ctx : List Bound} {o : Op} {targs tys : List Ty} {rt : Ty}
    (h : rowReinterpretInt.admits inv ctx o targs tys = some rt) : ∃ s d, intPair? targs = some (s, d) := by
  cases pair : intPair? targs with
  | some p => exact ⟨p.1, p.2, rfl⟩
  | none =>
    have h : (match intPair? targs, tys with
      | some (s, d), [t] => if reinterpretIntPair s d && t == s.ty then some d.ty else none
      | _, _ => none) = some rt := h
    rw [pair] at h
    cases h

private theorem float_cast {inv : Inventory} {ctx : List Bound} {o : Op} {targs tys : List Ty} {rt : Ty}
    (h : rowReinterpretFloat.admits inv ctx o targs tys = some rt) :
    ∃ s d, numPair? targs = some (s, d) ∧ reinterpretFloatPair s d = true := by
  have h : (match numPair? targs, tys with
    | some (s, d), [t] => if reinterpretFloatPair s d && t == s.ty then some d.ty else none
    | _, _ => none) = some rt := h
  cases pair : numPair? targs with
  | none =>
    rw [pair] at h
    cases h
  | some p =>
    obtain ⟨s, d⟩ := p
    refine ⟨s, d, rfl, ?_⟩
    rw [pair] at h
    rcases tys with _ | ⟨t, _ | ⟨_, _⟩⟩
    · cases h
    · dsimp only at h
      split at h
      · next both => exact (Bool.and_eq_true_iff.mp both).1
      · cases h
    · cases h

/-- **The row that gives a family's value is the one its types select.** -/
theorem apply_selected {inv : Inventory} {ctx : List Bound} {o : Op} {targs tys : List Ty} {row : ScalarRow} {rt : Ty}
    {ws : List Owned} {z : Owned} (selected : o.select? inv ctx targs tys = some (row, rt))
    (applied : o.apply targs ws = some z) : row.eval o targs ws = some z := by
  unfold Op.apply at applied
  split at applied
  · next other found =>
    suffices row = other by
      rw [this]
      exact applied
    have there := List.mem_of_find?_eq_some found
    have decoded : (other.decode o targs ws).isSome = true := List.find?_some found
    have here : row ∈ o.rows := by
      obtain ⟨inside, has, _⟩ := Op.select?_some selected
      exact List.mem_filter.mpr ⟨inside, has⟩
    by_cases conv : o = .cvt
    · subst conv
      rw [rows_cvt] at there
      simp only [List.mem_cons, List.not_mem_nil, or_false] at there
      rcases there with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (obtain ⟨s, d, pair, is⟩ := cvtRow_class decoded
         rcases select_cvt pair selected with ⟨rfl, at_⟩ | ⟨rfl, at_⟩ | ⟨rfl, at_⟩ | ⟨rfl, at_⟩ | ⟨rfl, at_⟩ |
           ⟨rfl, at_⟩ <;> first
           | rfl
           | exact absurd (is.symm.trans at_) (by intro no; cases no))
    by_cases cast : o = .reinterpret
    · subst cast
      obtain ⟨_, _, admitted⟩ := Op.select?_some selected
      have rows : Op.rows .reinterpret = [rowReinterpretInt, rowReinterpretFloat] := rfl
      rw [rows] at there here
      simp only [List.mem_cons, List.not_mem_nil, or_false] at there here
      obtain ⟨x, decoded⟩ := Option.isSome_iff_exists.mp decoded
      rcases there with rfl | rfl <;> rcases here with rfl | rfl
      · rfl
      · obtain ⟨s, d, pair, float⟩ := float_cast admitted
        obtain ⟨a, b, c⟩ := x
        rw [ints_apart (rowReinterpretInt_decode decoded).1 pair] at float
        cases float
      · obtain ⟨s, d, pair⟩ := int_cast admitted
        obtain ⟨a, b, c⟩ := x
        obtain ⟨nums, float, _⟩ := Values.reinterpretFloat_decode decoded
        rw [ints_apart pair nums] at float
        cases float
      · rfl
    · obtain ⟨only, is⟩ := List.length_eq_one_iff.mp (one_row conv cast)
      rw [is, List.mem_singleton] at there here
      rw [there, here]
  · cases applied

/-- Where the operation table gives a value, the family it names gives it. -/
theorem table_family {row : String} {targs : List String} {ws : List Owned} {z : Owned} {o : Op} {ts : List Ty}
    (h : (tableOperation row targs ws).toOption = some z) (spelled : OpFamily.ofSpelling? row = some (.op o))
    (types : targs.mapM numTyNamed? = some ts) : o.apply ts ws = some z := by
  unfold tableOperation at h
  rw [spelled] at h
  dsimp only at h
  rw [types] at h
  dsimp only at h
  cases applied : o.apply ts ws with
  | some v =>
    rw [applied] at h
    exact h
  | none =>
    rw [applied] at h
    cases inside : o.domainAt ts ws with
    | none =>
      rw [inside] at h
      cases h
    | some b =>
      rw [inside] at h
      cases b <;> cases h

end Kernel
