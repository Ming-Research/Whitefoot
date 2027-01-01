module

public import Whitefoot.Calls

/-!
# Sources of positions in a substituted cover

The ordinal used to select an argument also names its captured length.
The chosen path alone cannot identify that length [REF-4, EFF-5].
-/

@[expose] public section


namespace Kernel

variable {T K : Type} [TypeSys T] {b : Boundary T K} {args : List CallArg}
  {chosen : List (String × CodePath)} {x : String} {i : Nat}

theorem Boundary.capturedLength_at
    (found : b.params.findIdx? (·.name == x) = some i)
    (range : ∀ p, b.params[i]? = some p → p.capturesLength = true) :
    b.capturedLength x = some (.measure (.name s!"argument {i}") "len") := by
  obtain ⟨lt, name, first⟩ := List.findIdx?_eq_some_iff_getElem.mp found
  have captures := range _ (List.getElem?_eq_getElem lt)
  have index : b.params.findIdx? (fun p => p.name == x && p.capturesLength) = some i := by
    refine List.findIdx?_eq_some_iff_getElem.mpr ⟨lt, ?_, ?_⟩
    · exact Bool.and_eq_true_iff.mpr ⟨name, captures⟩
    · intro j earlier both
      exact first j earlier (Bool.and_eq_true_iff.mp both).1
  unfold Boundary.capturedLength
  rw [index]
  rfl

/-- A range length in an ordinary clause and in a carried invariant uses
the same saved operand, even when another operand chose the same path. -/
theorem range_positions_at (args : List CallArg) (chosen : List (String × CodePath)) (p : CodePath)
    (found : b.params.findIdx? (·.name == x) = some i)
    (range : ∀ param, b.params[i]? = some param → param.capturesLength = true) :
    let len := Term.measure (.deref (.name x)) "len"
    let saved := Term.measure (.name s!"argument {i}") "len"
    positionAtCall false b args chosen len = saved ∧
      typePositionAtCall false b ((x, p) :: chosen) len = saved := by
  have h := Boundary.capturedLength_at found range
  have same : (Term.deref (.name x) == .deref (.name x)) = true := by
    change (x == x) = true
    exact beq_self_eq_true _
  simp [positionAtCall, typePositionAtCall, Term.atCall, Term.atReferent, Term.referent?, same, h]

/-- A by-value name in a cover denotes the argument's value name at the
call, independently of names later assigned in the callee. -/
theorem value_position_at {move : Bool} {place : Option CodePath} {offsets : List CodePath}
    {v : String} (found : b.params.findIdx? (·.name == x) = some i)
    (actual : args[i]? = some (.byValue move place offsets v)) (absent : chosen.lookup x = none) :
    positionAtCall false b args chosen (.name x) = .name v := by
  simp [positionAtCall, Term.atCall, absent, substName, found, actual]

end Kernel
