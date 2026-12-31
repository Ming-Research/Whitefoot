module

public import Whitefoot.OpProof.Common

/-!
# Domain failures of the operation table [OP-17]
-/

@[expose] public section


namespace Kernel

/-- All other errors add fewer characters to the same spelling, even
when the spelling itself starts with the words of a Domain error. -/
private theorem shorter (sp left right : String)
    (h : left.length + right.length <
      "the domain of ".length + "'s row does not hold at its operands".length) :
    left ++ sp ++ right ≠ domainFailureText sp := by
  intro eq
  change left ++ sp ++ right = "the domain of " ++ sp ++ "'s row does not hold at its operands" at eq
  have len := congrArg String.length eq
  simp only [String.length_append] at len
  omega

theorem tableDomainFailure : TableDomainFailure := by
  intro sp targs vs
  constructor
  · intro h
    unfold tableOperation at h
    split at h
    · rename_i o ho
      split at h
      · exact False.elim (shorter sp "a type argument of " " that is no numeric type"
          (by decide) (Except.error.inj h))
      · rename_i ts ht
        split at h
        · contradiction
        · exact ⟨o, ts, ho, ht, by assumption, by assumption⟩
        · exact False.elim (shorter sp "no row of " " takes these operands"
            (by decide) (Except.error.inj h))
    · have ne := shorter sp "" " is called through its record" (by decide)
      simp only [String.empty_append] at ne
      exact False.elim (ne (Except.error.inj h))
    · have ne := shorter sp "" " names no row of the operation table" (by decide)
      simp only [String.empty_append] at ne
      exact False.elim (ne (Except.error.inj h))
  · rintro ⟨o, ts, ho, ht, ha, hd⟩
    simp [tableOperation, ho, ht, ha, hd]

/-- For division the failed Domain selects two in-range integers of
the same type, and every such pair outside the Domain gives the error. -/
theorem divisionDomainFailure (vs : List Owned) :
    tableOperation "/" [] vs = .error (domainFailureText "/") ↔
      ∃ (t : IntTy) (a b : Int), vs = [t.val a, t.val b] ∧
        t.mem a = true ∧ t.mem b = true ∧ divDomain t a b = false := by
  have div : OpFamily.ofSpelling? "/" = some (.op .div) := resolutionUnique (.op .div)
  rw [tableDomainFailure]
  constructor
  · rintro ⟨o, ts, ho, _, _, hd⟩
    rw [div] at ho
    cases ho
    rw [Op.domainAt_single rows_div] at hd
    change (int2? vs).map (fun d => divDomain d.1 d.2.1 d.2.2) = some false at hd
    cases h : int2? vs with
    | none => simp [h] at hd
    | some d =>
      obtain ⟨t, a, b⟩ := d
      obtain ⟨eq, ha, hb⟩ := int2?_some h
      exact ⟨t, a, b, eq, ha, hb, by simpa [h] using hd⟩
  · rintro ⟨t, a, b, rfl, ha, hb, hd⟩
    have dec : int2? [t.val a, t.val b] = some (t, a, b) := by
      simp [IntTy.val, int2?, IntTy.ofShape?_self, ha, hb]
    refine ⟨.div, [], div, rfl, ?_, ?_⟩
    · rw [Op.apply_single rows_div]
      simp [ScalarRow.eval, rowDiv, dec, exactDomain, hd]
    · rw [Op.domainAt_single rows_div]
      simp [ScalarRow.domainAt, rowDiv, dec, exactDomain, hd]

theorem divDomain_failure_iff (t : IntTy) (a b : Int) :
    divDomain t a b = false ↔ b = 0 ∨ t.signed = true ∧ a = t.lo ∧ b = -1 := by
  by_cases zero : b = 0 <;> simp [divDomain, zero, and_assoc]

theorem divDomain_unsigned {t : IntTy} (h : t.signed = false) (a b : Int) :
    divDomain t a b = false ↔ b = 0 := by
  simp [divDomain_failure_iff, h]

/-- A signed quotient can be outside the Domain even with a nonzero divisor. -/
theorem signedMin_domainFails :
    tableOperation "/" [] [.int 64 true (-(2 ^ 63)), .int 64 true (-1)] =
      .error (domainFailureText "/") := by
  rfl

theorem not_onlyZeroForSigned :
    ¬ ∀ a b : Int, tableOperation "/" [] [.int 64 true a, .int 64 true b] =
        .error (domainFailureText "/") → b = 0 := by
  intro h
  exact (by decide : (-1 : Int) ≠ 0) (h _ _ signedMin_domainFails)

end Kernel
