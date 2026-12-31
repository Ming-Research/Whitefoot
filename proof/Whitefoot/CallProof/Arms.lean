module

public import Whitefoot.CallProof.MatchArms

/-!
# A covered match has an arm for every value of its scrutinee's type (ERR-2)

An enum's values are its variants, each of which the check finds among the
labels. An integer type's are the integers of its range: the check finds as
many distinct labels in the range as it has integers, so each is one of them
(`MatchArms.full`). `matchSelectsExactlyOne` says more, that one arm alone
selects, and for that takes that the labels are of the type's kind; that some
arm selects needs no such premise.
-/

@[expose] public section


namespace Kernel
namespace CallProof

/-- Distinct labels that name as many integers of a range as it has name
each. -/
theorem named_all {g : Label → Option Int} {lo hi i : Int} {ls : List Label}
    (names : ∀ l k, g l = some k → l = .int k ∧ lo ≤ k ∧ k ≤ hi) (nd : ls.Nodup)
    (count : ((ls.filterMap g).length : Int) = hi - lo + 1) (low : lo ≤ i) (high : i ≤ hi) : Label.int i ∈ ls := by
  have distinct := MatchArms.filterMap_nodup
    (fun a b k ha hb => (names a k ha).1.trans (names b k hb).1.symm) nd
  have range : ∀ k ∈ ls.filterMap g, lo ≤ k ∧ k ≤ hi := by
    intro k hk
    obtain ⟨l, _, e⟩ := List.mem_filterMap.mp hk
    exact (names l k e).2
  obtain ⟨l, mem, e⟩ := List.mem_filterMap.mp (MatchArms.full distinct range count low high)
  obtain ⟨rfl, _⟩ := names l i e
  exact mem

variable {T P : Type} [DecidableEq T] [TypeSys T] {tc : TypeCells T} {r : Realization T P}

/-- An arm that holds a label selects what the label names. -/
theorem arm_selects {variant : Option String} {int : Option Int} {arms : List (List Label)} {l : Label}
    (mem : l ∈ arms.flatten) (h : l.selects variant int = true) : armSelects variant int arms false = true := by
  obtain ⟨ls, hls, hl⟩ := List.mem_flatten.mp mem
  unfold armSelects
  rw [Bool.or_false, List.any_eq_true]
  exact ⟨ls, hls, List.any_eq_true.mpr ⟨l, hl, h⟩⟩

-- spec ERR-2 587a2adbc729761c
/-- ERR-2: some arm of a match that passes the coverage judgment selects
each value of its scrutinee's type. -/
theorem arms_cover {t : T} {arms : List (List Label)} {hasElse : Bool} {v : Owned} (exact_ : TypeValuesExact tc r)
    (ok : err2Check t arms hasElse = none) (value : fitsTy tc t v = true) :
    armSelects (r.variantOf t v) v.intValue arms hasElse = true := by
  cases hasElse with
  | true =>
    unfold armSelects
    exact Bool.or_true _
  | false =>
    obtain ⟨ints, variants, _⟩ := exact_ t v value
    unfold err2Check at ok
    dsimp only at ok
    split at ok
    · cases ok
    · rename_i once
      split at ok
      · rename_i vs known
        obtain ⟨n, is, mem⟩ := variants vs known
        have none_ : (vs.filter fun v => !arms.flatten.contains (Label.variant v)).isEmpty = true := by
          cases e : (vs.filter fun v => !arms.flatten.contains (Label.variant v)).isEmpty with
          | true => rfl
          | false =>
            rw [e] at ok
            cases ok
        have found : Label.variant n ∈ arms.flatten := by
          have all := List.filter_eq_nil_iff.mp (List.isEmpty_iff.mp none_) n mem
          simpa using all
        rw [is]
        exact arm_selects found (by simp [Label.selects])
      · rename_i lo hi _ range
        obtain ⟨i, is, low, high⟩ := ints lo hi range
        rw [is]
        simp only [Bool.false_eq_true, ↓reduceIte] at ok
        split at ok
        · rename_i count
          have count := beq_iff_eq.mp count
          refine arm_selects (l := .int i) ?_ (by cases r.variantOf t v <;> simp [Label.selects])
          refine named_all (lo := lo) (hi := hi) ?_ (MatchArms.distinct once) count low high
          intro l k e
          split at e
          · split at e
            · rename_i bounds
              cases e
              simpa using bounds
            · cases e
          · cases e
        · cases ok
      · cases ok

end CallProof
end Kernel
