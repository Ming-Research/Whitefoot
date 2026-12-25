import Whitefoot.CallProof.Graph
import Whitefoot.Realize

/-!
# A covered match has an arm for every value of its scrutinee's type (ERR-2)

An enum's values are its variants, each of which the check finds among the
labels. An integer type's are the integers of its range: the check finds as
many distinct labels in the range as it has integers, so each is one of them.
-/

namespace Kernel
namespace CallProof

theorem repeat_nodup : ∀ {ls : List Label}, firstRepeat ls = none → ls.Nodup
  | [], _ => .nil
  | l :: rest, h => by
    unfold firstRepeat at h
    split at h
    · cases h
    · rename_i fresh
      rw [List.nodup_cons]
      exact ⟨by simpa using fresh, repeat_nodup h⟩

/-- The integers labels name, distinct where the labels are. -/
theorem named_ints {g : Label → Option Int} {lo hi : Int}
    (names : ∀ l k, g l = some k → l = .int k ∧ lo ≤ k ∧ k ≤ hi) : ∀ {ls : List Label}, ls.Nodup →
      (ls.filterMap g).Nodup ∧ ∀ k ∈ ls.filterMap g, Label.int k ∈ ls ∧ lo ≤ k ∧ k ≤ hi
  | [], _ => ⟨.nil, fun _ h => by cases h⟩
  | l :: ls, nd => by
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp nd
    obtain ⟨tail, mem⟩ := named_ints names nd
    cases e : g l with
    | none =>
      rw [List.filterMap_cons_none e]
      exact ⟨tail, fun k h => ⟨List.mem_cons_of_mem _ (mem k h).1, (mem k h).2⟩⟩
    | some i =>
      obtain ⟨rfl, bounds⟩ := names l i e
      rw [List.filterMap_cons_some e]
      refine ⟨List.nodup_cons.mpr ⟨fun h => fresh (mem i h).1, tail⟩, fun k h => ?_⟩
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨List.mem_cons_self, bounds⟩
      · exact ⟨List.mem_cons_of_mem _ (mem k h).1, (mem k h).2⟩

/-- Distinct integers of a range, as many as it has, are all of them. -/
theorem ints_all {is : List Int} {lo hi i : Int} (nd : is.Nodup) (range : ∀ k ∈ is, lo ≤ k ∧ k ≤ hi)
    (count : (is.length : Int) = hi - lo + 1) (low : lo ≤ i) (high : i ≤ hi) : i ∈ is := by
  refine Classical.byContradiction fun out => ?_
  have all : ∀ k ∈ i :: is, lo ≤ k ∧ k ≤ hi := by
    intro k h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨low, high⟩
    · exact range k h
  have nd' : (i :: is).Nodup := List.nodup_cons.mpr ⟨out, nd⟩
  have mapped : ((i :: is).map fun k => (k - lo).toNat).Nodup := by
    refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ nd')
    intro a b ha hb ne e
    have := all a ha
    have := all b hb
    omega
  have short := length_le_of_below (hi - lo + 1).toNat _ mapped (by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
    have := all k hk
    omega)
  rw [List.length_map, List.length_cons] at short
  omega

/-- Distinct labels that name as many integers of a range as it has name
each. -/
theorem named_all {g : Label → Option Int} {lo hi i : Int} {ls : List Label}
    (names : ∀ l k, g l = some k → l = .int k ∧ lo ≤ k ∧ k ≤ hi) (nd : ls.Nodup)
    (count : ((ls.filterMap g).length : Int) = hi - lo + 1) (low : lo ≤ i) (high : i ≤ hi) : Label.int i ∈ ls := by
  obtain ⟨distinct, named⟩ := named_ints names nd
  exact (named i (ints_all distinct (fun k h => (named k h).2) count low high)).1

variable {T P : Type} [TypeSys T] {r : Realization T P}

/-- An arm that holds a label selects what the label names. -/
theorem arm_selects {variant : Option String} {int : Option Int} {arms : List (List Label)} {l : Label}
    (mem : l ∈ arms.flatten) (h : l.selects variant int = true) : armSelects variant int arms false = true := by
  obtain ⟨ls, hls, hl⟩ := List.mem_flatten.mp mem
  unfold armSelects
  rw [Bool.or_false, List.any_eq_true]
  exact ⟨ls, hls, List.any_eq_true.mpr ⟨l, hl, h⟩⟩

/-- ERR-2: some arm of a match that passes the coverage judgment selects
each value of its scrutinee's type. -/
theorem arms_cover {t : T} {arms : List (List Label)} {hasElse : Bool} {v : Owned} (exact_ : TypeValuesExact r)
    (ok : err2Check t arms hasElse = none) (value : TypeSys.values t v) :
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
          refine named_all (lo := lo) (hi := hi) ?_ (repeat_nodup once) count low high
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
