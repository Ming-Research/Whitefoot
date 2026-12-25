import Whitefoot.SyntaxProof.Shared
import Whitefoot.SyntaxProof.GrammarDataKernel

/-!
# The proof that the embedded grammar data is the model's

Proves `GrammarDataLiteral`: the lowered rules, the nonterminals' names, which
of them are productions, the start productions, the number of lookahead
symbols and the overlap masks are the literals of `SyntaxProof/Embedded.lean`.

The kernel reads names at the embedded indices. To go back from names to
indices, first show the model numbers the two tables in just that order,
then use the fact that looking up an entry of a table without repetitions
recovers its index. No other piece's statement is needed.
-/

namespace Kernel

namespace GrammarData

variable {α : Type}

/-! ## Tables in order of first occurrence -/

theorem readRange (xs : List α) (d : α) :
    (List.range xs.length).map (fun i => xs.getD i d) = xs := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  rw [List.getElem_map, List.getElem_range]
  exact (List.getElem_eq_getD (h := hi) d).symm

theorem increasing_pairwise : ∀ xs : List String,
    increasing xs = true → xs.Pairwise (fun x y => nameBytes x < nameBytes y)
  | [], _ => .nil
  | [x], _ => .cons (by simp) .nil
  | x :: y :: ys, h => by
    simp only [increasing, Bool.and_eq_true, decide_eq_true_eq] at h
    have tail := increasing_pairwise (y :: ys) h.2
    refine .cons (fun z hz => ?_) tail
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact Std.lt_trans h.1 ((List.pairwise_cons.mp tail).1 z hz)

/-- Distinct indices in range already exhaust the range if the lengths
agree. A missing index would give a longer list with no duplicates. -/
theorem coversRange {ids : List Nat} {n : Nat} (nd : ids.Nodup) (len : ids.length = n)
    (bound : (ids.all fun i => decide (i < n)) = true) : ids.Perm (List.range n) := by
  have sub : ids ⊆ List.range n :=
    fun {i} hi => List.mem_range.mpr (of_decide_eq_true (List.all_eq_true.mp bound i hi))
  apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
  intro i
  refine ⟨fun hi => sub hi, fun hi => ?_⟩
  apply Classical.byContradiction
  intro absent
  have extra : (i :: ids).Nodup := List.nodup_cons.mpr ⟨absent, nd⟩
  have longer := extra.length_le_of_subset (List.cons_subset.mpr ⟨hi, sub⟩)
  rw [List.length_cons, len, List.length_range] at longer
  exact Nat.not_succ_le_self _ longer

theorem namesDistinct : namesLit.Nodup := by
  obtain ⟨len, bound, sorted⟩ := namesSorted
  have unique : (byName.map fun i => namesLit.getD i default).Nodup :=
    (increasing_pairwise _ sorted).imp (fun h eq => Std.ne_of_lt h (congrArg nameBytes eq))
  have nd : byName.Nodup := List.Pairwise.of_map (S := (· ≠ ·))
    (fun i => namesLit.getD i default)
    (fun _ _ ne eq => ne (congrArg (fun i => namesLit.getD i default) eq)) unique
  have perm := coversRange nd len bound
  have p := perm.map (fun i => namesLit.getD i default)
  rw [readRange] at p
  exact p.nodup unique

variable [BEq α] [LawfulBEq α]

/-- On in-range indices of a table with no duplicates, reading the entries
preserves exactly the comparisons used to erase later occurrences. -/
theorem eraseReads (xs : List α) (d : α) (nd : xs.Nodup) :
    ∀ (n : Nat) (ids : List Nat), ids.length ≤ n → (∀ i ∈ ids, i < xs.length) →
      (ids.map fun i => xs.getD i d).eraseDups = ids.eraseDups.map (fun i => xs.getD i d)
  | _, [], _, _ => rfl
  | 0, _ :: _, h, _ => by simp at h
  | n + 1, i :: ids, h, bounds => by
    have hi := bounds i (List.mem_cons_self ..)
    have tail : ∀ j ∈ ids, j < xs.length :=
      fun j hj => bounds j (List.mem_cons_of_mem _ hj)
    rw [List.map_cons, List.eraseDups_cons, List.eraseDups_cons, List.map_cons,
      List.filter_map]
    have keep : ids.filter ((fun v => !(v == xs.getD i d)) ∘ (fun j => xs.getD j d)) =
        ids.filter (fun j => !(j == i)) := by
      apply List.filter_congr
      intro j hj
      have eq : (xs.getD j d == xs.getD i d) = (j == i) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
        exact nd.getD_inj (tail j hj) hi
      rw [Function.comp_apply, eq]
    rw [keep]
    exact congrArg (List.cons _) (eraseReads xs d nd n _
      (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ h))
      (fun j hj => tail j (List.mem_filter.mp hj).1))

theorem firstOccurrences (xs : List α) (d : α) (nd : xs.Nodup) (ids : List Nat)
    (order : ids.eraseDups = List.range xs.length) :
    (ids.map fun i => xs.getD i d).eraseDups = xs := by
  have bounds : ∀ i ∈ ids, i < xs.length := by
    intro i hi
    rw [← List.mem_range, ← order, List.mem_eraseDups]
    exact hi
  rw [eraseReads xs d nd ids.length ids (Nat.le_refl _) bounds, order, readRange]

theorem bnf_eq : bnf = rulesLit.map readRule := by
  apply (List.map_inj_right (f := fields) ?_).mp ruleFields
  intro x y
  cases x; cases y; simp [fields]

theorem names_eq : ntNames = namesLit := by
  have h := firstOccurrences namesLit default namesDistinct _ nameOrder
  rw [List.map_map] at h
  unfold ntNames
  rw [bnf_eq, List.map_map]
  exact h

theorem terms_eq : grammarTerms = termsLit := by
  unfold grammarTerms
  rw [bnf_eq]
  refine Eq.trans (congrArg List.eraseDups ?_)
    (firstOccurrences termsLit default termsDistinct _ termOrder)
  rw [List.flatMap_map, termNumbers, List.map_flatMap]
  apply congrArg (fun f : (Nat × List ISym) → List Terminal => rulesLit.flatMap f)
  funext r
  simp only [readRule, List.filterMap_map, List.map_filterMap]
  apply congrArg (fun f : ISym → Option Terminal => r.2.filterMap f)
  funext x
  cases x <;> rfl

/-! ## Recovering the indices -/

theorem index_read (d : α) : ∀ (xs : List α), xs.Nodup → ∀ i, i < xs.length →
    listIndex (xs.getD i d) xs = i
  | [], _, _, h => by simp at h
  | _ :: _, _, 0, _ => by simp [listIndex]
  | x :: xs, nd, i + 1, h => by
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp nd
    have hi : i < xs.length := Nat.lt_of_succ_lt_succ h
    have ne : xs.getD i d ≠ x := by
      rw [← List.getElem_eq_getD (h := hi) d]
      exact fun e => absent (List.mem_of_getElem e)
    rw [List.getD_cons_succ, listIndex, ite_eq_right (by simpa using ne),
      index_read d xs tail i hi]

theorem nameIndex (i : Nat) (hi : i < namesLit.length) :
    ntIndex (namesLit.getD i default) = i := by
  unfold ntIndex
  rw [names_eq]
  exact index_read _ _ namesDistinct i hi

theorem termIndex_read (i : Nat) (hi : i < termsLit.length) :
    termIndex (termsLit.getD i default) = i := by
  unfold termIndex
  rw [terms_eq]
  exact index_read _ _ termsDistinct i hi

theorem index_readRule (r : Nat × List ISym) (hr : r ∈ rulesLit) :
    indexRule (readRule r) = r := by
  have bounds := List.all_eq_true.mp ruleBounds r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at bounds
  simp only [indexRule, readRule, nameIndex _ bounds.1, List.map_map]
  refine Prod.ext rfl ?_
  change List.map _ r.2 = r.2
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  intro s hs
  have h := bounds.2 s hs
  cases s with
  | t i =>
    exact congrArg ISym.t (termIndex_read i (of_decide_eq_true h))
  | n i =>
    exact congrArg ISym.n (nameIndex i (of_decide_eq_true h))

theorem rules_eq : iRules.toList = rulesLit := by
  change bnf.map indexRule = rulesLit
  rw [bnf_eq, List.map_map]
  exact (List.map_congr_left (g := id) index_readRule).trans (List.map_id _)

/-! ## Overlap of terminal predicates -/

theorem satisfies_eq (t : Tok) (e : Terminal) :
    satisfiesWith reservedWords t e = satisfies t e := by
  cases e <;> rfl

theorem atomSat (s : String) (e : Terminal) :
    tokenSat reservedWords e (atomToken (.fixed s)) =
      match formSegment 0 (bytesOf s) with
      | .ok [tok] => satisfies tok e
      | _ => false := by
  simp only [atomToken]
  cases formSegment 0 (bytesOf s) with
  | error => rfl
  | ok ts =>
    cases ts with
    | nil => rfl
    | cons t ts =>
      cases ts with
      | cons => rfl
      | nil =>
        change satisfiesWith reservedWords ⟨t.shape, t.text, 0, 0⟩ e = satisfies t e
        rw [satisfies_eq]
        exact satisfies_of_shape_text rfl rfl e

theorem tokenAt (ts : List Terminal) (i : Nat) :
    (ts.map atomToken).getD i none = atomToken (ts.getD i default) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases ts[i]? <;> rfl

theorem overlap_eq : laOverlap =
    laOverlapWith termsArray eofIndex reservedWords (grammarTerms.map atomToken) := by
  funext i j
  unfold laOverlap laOverlapWith
  simp only [termsArray, TablesProof.getD_toArray, tokenAt]
  cases grammarTerms.getD i default <;> cases grammarTerms.getD j default <;>
    simp only [atomSat] <;> rfl

theorem size_eq : nLa = nLaLit := by
  unfold nLa
  rw [terms_eq, count_eq]

theorem masks_literal : overlapMasks.toList = overlapLit := by
  have eof : eofIndex = nLaLit - 1 := by
    rw [eofIndex, terms_eq, ← count_eq, Nat.add_sub_cancel]
  change masks nLa laOverlap = overlapLit
  rw [overlap_eq, termsArray, terms_eq, eof, size_eq, reservedWords_eq, atoms_eq, masks_eq]

end GrammarData

open GrammarData

/-- The embedded data of the lowered grammar agrees with the model. -/
theorem grammarDataLiteral : GrammarDataLiteral := by
  refine ⟨rules_eq, names_eq, ?_, ?_, size_eq, masks_literal⟩
  · rw [ntIsProduction, ntArray, Array.toList_map, names_eq]
    exact productions_eq
  · unfold ntIndex
    rw [names_eq]
    exact starts_eq

end Kernel

/-! ## Old names

These names moved to the declarations below when their repeats were merged
(#1917). They are kept only so that work begun before the merge still builds.
#1951 deletes this section. Use the new names in new proofs. -/

namespace Kernel.GrammarData
theorem arrayTerm (ts : List Terminal) (i : Nat) :
    ts.toArray.getD i default = ts.getD i default := by
  simp
end Kernel.GrammarData
