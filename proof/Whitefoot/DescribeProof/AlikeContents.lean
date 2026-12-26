import Whitefoot.StateProof.Follows
import Whitefoot.StateProof.Header.Observed

/-!
# Contents alike but at some paths (part L8, #2024)

`versionsFollow` compares the version of a reference parameter's referent with
what the store holds there by `ownedAlike`: one shape and the same values, but
at and below the paths `free` admits (`ownedAlike_iff`). A transfer can make a
new version that mixes the older one with what the store holds (`Mix`), as a
loop's header does at the places the loop writes. Where the older content
follows the store, so does the mix, with more paths free too (`follow_mix`): at
each path the mix has the node of one of the two (`mix_node`).
-/

namespace Kernel

namespace FormsProof

open StateProof StateProof.AlikeProof StateProof.FollowsProof

variable {free free' : Path → Bool}

/-! ## The node of a mix -/

theorem absent_numbers {a b : Bool} {i : Nat} (h : Sparse.absent a i = Sparse.absent b i) : a = b := by
  cases a <;> cases b <;> simp_all [Sparse.absent]

/-- An index past all that a list of paths names. -/
theorem index_past : ∀ l : List Path, ∃ n, ∀ i, n ≤ i → [i] ∉ l
  | [] => ⟨0, fun _ _ => List.not_mem_nil⟩
  | p :: l => by
    obtain ⟨n, hn⟩ := index_past l
    refine ⟨max n (p.headD 0 + 1), fun i hi mem => ?_⟩
    rcases List.mem_cons.1 mem with rfl | mem
    · simp only [List.headD_cons] at hi
      omega
    · exact hn i (by omega) mem

/-- A mix with parts of the kind of the first content's has the node of one of the
two. Two maps differ there only in what an index with no entry holds, and an
index none of the three has an entry at shows it. -/
theorem node_first {o x z : Owned} (mix : Mix o x z) (head : SameParts o z) : z.node = o.node ∨ z.node = x.node := by
  cases head with
  | agg hp t ps qs len => exact .inl (by simp only [Owned.node, len])
  | keyed m n =>
    obtain ⟨i, hi⟩ := index_past ((Owned.keyed m).nodePaths ++ (Owned.keyed n).nodePaths ++ x.nodePaths)
    have fresh := hi i (Nat.le_refl i)
    simp only [List.mem_append, not_or] at fresh
    have atm : (Owned.keyed m).at? [i] = some (Sparse.absent m.numbers i) := unlisted _ i fresh.1.1
    have atn : (Owned.keyed n).at? [i] = some (Sparse.absent n.numbers i) := unlisted _ i fresh.1.2
    by_cases first : n.numbers = m.numbers
    · exact .inl (by simp only [Owned.node, first])
    have other : x.at? [i] ≠ none := by
      intro none_
      rcases mix.step i with h | h | ⟨_, _, _, _, hb, _⟩
      · rw [atn, atm] at h
        exact first (absent_numbers (Option.some.inj h))
      · rw [atn, none_] at h
        cases h
      · rw [none_] at hb
        cases hb
    cases x with
    | keyed k =>
      have atk : (Owned.keyed k).at? [i] = some (Sparse.absent k.numbers i) := unlisted _ i fresh.2
      by_cases second : n.numbers = k.numbers
      · exact .inr (by simp only [Owned.node, second])
      · have one : m.numbers = k.numbers := by
          revert first second
          cases n.numbers <;> cases m.numbers <;> cases k.numbers <;> simp
        have same := mix.at_same (q := [i]) (by rw [atm, atk, one])
        rw [atn, atm] at same
        exact absurd (absent_numbers (Option.some.inj same)) first
    | agg => exact absurd (unlisted _ i fresh.2) other
    | int => exact absurd (unlisted _ i fresh.2) other
    | float => exact absurd (unlisted _ i fresh.2) other
    | unit => exact absurd (unlisted _ i fresh.2) other
    | handle => exact absurd (unlisted _ i fresh.2) other

theorem mix_node {o x z : Owned} (mix : Mix o x z) : z.node = o.node ∨ z.node = x.node := by
  have whole := mix
  cases mix with
  | left => exact .inl rfl
  | right => exact .inr rfl
  | parts _ _ _ head =>
    rcases head with head | head
    · exact node_first whole head
    · exact (node_first whole.symm head).symm

/-! ## A mix follows the store -/

/-- A mix of two alike contents is alike with the second. -/
theorem alike_mix {o x z : Owned} (mix : Mix o x z) (h : ownedAlike free o x = true) :
    ownedAlike free z x = true := by
  refine ownedAlike_iff.2 fun q => ?_
  rcases ownedAlike_iff.1 h q with f | same
  · exact .inl f
  · refine .inr ?_
    rcases mix.at q with e | e | ⟨u, v, w, hu, hv, hw, m⟩
    · rw [e]
      exact same
    · rw [e]
    · rw [hu, hv] at same
      rw [hw, hv]
      rcases mix_node m with n | n
      · exact (congrArg some n).trans same
      · exact congrArg some n

/-- The same of contents that may be absent, where more paths are free. -/
theorem follow_mix (more : ∀ q, free q = true → free' q = true) {o x z : Option Owned}
    (h : contentsFollow free o x = true) (mix : OMix o x z) : contentsFollow free' z x = true := by
  refine follow_mono more ?_
  rcases mix with rfl | rfl | ⟨u, v, w, rfl, rfl, rfl, mix⟩
  · exact h
  · exact follow_iff.2 fun _ => .inr rfl
  · exact alike_mix mix h

end FormsProof

end Kernel
