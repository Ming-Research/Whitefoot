module

public import Whitefoot.StateProof.Follows
public import Whitefoot.StateProof.Header.Observed

/-!
# Contents alike but at some paths (part L8, #2024)

`versionsFollow` compares the version of a reference parameter's referent with
what the store holds there by `ownedAlike`: one shape and the same values, but
at and below the paths `free` admits (`ownedAlike_iff`). A transfer can make a
new version that mixes the older one with what the store holds (`Mix`), as a
loop's header does at the places the loop writes. Where the older content
follows the store, so does the mix, with more paths free too (`follow_mix`): at
each path where the two have one node, the mix has it (`mix_node`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open StateProof StateProof.AlikeProof StateProof.FollowsProof

variable {free free' : Path → Bool}

/-! ## The node of a mix -/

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

theorem node_heap (w : Owned) : w.node.heap? = w.heap? := by
  cases w <;> rfl

/-- A mix of two contents with one node has that node, where its parts are of the
kind of the first's. A map shows what an index with no entry holds at an index none
of the three has an entry at. -/
theorem node_first {o x z : Owned} (mix : Mix o x z) (head : SameParts o z) (heap : z.heap? = o.heap?)
    (same : o.node = x.node) :
    z.node = o.node := by
  cases head with
  | agg _ _ t ps qs len =>
    obtain rfl := Option.some.inj heap
    simp only [Owned.node, len]
  | keyed m n =>
    cases x with
    | keyed k =>
      have one : m.numbers = k.numbers := by simpa [Owned.node] using same
      obtain ⟨i, hi⟩ := index_past ((Owned.keyed m).nodePaths ++ (Owned.keyed n).nodePaths ++ (Owned.keyed k).nodePaths)
      have fresh := hi i (Nat.le_refl i)
      simp only [List.mem_append, not_or] at fresh
      have atm : (Owned.keyed m).at? [i] = some (Sparse.absent m.numbers i) := unlisted _ i fresh.1.1
      have atn : (Owned.keyed n).at? [i] = some (Sparse.absent n.numbers i) := unlisted _ i fresh.1.2
      have atk : (Owned.keyed k).at? [i] = some (Sparse.absent k.numbers i) := unlisted _ i fresh.2
      have here := mix.at_same (q := [i]) (by rw [atm, atk, one])
      rw [atn, atm] at here
      simp only [Owned.node, Sparse.absent_injective (Option.some.inj here)]
    | _ => simp [Owned.node] at same

theorem mix_node {o x z : Owned} (mix : Mix o x z) (same : o.node = x.node) : z.node = x.node := by
  have whole := mix
  cases mix with
  | left => exact same
  | right => rfl
  | parts _ _ _ head heap =>
    have one : o.heap? = x.heap? := by rw [← node_heap o, same, node_heap]
    rcases head with head | head
    · exact (node_first whole head (heap.elim id (·.trans one.symm)) same).trans same
    · exact node_first whole.symm head (heap.elim (·.trans one) id) same.symm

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
      exact congrArg some (mix_node m (Option.some.inj same))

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
