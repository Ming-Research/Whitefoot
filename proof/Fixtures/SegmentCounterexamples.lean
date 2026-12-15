import Whitefoot

/-!
# Segment readback as part L3 first wrote it

`SegmentReadback` in `Whitefoot/TypeProof/Storage.lean` asks one constructed
value to store the element total as its `len` word (`storedLen`, part 0) and to
show the segment count in that same word through the store (`descriptor`,
whose `len` is `wordAt` part 0). For the lengths `[0]` the total is 0 and the
count is 1, so no construction meets both, whatever reader it supplies.
-/

namespace Kernel

/-- The `len` a descriptor gives is the word `wordAt` reads. -/
private theorem descriptor_len {st : Store} {q : Place} {n h c : Nat}
    (hd : descriptor st q = some (n, h, c)) : wordAt st q Layout.len = some n := by
  unfold descriptor at hd
  split at hd
  · simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, -, -⟩ := hd
    assumption
  · cases hd

/-- Through a store holding `v` at a root, the `len` word is `storedLen v`. -/
private theorem wordAt_len_eq (r : Root) (v : Owned) :
    wordAt { roots := [(r, .owned v)] } ⟨r, []⟩ Layout.len = storedLen v := by
  rcases v with _ | _ | _ | _ | ⟨_, _, _ | _ | ⟨w, _⟩⟩
  all_goals try rcases w with _ | _ | _ | _ | _
  all_goals simp [wordAt, storedLen, Store.get?, Store.root?, Place.below, Owned.at?,
    Parts.get?, Layout.len]

/-- No segment construction reads back as `SegmentReadback` states. -/
theorem segmentReadback_false : ¬ SegmentReadback := by
  rintro ⟨op, h⟩
  have h1 := h [0] .unit (by unfold u64Max; decide) (by unfold u64Max; decide)
  dsimp only at h1
  obtain ⟨-, -, hstored, -, -, -, hcells⟩ := h1
  obtain ⟨-, -, hst⟩ := hcells ⟨[]⟩ .unit
  have hd := (hst { roots := [(.constant "s", .owned (op.make [0] .unit))] } ⟨.constant "s", []⟩
    (by simp [Store.get?, Store.root?])).1
  have hlen := descriptor_len hd
  rw [wordAt_len_eq, hstored] at hlen
  simp at hlen

end Kernel
