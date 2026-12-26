import Whitefoot.DescribeProof.AlikeContents
import Whitefoot.StateProof.Header.Differs

/-!
# An overlay of a content that differs at listed places (part L8, #2128)

The content on entering a loop, with what the store holds at the listed places
laid over it, is alike with the store where the content at the end of the
iteration is and differs from the entering one only at those places
(`alike_taken`).
-/

namespace Kernel

namespace FormsProof

open StateProof

/-- Where `y` and `z` both differ from `o` only at listed places, `y` is alike
with `x`, and `z` holds what `x` does at those places, `z` is alike with `x`
too. -/
theorem alike_taken : ∀ (n : Nat) {N R : PlaceSet} {free : Path → Bool} {at_ : Path}
    {o y z x : Owned}, x.size ≤ n → DiffersAt N R o y → DiffersAt N R o z → TakesAt N z x →
    Roomy R z x → Mix o x z →
      ownedAlike free at_ y x = true → ownedAlike free at_ z x = true := by
  intro n
  induction n with
  | zero =>
    intro N R free at_ o y z x size
    cases x <;> simp [Owned.size] at size
  | succ n ih =>
    intro N R free at_ o y z x size ends laid takes roomy mix alike
    refine Classical.byCases (p := N []) (fun here => ?_) fun apart => ?_
    · have whole : z = x := by simpa [Owned.at?] using takes [] here (.inl rfl)
      rw [whole]
      exact alike_self x at_
    by_cases isFree : free at_ = true
    · exact alike_free isFree _ _
    by_cases seq : ∃ hp t xs, x = .agg hp t xs
    · obtain ⟨hp, t, xs, rfl⟩ := seq
      obtain ⟨ys, rfl, slots⟩ : ∃ ys, y = .agg hp t ys ∧ partsAlike free at_ 0 ys xs = true := by
        rcases alike_cases alike with h | rfl | ⟨_, _, ps, qs, rfl, e, h⟩
        · exact absurd h isFree
        · exact ⟨xs, rfl, parts_self xs at_ 0⟩
        · cases e
          exact ⟨ps, rfl, h⟩
      obtain ⟨len, slots⟩ := parts_slots ys xs 0 slots
      rcases ends.to_agg with h | ⟨os, rfl, room, one, kids⟩
      · exact absurd h apart
      rcases laid.from_agg with h | ⟨rs, rfl, room', one', kids'⟩
      · exact absurd h apart
      have size' : xs.size ≤ n := by
        simp only [Owned.size] at size
        omega
      have even : rs.length = xs.length := by
        rcases room with h | ⟨r, h⟩
        · rcases room' with h' | ⟨r, h'⟩
          · omega
          · have more := roomy [] hp t rs xs r (by simp [Owned.at?]) (by simp [Owned.at?])
            rcases mix.header with ⟨_, e⟩ | ⟨_, e⟩ <;> simp only [Owned.partCount] at e <;> omega
        · have more := roomy [] hp t rs xs r (by simp [Owned.at?]) (by simp [Owned.at?])
          rcases mix.header with ⟨_, e⟩ | ⟨_, e⟩ <;> simp only [Owned.partCount] at e <;> omega
      refine alike_agg (slots_parts rs xs 0 even fun i => ?_)
      have slot := slots i
      refine Classical.byCases (p := N [(some t, i)]) (fun here => ?_) fun beside => ?_
      · have eq : (rs.get? i).join = (xs.get? i).join := by
          by_cases below : i < rs.length
          · have one := takes [i] (by rw [tagsTo_agg]; exact here)
              (.inr ⟨[], i, hp, hp, t, t, rs, xs, rfl, by simp [Owned.at?], below, by simp [Owned.at?]⟩)
            rw [at_part, at_part] at one
            exact one
          · have none_ : ∀ ps : Parts, ps.length ≤ i → ps.get? i = none := by
              intro ps h
              cases hg : ps.get? i with
              | none => rfl
              | some o =>
                have := get?_lt ps i o hg
                omega
            rw [none_ rs (by omega), none_ xs (by omega)]
        rw [eq]
        exact slot_self _ _
      · have first := one i beside
        have second := one' i beside
        have parted := mix.step i
        rw [at_part, at_part, at_part] at parted
        cases ho : (os.get? i).join with
        | none =>
          rw [first.1 ho] at slot
          rw [second.1 ho]
          exact slot
        | some u =>
          cases hy : (ys.get? i).join with
          | none =>
            rw [first.2 hy] at ho
            cases ho
          | some v =>
            cases hz : (rs.get? i).join with
            | none =>
              rw [second.2 hz] at ho
              cases ho
            | some w =>
              rw [hy] at slot
              cases hx : (xs.get? i).join with
              | none =>
                rw [hx] at slot
                exact slot
              | some x' =>
                rw [hx] at slot
                have part : x'.size ≤ xs.size := by
                  refine CallWrites.part_size xs i x' ?_
                  cases hg : xs.get? i with
                  | none =>
                    rw [hg] at hx
                    cases hx
                  | some o =>
                    rw [hg] at hx
                    exact congrArg some hx
                have mixed : Mix u x' w := by
                  rw [ho, hx, hz] at parted
                  rcases parted with e | e | ⟨_, _, _, e1, e2, e3, m⟩
                  · cases e
                    exact .left _ _
                  · cases e
                    exact .right _ _
                  · cases e1
                    cases e2
                    cases e3
                    exact m
                exact ih (Nat.le_trans part size') (kids i u v ho hy) (kids' i u w ho hz) (takes.child hz hx)
                  (roomy.child hz hx) mixed slot
    · have no : ∀ hp t ps, x ≠ .agg hp t ps := fun hp t ps e => seq ⟨hp, t, ps, e⟩
      have eq : y = x := by
        rcases alike_cases alike with h | h | ⟨_, _, _, _, _, e, _⟩
        · exact absurd h isFree
        · exact h
        · exact absurd e (no _ _ _)
      subst eq
      have back : o = y := by
        cases ends with
        | named here => exact absurd here apart
        | same => rfl
        | parts => exact absurd rfl (no _ _ _)
      subst back
      rcases laid.plain no with h | h
      · exact absurd h apart
      · rw [← h]
        exact alike_self o at_

end FormsProof

end Kernel
