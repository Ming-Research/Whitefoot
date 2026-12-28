import Whitefoot.DescribeProof.Returns.Taken
import Whitefoot.StateProof.Selections

/-!
# Physical parents of the places resolved at a call

A version starts at a captured value or projects a run. Above that
value a physical path may pass through a map. Within the version the
row checks the shape of every parent even when the final slot is empty.
-/

namespace Kernel.DescribeProof.Returns

open StateProof StateProof.CallWrites

variable {s : Store} {p : Place}

private theorem above_present {a : Owned} (here : ownedAt s p = some a)
    (i : Nat) (lt : i < p.path.length) : ParentAt s ⟨p.root, p.path.take i⟩ := by
  let z : Place := ⟨p.root, p.path.take i⟩
  have atPart := ownedAt_suffix s z (p.path.drop i)
  simp only [z, List.take_append_drop, here] at atPart
  obtain ⟨b, hb, part⟩ := Option.bind_eq_some_iff.mp atPart.symm
  rw [List.drop_eq_getElem_cons lt] at part
  cases b with
  | agg => exact Or.inl ⟨_, _, _, ownedAt_get hb⟩
  | keyed => exact Or.inr ⟨_, ownedAt_get hb⟩
  | _ => cases part

private theorem above_path {r : Path}
    (whole : r = [] → (ownedAt s p).isSome = true)
    (below : ∀ j < r.length, ((ownedAt s ⟨p.root, p.path ++ r.take j⟩).map Owned.shape).join.isSome = true)
    (i : Nat) (lt : i < (p.path ++ r).length) :
    ParentAt s ⟨p.root, (p.path ++ r).take i⟩ := by
  rw [List.length_append] at lt
  by_cases h : i < p.path.length
  · rw [List.take_append_of_le_length h.le]
    have present : (ownedAt s p).isSome = true := by
      by_cases nil : r = []
      · exact whole nil
      have first := below 0 (List.length_pos_iff.mpr nil)
      simp only [List.take_zero, List.append_nil] at first
      cases he : ownedAt s p with
      | none => rw [he] at first; cases first
      | some => rfl
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp present
    exact above_present ha i h
  · let j := i - p.path.length
    have shape := below j (by unfold j; omega)
    rw [show i = p.path.length + j by unfold j; omega, List.take_add, List.take_left, List.drop_left]
    cases he : ownedAt s ⟨p.root, p.path ++ r.take j⟩ with
    | none => rw [he] at shape; cases shape
    | some a =>
      rw [he] at shape
      cases a with
      | agg => exact Or.inl ⟨_, _, _, ownedAt_get he⟩
      | _ => cases shape

private theorem stored_shape {w a : Owned} {q : Path} (alike : writesAlike w a q = true)
    (i : Nat) (lt : i < q.length) : ((a.at? (q.take i)).map Owned.shape).join.isSome = true := by
  have above := (takes_of_alike alike).above (q.take i) (List.take_prefix i q) fun eq => by
    have len := congrArg List.length eq
    rw [List.length_take] at len
    omega
  rw [← shapeAt_some, ← above.1]
  exact above.2

/-- Only a write of an entire projected element needs separate evidence
of its presence. Every other write has a stored base or a checked parent. -/
theorem row_parents {src : RangeSource} {base : Option Place} {parent : Option Held}
    {w a : Owned} {q : Path} (stored : src.stored base parent s = some a)
    (path : src.versionPath base parent p = some q) (alike : writesAlike w a q = true)
    (element : ∀ x b es ks (i : Nat), src.projection = some x → parent = some (.range b es ks) →
      es[i]? = some p → q = [i] → (ownedAt s p).isSome = true) :
    ∀ i < p.path.length, ParentAt s ⟨p.root, p.path.take i⟩ := by
  have land := versionPath_lands path
  unfold RangeSource.stored at stored
  cases pr : src.projection with
  | none =>
    rw [pr] at land stored
    obtain ⟨b, rfl, rfl⟩ := land
    change ownedAt s b = some a at stored
    apply above_path (p := b) (r := q)
    · intro _
      rw [stored]
      rfl
    · intro j hj
      rw [ownedAt_suffix, stored]
      exact stored_shape alike j hj
  | some x =>
    rw [pr] at land stored
    obtain ⟨b, es, ks, i, e, r, rfl, he, rfl, rfl⟩ := land
    change some (projectRange s es) = some a at stored
    cases stored
    apply above_path (p := e) (r := r)
    · rintro rfl
      simp only [List.append_nil] at element
      exact element x b es ks i pr rfl he rfl
    · intro j hj
      have shape := stored_shape alike (j + 1) (by simp only [List.length_cons]; omega)
      rw [List.take_succ_cons, projectRange_at, he] at shape
      exact shape

end Kernel.DescribeProof.Returns
