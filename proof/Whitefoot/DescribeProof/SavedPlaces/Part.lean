module

public import Whitefoot.DescribeProof.SavedPlaces.Slots
public import Whitefoot.StateProof.Header.Written

/-!
# Places of a reference taken below a selected target [REF-1]

The path below the selected place is shared by the store and the
version. The location may already be below an earlier run or a
loop summary. Neither requires looking up its binding again.
-/

@[expose] public section


namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.HeaderPlaces StateProof.NamedPlaces StateProof.SavedInput

variable {σ : StateSetting} {S : State σ} {v : SValuation} {a : ArrivalAt σ}

private theorem clear_above {w : Owned} {p q : Path} (clear : w.unmapped (p ++ q) = true) :
    w.unmapped p = true := by
  refine unmapped_iff.2 fun x r eq ne => unmapped_iff.1 clear x (r ++ q) (by rw [eq, List.append_assoc]) ?_
  intro none_
  exact ne (List.append_eq_nil_iff.1 none_).1

private theorem clear_below {w u : Owned} {p q : Path} (clear : w.unmapped (p ++ q) = true)
    (at_ : w.at? p = some u) : u.unmapped q = true := by
  refine unmapped_iff.2 fun x r eq ne m hm => ?_
  refine unmapped_iff.1 clear (p ++ x) r (by rw [eq, List.append_assoc]) ne m ?_
  rw [rel_at?_append, at_]
  exact hm

/-- A numbered part of a sequence, whether or not it holds a value. -/
theorem stands_part {w : Owned} {k : Nat} (inside : k < w.partCount) : Stands (some w) [k] := by
  intro r i s eq
  cases r with
  | nil =>
    cases eq
    cases w with
    | agg hp t ps => exact ⟨hp, t, ps, Writes.at_nil _, inside⟩
    | _ => exact absurd inside (Nat.not_lt_zero _)
  | cons _ _ => simp at eq

theorem stands_at {w u : Owned} {p q : Path} (clear : w.unmapped (p ++ q) = true)
    (at_ : w.at? p = some u) (rest : u.unmapped q = true → Stands (some u) q) : Stands (some w) (p ++ q) := by
  refine Stands.join (stands_of_present (fun _ eq => by cases eq; exact clear_above clear) ?_) ?_
  · rw [Option.bind_some, at_]
    rfl
  · rw [Option.bind_some, at_]
    exact rest (clear_below clear at_)

/-- A walk goes through sequences only, and ends at one of the parts of
the last, which may be vacant. -/
theorem walk_stands {idx : String → Option Int} : ∀ (path : SPath) (w : Owned) (ty : σ.Ty) {q : Path} {el : σ.Ty},
    walkPath σ idx w ty path = some (q, el) → w.unmapped q = true → Stands (some w) q
  | [], w, ty, q, el, h, _ => by
    rw [walkPath] at h
    cases h
    exact stands_nil _
  | .field f :: rest, w, ty, q, el, h, clear => by
    rw [walkPath] at h
    split at h
    · split at h
      · next at_ =>
        obtain ⟨⟨r, e⟩, walk, eq⟩ := Option.map_eq_some_iff.1 h
        cases eq
        exact stands_at (p := [_]) clear at_ (walk_stands rest _ _ walk)
      · split at h
        · next ends =>
          cases h
          exact stands_part (of_decide_eq_true (Bool.and_eq_true_iff.1 ends).2)
        · cases h
    · cases h
  | .payload vn f :: rest, w, ty, q, el, h, clear => by
    rw [walkPath] at h
    split at h
    · split at h
      · split at h
        · next at_ =>
          obtain ⟨⟨r, e⟩, walk, eq⟩ := Option.map_eq_some_iff.1 h
          cases eq
          exact stands_at (p := [_]) clear at_ (walk_stands rest _ _ walk)
        · split at h
          · next ends =>
            cases h
            exact stands_part (of_decide_eq_true (Bool.and_eq_true_iff.1 ends).2)
          · cases h
      · cases h
    · cases h
  | .index x :: rest, w, ty, q, el, h, clear => by
    rw [walkPath] at h
    split at h
    · split at h
      · next k _ =>
        dsimp only at h
        split at h
        · next at_ =>
          obtain ⟨⟨r, e⟩, walk, eq⟩ := Option.map_eq_some_iff.1 h
          cases eq
          exact stands_at clear at_ (walk_stands rest _ _ walk)
        · split at h
          · next ends =>
            cases h
            obtain ⟨u, at_, inside⟩ := (Option.any_eq_true _ _).1 (Bool.and_eq_true_iff.1 ends).2
            have split_ : σ.toRelSetting.slotPath ty k = σ.slotsPath ty ++ [k] := rfl
            rw [split_] at clear ⊢
            exact stands_at clear at_ fun _ => stands_part (of_decide_eq_true inside)
          · cases h
      · cases h
    · cases h

/-- Convert a successful walk to the test used for an ordinary
location. The last part may be vacant. -/
theorem walk_named {idx : String → Option Int} {path : SPath} {w : Owned} {ty el : σ.Ty} {q : Path}
    (walk : walkPath σ idx w ty path = some (q, el)) (clear : w.unmapped q = true) :
    (q, el) ∈ wildParts σ false (some w) ty path ∧ Stands (some w) q := by
  have stands := walk_stands path w ty walk clear
  refine ⟨tags_wildParts (walkPath_tags path w ty walk) _ _ rfl ?_, stands⟩
  rintro r i ⟨s, eq⟩
  exact stands r i s (eq.symm.trans (List.append_assoc r [i] s))

end Kernel.DescribeProof.SavedPlaces
