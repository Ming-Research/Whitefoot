import Whitefoot.StateProof.Header.SavedInput

/-!
# Keeping a location across a change of store [REF-1, STATE-6]

A returning call can change the value at a held place and the sizes of
aggregates above it. Use the tags at proper prefixes from `KeepsWays`,
and presence at the place itself from `ReferentThere`. The new size at
each step is enough because the entire path still leads to a value.
-/

namespace Kernel.StateProof.NamedPlaces

open HeaderPlaces

variable {σ : StateSetting} {a b : Option Owned} {q : Path}

/-- The tag at each proper prefix, including the root for a nonempty path. -/
def TagsKept (a b : Option Owned) (q : Path) : Prop :=
  ∀ r i s, q = r ++ i :: s →
    (b.bind (·.at? r)).bind Owned.tag? = (a.bind (·.at? r)).bind Owned.tag?

theorem TagsKept.below {r : Path} (same : TagsKept a b (r ++ q)) :
    TagsKept (a.bind (·.at? r)) (b.bind (·.at? r)) q := by
  intro d i s eq
  have at_ := same (r ++ d) i s (by rw [eq, List.append_assoc])
  rwa [bind_at_append, bind_at_append a] at at_

theorem TagsKept.here {i : Nat} (same : TagsKept a b (i :: q)) :
    b.bind Owned.tag? = a.bind Owned.tag? := by
  have at_ := same [] i q rfl
  cases a <;> cases b <;> exact at_

/-- In particular no sequence above the place was replaced by a map. -/
theorem Stands.kept (st : Stands a q) (same : TagsKept a b q)
    (present : (b.bind (·.at? q)).isSome = true) : Stands b q := by
  intro r i s eq
  obtain ⟨_, _, _, old, _⟩ := st r i s eq
  have tag := same r i s eq
  rw [old] at tag
  rw [eq, bind_at_append] at present
  cases now : b.bind (·.at? r) with
  | none => rw [now] at tag; cases tag
  | some w =>
    rw [now] at tag present
    cases w with
    | agg hp t ps =>
      refine ⟨hp, t, ps, rfl, ?_⟩
      change ((Owned.agg hp t ps).at? (i :: s)).isSome = true at present
      rw [Owned.at?] at present
      cases get : ps.get? i with
      | none => rw [get] at present; cases present
      | some u => exact get?_lt ps i u get
    | _ => cases tag

/-- A payload step reads a tag, and an element step needs the selected
slot. Neither needs equality of the other parts of a sequence. -/
theorem wild_kept : ∀ (P : SPath) {projected : Bool} {a b : Option Owned} {ty : σ.Ty} {x : Path × σ.Ty},
    TagsKept a b x.1 → Stands b x.1 → x ∈ wildParts σ projected a ty P →
      x ∈ wildParts σ projected b ty P
  | [], _, _, _, _, _, _, _, h => by
    rw [wildParts] at h ⊢
    exact h
  | .field f :: P, projected, a, b, ty, x, same, st, h => by
    rw [wildParts] at h ⊢
    cases hf : σ.field ty f with
    | none => rw [hf] at h; cases h
    | some pair =>
      obtain ⟨i, el⟩ := pair
      rw [hf] at h
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
      exact List.mem_map.2 ⟨y, wild_kept P (TagsKept.below (r := [i]) same)
        (Stands.below (p := [i]) st) hy, rfl⟩
  | .payload vn f :: P, projected, a, b, ty, x, same, st, h => by
    obtain ⟨vs, i, el, hv, hf, hc, y, hy, rfl⟩ := payload_mem h
    have eq : b.bind Owned.tag? = a.bind Owned.tag? := TagsKept.here (i := i) (q := y.1) same
    rw [← eq] at hc
    rw [wildParts_payload hv hf hc]
    exact List.mem_map.2 ⟨y, wild_kept P (TagsKept.below (r := [i]) same)
      (Stands.below (p := [i]) st) hy, rfl⟩
  | .index idx :: P, projected, a, b, ty, x, same, st, h => by
    rw [wildParts] at h ⊢
    cases he : σ.element ty with
    | none => rw [he] at h; cases h
    | some el =>
      rw [he] at h
      cases old : a.bind (·.at? (slotsBelow σ projected ty)) with
      | none => rw [old] at h; cases h
      | some sa =>
        rw [old] at h
        obtain ⟨k, _, h⟩ := List.mem_flatMap.1 h
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
        obtain ⟨hp, t, ps, now, lt⟩ := st (slotsBelow σ projected ty) k y.1 rfl
        have tags := TagsKept.below (r := slotsBelow σ projected ty) same
        have below := Stands.below (p := slotsBelow σ projected ty) st
        rw [now] at below tags
        rw [old] at tags
        have found : b.bind (·.at? (slotsBelow σ projected ty)) = some (.agg hp t ps) := now
        rw [found]
        exact List.mem_flatMap.2 ⟨k, List.mem_range.2 lt,
          List.mem_map.2 ⟨y, wild_kept P (TagsKept.below (r := [k]) tags)
            (Stands.below (p := [k]) below) hy, rfl⟩⟩

theorem Named.kept {l : HeaderLoc} {projected : Bool} {w v : Owned} {ty el : σ.Ty} {T : SPath}
    (n : Named σ l projected w ty T el q) (same : TagsKept (some w) (some v) q)
    (present : (v.at? q).isSome = true) : Named σ l projected v ty T el q := by
  have stands := n.stands.kept same present
  exact ⟨wild_kept _ same stands n.along, stands, fun _ => present⟩

end Kernel.StateProof.NamedPlaces

namespace Kernel.StateProof.SavedInput

open NamedPlaces

variable {σ : StateSetting} {projection : Option String} {base : Option Place} {parent : Option Held}
  {s t : Store} {p : Place} {q : Path}

/-- A range parameter is viewed through the elements of its entry capture.
Only these elements, in order, occur in the version of the root. -/
def storeView (projection : Option String) (base : Option Place) (parent : Option Held) (s : Store) :
    Option Owned :=
  match projection with
  | none => base.bind (ownedAt s)
  | some _ => parent.bind (captureContents s)

theorem landed_content (lands : LandsFrom projection base parent p q) (s : Store) :
    (storeView projection base parent s).bind (·.at? q) = ownedAt s p := by
  cases projection with
  | none =>
    obtain ⟨a, rfl, rfl⟩ := lands
    exact (ownedAt_suffix s a q).symm
  | some c =>
    obtain ⟨b, es, ks, i, e, rest, rfl, he, rfl, rfl⟩ := lands
    change (projectRange s es).at? ([i] ++ rest) = _
    rw [rel_at?_append, projectRange_get, he, ownedAt_suffix]
    rfl

/-- What a call keeps of the path in the store, for a single place. -/
def Above (s t : Store) (p : Place) : Prop :=
  ∀ d : Place, d.covers p = true → d ≠ p → tagAt t d = tagAt s d

theorem Above.part {e : Place} {r tail_ : Path} {i : Nat}
    (same : Above s t (e.below (r ++ i :: tail_))) :
    tagAt t (e.below r) = tagAt s (e.below r) := by
  apply same _ (RowHeldFit.covers_app _ _ _)
  intro h
  have len := congrArg (fun a : Place => a.path.length) h
  simp only [Place.below, List.length_append, List.length_cons] at len
  omega

/-- The extra prefix of a projected version is the projection itself,
whose tag is fixed. Every other prefix denotes a physical ancestor. -/
theorem landed_tags (lands : LandsFrom projection base parent p q) (same : Above s t p) :
    TagsKept (storeView projection base parent s) (storeView projection base parent t) q := by
  intro r i tail_ eq
  subst q
  cases projection with
  | none =>
    obtain ⟨a, rfl, rfl⟩ := lands
    have prefixAt : LandsFrom none (some a) parent (a.below r) r := ⟨a, rfl, rfl⟩
    rw [landed_content prefixAt t, landed_content prefixAt s]
    exact Above.part (e := a) (i := i) (tail_ := tail_) same
  | some c =>
    obtain ⟨b, es, ks, j, e, rest, rfl, he, step, rfl⟩ := lands
    cases r with
    | nil => rfl
    | cons k r =>
      obtain ⟨eqk, eqr⟩ := List.cons.inj step
      subst j
      subst rest
      have prefixAt : LandsFrom (some c) base (some (.range b es ks)) (e.below r) (k :: r) :=
        ⟨b, es, ks, k, e, r, rfl, he, rfl, rfl⟩
      rw [landed_content prefixAt t, landed_content prefixAt s]
      exact Above.part (e := e) (i := i) (tail_ := tail_) same

theorem present_of_there {g : Held} {ty : σ.Ty} (there : ReferentThere σ s ty g) :
    ∀ p ∈ heldPlaces g, (ownedAt s p).isSome = true := by
  obtain ⟨w, held, facts⟩ := there
  cases g with
  | owned _ => cases held
  | ref a _ =>
    intro p hp
    obtain rfl := List.mem_singleton.1 (show p ∈ [a] from hp)
    change ownedAt s p = some w at held
    rw [held]
    rfl
  | range b es ks =>
    intro p hp
    obtain ⟨_, _, _, _, values⟩ := facts
    obtain ⟨v, hv, _⟩ := values p hp
    rw [hv]
    rfl

/-- The store after a call can replace the former store in the list of
contents, without inspecting the binding of any intermediate reference. -/
theorem NamesHeld.kept {locs : List HeaderLoc} {root : String} {ty refTy : Option σ.Ty} {g : Held}
    {cs : List (Option Owned)}
    (n : NamesHeld σ locs root projection base parent ty refTy g cs)
    (old : storeView projection base parent s ∈ cs)
    (present : ∀ p ∈ heldPlaces g, (ownedAt t p).isSome = true)
    (same : ∀ p ∈ heldPlaces g, Above s t p) :
    NamesHeld σ locs root projection base parent ty refTy g (storeView projection base parent t :: cs) := by
  intro p hp
  obtain ⟨d, hd, hr, mode, q, T, u, el, path, hty, type, all⟩ := n p hp
  refine ⟨d, hd, hr, mode, q, T, u, el, path, hty, type, fun v hv => ?_⟩
  rcases List.mem_cons.1 hv with rfl | mem
  · obtain ⟨w, hw, named⟩ := all _ old
    have lands : LandsFrom projection base parent p q := versionPath_lands path
    have tags := landed_tags lands (same p hp)
    have at_ := landed_content lands t
    rw [hw] at tags
    cases post : storeView projection base parent t with
    | none =>
      rw [post] at at_
      have live := present p hp
      rw [← at_] at live
      cases live
    | some z =>
      rw [post] at tags at_
      refine ⟨z, rfl, named.kept tags ?_⟩
      change z.at? q = ownedAt t p at at_
      rw [at_]
      exact present p hp
  · exact all _ mem

end Kernel.StateProof.SavedInput
