module

public import Whitefoot.StateProof.Header.Overlaid
public import Whitefoot.StateProof.Header.NamedPlaces

/-!
# A path named in the input and the store [STATE-5]

Above the first listed part the overlay keeps the input's tags, even
where its values differ from the store. At that part and below, the
store supplies the path. A growth can add a slot above the first
listed part. There the tag of the slot sequence matters, because
roomFrom extends only sequences of the same tag. The input and the
store have the same tags above the place (`TagsAgree`).
-/

@[expose] public section


namespace Kernel.StateProof.NamedPlaces

open HeaderPlaces

variable {q : Path} {N R : PlaceSet}

private theorem tags_nil (a b c : Option Owned) : TagsFrom a b c [] := by
  intro r i s e
  cases r <;> cases e

private theorem present_step {a : Option Owned} (st : Stands a q) (present : a.isSome = true) :
    ∃ w, a = some w ∧ Stands (some w) q := by
  cases a with
  | none => cases present
  | some w => exact ⟨w, rfl, st⟩

private theorem needed {a : Option Owned} (st : Stands a q)
    (h : q ≠ []) : a.isSome = true := by
  cases a with
  | some => rfl
  | none =>
    cases q with
    | nil => exact absurd rfl h
    | cons j s =>
      obtain ⟨_, _, _, eq, _⟩ := st [] j s rfl
      cases eq

/-- The input and the store have one tag at each sequence on the path that may
grow, outside the listed parts. -/
def GrowsAlike (N R : PlaceSet) (o y x : Owned) (q : Path) : Prop :=
  ∀ p i s, q = p ++ i :: s → R (tagsTo (some o) p) → ¬ N (tagsTo (some o) p) →
    ∀ a b t u ys xs, y.at? p = some (.agg a t ys) → x.at? p = some (.agg b u xs) → t = u

theorem TagsKept.grows {o y x : Owned} (same : TagsKept (some y) (some x) q) : GrowsAlike N R o y x q := by
  intro p i s path _ _ a b t u ys xs hy hx
  have tags := same p i s path
  rw [Option.bind_some, Option.bind_some, hy, hx] at tags
  exact (Option.some.inj tags).symm

theorem GrowsAlike.child {m n k : Bool} {t t' u i : Nat} {os ys xs : Parts} {w a b : Owned}
    (same : GrowsAlike N R (.agg m t os) (.agg n t' ys) (.agg k u xs) (i :: q))
    (hw : (os.get? i).join = some w) (ha : (ys.get? i).join = some a) (hb : (xs.get? i).join = some b) :
    GrowsAlike (placesBelow N [(some t, i)]) (placesBelow R [(some t, i)]) w a b q := by
  intro p j s eq room outside c d e f cs ds hy hx
  have step := same (i :: p) j s (by rw [eq]; rfl)
    (by rw [tagsTo_agg, hw]; exact room) (by rw [tagsTo_agg, hw]; exact outside) c d e f cs ds
  rw [at_cons, at_part, ha, at_cons, at_part, hb] at step
  exact step hy hx

theorem path_overlay (q : Path) {N R : PlaceSet} {o y z x : Owned}
    (ends : DiffersAt N R o y) (laid : DiffersAt N R o z) (takes : AggregateTakes N z x) (roomy : AggregateRoomy R z x)
    (same : GrowsAlike N R o y x q) (sy : Stands (some y) q) (sx : Stands (some x) q) :
    Stands (some z) q ∧ TagsFrom (some y) (some x) (some z) q := by
  by_cases here : N []
  · have eq : z = x := by simpa [Owned.at?] using takes [] here (.nil _) (.nil _)
    subst z
    exact ⟨sx, fun _ _ _ _ => .inr rfl⟩
  cases q with
  | nil => exact ⟨stands_nil _, tags_nil _ _ _⟩
  | cons i q =>
    obtain ⟨hp, t, ys, ey, ly⟩ := sy [] i q rfl
    obtain ⟨k, u, xs, ex, lx⟩ := sx [] i q rfl
    obtain rfl : y = .agg hp t ys := Option.some.inj ey
    obtain rfl : x = .agg k u xs := Option.some.inj ex
    obtain ⟨os, rfl, len, one, kids⟩ := ends.to_agg.resolve_left here
    obtain ⟨zs, rfl, grows, one', kids'⟩ := laid.from_agg.resolve_left here
    have lz : i < zs.length := by
      by_cases old : i < os.length
      · rcases grows with e | ⟨_, le⟩ <;> omega
      rcases len with eq | ⟨room, _⟩
      · omega
      obtain rfl : t = u := same [] i q rfl room here hp k t u ys xs rfl rfl
      have le := roomy [] _ _ _ zs xs room (.nil _) rfl rfl
      omega
    have rest : Stands (xs.get? i).join q := by
      have h := Stands.below (p := [i]) (q := q) sx
      rwa [Option.bind_some, at_part] at h
    have prior : Stands (ys.get? i).join q := by
      have h := Stands.below (p := [i]) (q := q) sy
      rwa [Option.bind_some, at_part] at h
    have below : Stands (zs.get? i).join q ∧
        TagsFrom (ys.get? i).join (xs.get? i).join (zs.get? i).join q := by
      by_cases listed : N [(some t, i)]
      · have e := takes [i] (by rw [tagsTo_agg]; exact listed) (.one lz) (.one _ _)
        rw [at_part, at_part] at e
        rw [e]
        exact ⟨rest, fun _ _ _ _ => .inr rfl⟩
      by_cases need : q = []
      · subst q
        exact ⟨stands_nil _, tags_nil _ _ _⟩
      · obtain ⟨a, ha, sa⟩ := present_step prior (needed prior need)
        obtain ⟨b, hb, sb⟩ := present_step rest (needed rest need)
        obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (show (os.get? i).join ≠ none from by
          intro e
          rw [(one i listed).1 e] at ha
          cases ha)
        obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (show (zs.get? i).join ≠ none from by
          intro e
          rw [(one' i listed).2 e] at hw
          cases hw)
        rw [ha, hb, hc]
        have atB := (at_part k u xs i).trans hb
        exact path_overlay q (kids i w a hw ha) (kids' i w c hw hc) (takes.child hc atB)
          (roomy.child hc atB) (same.child hw ha hb) sa sb
    refine ⟨Stands.join (p := [i]) (q := q) ?_ ?_, ?_⟩
    · intro r j s e
      exact (Reaches.one (hp := hp) (t := t) lz) r j ⟨s, by rw [e, List.append_assoc]; rfl⟩
    · rw [Option.bind_some, at_part]
      exact below.1
    · intro r j s e
      cases r with
      | nil => exact .inl rfl
      | cons m r =>
        obtain ⟨rfl, eq⟩ := List.cons.inj e
        simp only [Option.bind_some]
        rw [at_cons, at_part, at_cons, at_part, at_cons, at_part]
        exact below.2 r j s eq
termination_by structural q

/-- The two witnesses use the same steps, even if the contents
differ at other positions of the parameter's referent. -/
theorem Named.overlay {σ : StateSetting} (laws : StateLaws σ) {cs : List ChangedPlace}
    {l : HeaderLoc} {pj : Bool} {ty el : σ.Ty} {T : SPath} {o y x : Owned}
    (ok : cs.any ChangedPlace.everyValue = false)
    (ends : DiffersAt (namedAt σ cs pj ty) (roomsAt σ cs pj ty) o y)
    (same : TagsKept (some y) (some x) q) (ny : Named σ l pj y ty T el q) (nx : Named σ l pj x ty T el q) :
    Named σ l pj (headerOverlay σ pj o x ty cs) ty T el q ∧
      TagsFrom (some y) (some x) (some (headerOverlay σ pj o x ty cs)) q := by
  obtain ⟨takes, roomy⟩ := overlay_aggregate laws ok pj o x ty
  obtain ⟨st, tags⟩ := path_overlay q ends (overlay_differs pj o x ty cs) takes roomy same.grows ny.stands nx.stands
  exact ⟨⟨wild_mixed _ tags st ny.along nx.along, st⟩, tags⟩

end Kernel.StateProof.NamedPlaces
