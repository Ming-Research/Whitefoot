import Whitefoot.StateProof.Header.Overlaid
import Whitefoot.StateProof.Header.NamedPlaces

/-!
# A path named in the input and the store [STATE-5]

Above the first listed part the overlay keeps the input's tags, even
where its values differ from the store. At that part and below, the
store supplies the path. A growth can add a slot above the first
listed part. There the kind and tag of the slot sequence matter,
because roomFrom extends only sequences of the same kind and tag.
-/

namespace Kernel.StateProof.NamedPlaces

open HeaderPlaces

variable {q : Path} {N R : PlaceSet}

private theorem tags_nil (a b c : Option Owned) : TagsFrom a b c [] := by
  intro r i s e
  cases r <;> cases e

/-- A listed sequence is taken wholesale. Otherwise, only a slot
past the old end needs agreement on the kind and tag of its sequence.
Membership of the slot in storage follows from the stored path. -/
def GrowthFits (N R : PlaceSet) (o x : Owned) (q : Path) : Prop :=
  ∀ p i s, q = p ++ i :: s → R (tagsTo (some o) p) → ¬ N (tagsTo (some o) p) →
    ∀ hp t ps, o.at? p = some (.agg hp t ps) → ps.length ≤ i →
    ∀ k u xs, x.at? p = some (.agg k u xs) → hp = k ∧ t = u

/-- A field, payload or element write alone never adds room. -/
theorem GrowthFits.noMeasures {σ : StateSetting} {cs : List ChangedPlace} {pj : Bool} {ty : σ.Ty}
    (plain : ∀ c ∈ cs, c.word = none) (o x : Owned) (q : Path) :
    GrowthFits (namedAt σ cs pj ty) (roomsAt σ cs pj ty) o x q := by
  intro _ _ _ _ room
  obtain ⟨c, mem, at_⟩ := room
  have impossible : ∀ b t r, TagRooms σ c b t r → False := by
    intro b t r h
    cases h with
    | room word _ _ _ _ _ => rw [plain c mem] at word; cases word
  unfold FromEach at at_
  split at at_
  · exact (impossible _ _ _ at_).elim
  · obtain ⟨_, _, _, _, _, h, _⟩ := at_
    exact (impossible _ _ _ h).elim

theorem GrowthFits.child {hp k : Bool} {t u i : Nat} {os xs : Parts} {a b : Owned}
    (fits : GrowthFits N R (.agg hp t os) (.agg k u xs) (i :: q))
    (ha : (os.get? i).join = some a) (hb : (xs.get? i).join = some b) :
    GrowthFits (placesBelow N [(some t, i)]) (placesBelow R [(some t, i)]) a b q := by
  intro p j s eq room outside h v ps found le k' u' xs' actual
  have step := fits (i :: p) j s (by rw [eq]; rfl)
    (by rw [tagsTo_agg, ha]; exact room) (by rw [tagsTo_agg, ha]; exact outside) h v ps
  rw [at_cons, at_part, ha, at_cons, at_part, hb] at step
  exact step found le k' u' xs' actual

private theorem present_step {a : Option Owned} (st : Stands a q) (present : a.isSome = true) :
    ∃ w, a = some w ∧ Stands (some w) q := by
  cases a with
  | none => cases present
  | some w => exact ⟨w, rfl, st⟩

private theorem needed {a : Option Owned} (st : Stands a q)
    (h : q ≠ [] ∨ (a.bind (·.at? q)).isSome = true) : a.isSome = true := by
  cases a with
  | some => rfl
  | none =>
    cases q with
    | nil => cases h.resolve_left (by simp)
    | cons j s =>
      obtain ⟨_, _, _, eq, _⟩ := st [] j s rfl
      cases eq

theorem path_overlay (q : Path) {N R : PlaceSet} {o y z x : Owned}
    (ends : DiffersAt N R o y) (laid : DiffersAt N R o z) (takes : TakesAt N z x) (roomy : Roomy R z x)
    (fits : GrowthFits N R o x q) (sy : Stands (some y) q) (sx : Stands (some x) q) :
    Stands (some z) q ∧ TagsFrom (some y) (some x) (some z) q ∧
      ((y.at? q).isSome = true → (x.at? q).isSome = true → (z.at? q).isSome = true) := by
  by_cases here : N []
  · have eq : z = x := by simpa [Owned.at?] using takes [] here (.nil _) (.nil _)
    subst z
    exact ⟨sx, fun _ _ _ _ => .inr rfl, fun _ h => h⟩
  cases q with
  | nil => exact ⟨stands_nil _, tags_nil _ _ _, fun _ _ => rfl⟩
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
      obtain ⟨rfl, rfl⟩ := fits [] i q rfl room here hp t os rfl (Nat.le_of_not_gt old) k u xs rfl
      have le := roomy [] _ _ zs xs room (.nil _) (.nil _) rfl rfl
      omega
    have rest : Stands (xs.get? i).join q := by
      have h := Stands.below (p := [i]) (q := q) sx
      rwa [Option.bind_some, at_part] at h
    have prior : Stands (ys.get? i).join q := by
      have h := Stands.below (p := [i]) (q := q) sy
      rwa [Option.bind_some, at_part] at h
    have below : Stands (zs.get? i).join q ∧
        TagsFrom (ys.get? i).join (xs.get? i).join (zs.get? i).join q ∧
        ((((ys.get? i).join.bind (·.at? q)).isSome = true) →
          ((xs.get? i).join.bind (·.at? q)).isSome = true →
          ((zs.get? i).join.bind (·.at? q)).isSome = true) := by
      by_cases listed : N [(some t, i)]
      · have e := takes [i] (by rw [tagsTo_agg]; exact listed) (.one lz) (.one lx)
        rw [at_part, at_part] at e
        rw [e]
        exact ⟨rest, fun _ _ _ _ => .inr rfl, fun _ h => h⟩
      by_cases need : q ≠ [] ∨ (((ys.get? i).join.bind (·.at? q)).isSome = true ∧
          ((xs.get? i).join.bind (·.at? q)).isSome = true)
      · obtain ⟨a, ha, sa⟩ := present_step prior (needed prior (need.imp_right And.left))
        obtain ⟨b, hb, sb⟩ := present_step rest (needed rest (need.imp_right And.right))
        obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (show (os.get? i).join ≠ none from by
          intro e
          rw [(one i listed).1 e] at ha
          cases ha)
        obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (show (zs.get? i).join ≠ none from by
          intro e
          rw [(one' i listed).2 e] at hw
          cases hw)
        rw [ha, hb, hc]
        exact path_overlay q (kids i w a hw ha) (kids' i w c hw hc) (takes.child hc hb)
          (roomy.child hc hb) (fits.child hw hb) sa sb
      · obtain rfl : q = [] := Classical.byContradiction fun h => need (.inl h)
        exact ⟨stands_nil _, tags_nil _ _ _,
          fun a b => absurd (.inr ⟨a, b⟩) need⟩
    refine ⟨Stands.join (p := [i]) (q := q) ?_ ?_, ?_, ?_⟩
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
        exact below.2.1 r j s eq
    · rw [at_cons, at_part, at_cons, at_part, at_cons, at_part]
      exact below.2.2
termination_by structural q

/-- The two witnesses use the same steps, even if the contents
differ at other positions of the parameter's referent. -/
theorem Named.overlay {σ : StateSetting} (laws : StateLaws σ) {cs : List ChangedPlace}
    {l : HeaderLoc} {pj : Bool} {ty el : σ.Ty} {T : SPath} {o y x : Owned}
    (ok : cs.any ChangedPlace.everyValue = false)
    (ends : DiffersAt (namedAt σ cs pj ty) (roomsAt σ cs pj ty) o y)
    (fits : GrowthFits (namedAt σ cs pj ty) (roomsAt σ cs pj ty) o x q) (ny : Named σ l pj y ty T el q) (nx : Named σ l pj x ty T el q) :
    Named σ l pj (headerOverlay σ pj o x ty cs) ty T el q := by
  obtain ⟨takes, roomy⟩ := overlay_takes laws ok pj o x ty
  obtain ⟨st, tags, value⟩ := path_overlay q ends (overlay_differs pj o x ty cs) takes roomy fits ny.stands nx.stands
  exact ⟨wild_mixed _ tags st ny.along nx.along, st, fun one => value (ny.value one) (nx.value one)⟩

end Kernel.StateProof.NamedPlaces
