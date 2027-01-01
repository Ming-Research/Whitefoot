module

public import Whitefoot.StateProof.Header.Overlaid
public import Whitefoot.StateProof.Header.NamedPlaces

/-!
# A path named in the input and the store [STATE-5]

Above the first listed part the overlay keeps the input's values but for parts below
them, so their kinds too, even where its values differ from the store. At that part and
below, the store supplies the path. So where the input and the store have
values of the same kinds above a place, the overlay has them. A growth can
add a slot above the first listed part. There the tag of the slot sequence matters, because
roomFrom extends only sequences of the same tag. A table extends with entries of its own
rule, and takes those of another only if they have the same.
-/

@[expose] public section


namespace Kernel.StateProof.NamedPlaces

open HeaderPlaces

variable {N R : PlaceSet}

theorem kind_agg {w : Owned} {t : Nat} (h : w.kind? = some (.tag t)) : ∃ hp ps, w = .agg hp t ps := by
  cases w with
  | agg hp u ps =>
    obtain rfl : u = t := PartsKind.tag.inj (Option.some.inj h)
    exact ⟨hp, ps, rfl⟩
  | _ => cases h

theorem kind_keyed {w : Owned} {k : EntryDefault} (h : w.kind? = some (.table k)) :
    ∃ s, w = .keyed s ∧ s.numbers = k := by
  cases w with
  | keyed s => exact ⟨s, rfl, PartsKind.table.inj (Option.some.inj h)⟩
  | _ => cases h

private theorem Matched.cons {z x w u : Owned} {i : Nat} {p : Path} (first : MatchedStep z x [] i)
    (hw : z.at? [i] = some w) (hu : x.at? [i] = some u) (r : Matched w u p) : Matched z x (i :: p) := by
  intro q j pre
  cases q with
  | nil =>
    obtain rfl := (List.cons_prefix_cons.1 pre).1
    exact first
  | cons k q =>
    obtain ⟨rfl, rest⟩ := List.cons_prefix_cons.1 pre
    have below : ∀ r : Path, z.at? (k :: r) = w.at? r := fun r => by rw [at_cons, hw, Option.bind_some]
    have other : ∀ r : Path, x.at? (k :: r) = u.at? r := fun r => by rw [at_cons, hu, Option.bind_some]
    unfold MatchedStep HasStep
    rw [below, other]
    exact r q j rest

private theorem takes_child {z x w u : Owned} {i : Nat} (h : MatchedTakes N z x) (first : MatchedStep z x [] i)
    (hw : z.at? [i] = some w) (hu : x.at? [i] = some u) : MatchedTakes (placesBelow N [(z.tag?, i)]) w u := by
  intro p n r above
  have path : tagsTo (some z) (i :: p) = (z.tag?, i) :: tagsTo (some w) p := by
    rw [tagsTo_cons, Option.bind_some, Option.bind_some, hw]
  have one := h (i :: p) (by rw [path]; exact n) (Matched.cons first hw hu r) (above.cons hu)
  rw [at_cons, hw, at_cons, hu] at one
  exact one

private theorem roomy_child {z x w u : Owned} {i : Nat} (h : MatchedRoomy R z x) (first : MatchedStep z x [] i)
    (hw : z.at? [i] = some w) (hu : x.at? [i] = some u) : MatchedRoomy (placesBelow R [(z.tag?, i)]) w u := by
  intro p h1 h2 t ps qs n r found actual
  have path : tagsTo (some z) (i :: p) = (z.tag?, i) :: tagsTo (some w) p := by
    rw [tagsTo_cons, Option.bind_some, Option.bind_some, hw]
  refine h (i :: p) h1 h2 t ps qs (by rw [path]; exact n) (Matched.cons first hw hu r) ?_ ?_
  · rw [at_cons, hw]
    exact found
  · rw [at_cons, hu]
    exact actual

private theorem from_keyed {ps : Sparse} {b : Owned} (h : DiffersAt N R (.keyed ps) b) :
    N [] ∨ ∃ qs, b = .keyed qs ∧ ps.numbers = qs.numbers ∧
      (∀ i, ¬ N [(none, i)] → (ps.get i = none ↔ qs.get i = none)) ∧
      ∀ i u v, ps.get i = some u → qs.get i = some v →
        DiffersAt (placesBelow N [(none, i)]) (placesBelow R [(none, i)]) u v := by
  cases h with
  | named here => exact .inl here
  | same =>
    refine .inr ⟨ps, rfl, rfl, fun _ _ => Iff.rfl, fun i u v hu hv => ?_⟩
    rw [hu] at hv
    cases hv
    exact .same u
  | keyed layout one kids => exact .inr ⟨_, rfl, layout, one, kids⟩

private theorem part_inside {ps : Parts} {i : Nat} {w : Owned} (h : (ps.get? i).join = some w) : i < ps.length := by
  cases e : ps.get? i with
  | none => rw [e] at h; cases h
  | some v => exact get?_lt ps i v e

private theorem part_there {c : Option Owned} {e : PartsKind × Nat} {ks : KindPath} (h : HasKinds c (e :: ks)) :
    ∃ w, c = some w := by
  have first := (has_cons.1 h).1
  cases c with
  | none => cases first
  | some w => exact ⟨w, rfl⟩

/-- A part that one change of the content leaves out is out of the other too. -/
private theorem part_laid {α β γ : Option Owned} {A : Prop} {a : Owned} (out : ¬ A) (ends : ¬ A → (α = none ↔ β = none))
    (laid : ¬ A → (α = none ↔ γ = none)) (ha : β = some a) : ∃ w c, α = some w ∧ γ = some c := by
  cases hw : α with
  | none =>
    rw [(ends out).1 hw] at ha
    cases ha
  | some w =>
    cases hc : γ with
    | none =>
      rw [(laid out).2 hc] at hw
      cases hw
    | some c => exact ⟨w, c, rfl, rfl⟩

/-- The overlay has the kinds that the input and the store both have above a place. -/
theorem overlay_kinds : ∀ (ks : KindPath) {N R : PlaceSet} {o y z x : Owned},
    DiffersAt N R o y → DiffersAt N R o z → MatchedTakes N z x → MatchedRoomy R z x →
      HasKinds (some y) ks → HasKinds (some x) ks → HasKinds (some z) ks
  | [], _, _, _, _, _, _, _, _, _, _, _, _ => has_nil _
  | (k, i) :: ks, N, R, o, y, z, x, ends, laid, takes, roomy, hy, hx => by
    by_cases here : N []
    · have eq : z = x := by
        simpa [Owned.at?] using takes [] here (matched_of_reaches (.nil _)) (.nil _)
      subst z
      exact hx
    obtain ⟨ky, ry⟩ := has_cons.1 hy
    obtain ⟨kx, rx⟩ := has_cons.1 hx
    cases k with
    | tag t =>
      obtain ⟨_, ys, rfl⟩ := kind_agg ky
      obtain ⟨_, xs, rfl⟩ := kind_agg kx
      obtain ⟨os, rfl, len, one, kids⟩ := ends.to_agg.resolve_left here
      obtain ⟨zs, rfl, grows, one', kids'⟩ := laid.from_agg.resolve_left here
      refine has_cons.2 ⟨rfl, ?_⟩
      cases ks with
      | nil => exact has_nil _
      | cons e ks =>
        rw [Option.bind_some, at_part] at ry rx ⊢
        obtain ⟨a, ha⟩ := part_there ry
        obtain ⟨b, hb⟩ := part_there rx
        have ly := part_inside ha
        have lx := part_inside hb
        have lz : i < zs.length := by
          by_cases old : i < os.length
          · rcases grows with e | ⟨_, le⟩ <;> omega
          rcases len with eq | ⟨room, _⟩
          · omega
          have le := roomy [] _ _ _ zs xs room (matched_of_reaches (.nil _)) rfl rfl
          omega
        have first : ∀ hp hq, MatchedStep (.agg hp t zs) (.agg hq t xs) [] i := fun hp hq =>
          ⟨.inl ⟨hp, t, zs, rfl, lz⟩, fun s no => by cases no⟩
        by_cases listed : N [(some t, i)]
        · have e := takes [i] (by rw [tagsTo_agg]; exact listed)
            (fun q j pre => by
              cases q with
              | nil =>
                obtain rfl := (List.cons_prefix_cons.1 pre).1
                exact first _ _
              | cons => simp [List.cons_prefix_cons] at pre) (.one _ _)
          rw [at_part, at_part] at e
          rw [e]
          exact rx
        · obtain ⟨w, c, hw, hc⟩ := part_laid listed (one i) (one' i) ha
          rw [ha] at ry
          rw [hb] at rx
          rw [hc]
          have atC := fun hp => (at_part hp t zs i).trans hc
          have atB := fun hp => (at_part hp t xs i).trans hb
          exact overlay_kinds (e :: ks) (kids i w a hw ha) (kids' i w c hw hc)
            (takes_child takes (first _ _) (atC _) (atB _)) (roomy_child roomy (first _ _) (atC _) (atB _)) ry rx
    | table d =>
      obtain ⟨ys, rfl, ny⟩ := kind_keyed ky
      obtain ⟨xs, rfl, nx⟩ := kind_keyed kx
      obtain ⟨os, rfl, len, one, kids⟩ := ends.to_keyed.resolve_left here
      obtain ⟨zs, rfl, grows, one', kids'⟩ := (from_keyed laid).resolve_left here
      have nz : zs.numbers = d := grows.symm.trans (len.trans ny)
      refine has_cons.2 ⟨congrArg (fun n => some (PartsKind.table n)) nz, ?_⟩
      cases ks with
      | nil => exact has_nil _
      | cons e ks =>
        rw [Option.bind_some, at_entry] at ry rx ⊢
        obtain ⟨a, ha⟩ := part_there ry
        obtain ⟨b, hb⟩ := part_there rx
        have first : MatchedStep (.keyed zs) (.keyed xs) [] i :=
          ⟨.inr ⟨zs, rfl⟩, fun s same => by
            cases same
            exact ⟨xs, rfl, nz.trans nx.symm⟩⟩
        by_cases listed : N [(none, i)]
        · have e := takes [i] listed
            (fun q j pre => by
              cases q with
              | nil =>
                obtain rfl := (List.cons_prefix_cons.1 pre).1
                exact first
              | cons => simp [List.cons_prefix_cons] at pre) (.one _ _)
          rw [at_entry, at_entry] at e
          rw [e]
          exact rx
        · obtain ⟨w, c, hw, hc⟩ := part_laid listed (one i) (one' i) ha
          rw [ha] at ry
          rw [hb] at rx
          rw [hc]
          exact overlay_kinds (e :: ks) (kids i w a hw ha) (kids' i w c hw hc)
            (takes_child takes first ((at_entry zs i).trans hc) ((at_entry xs i).trans hb))
            (roomy_child roomy first ((at_entry zs i).trans hc) ((at_entry xs i).trans hb)) ry rx

/-- The input and the store name a place along one list of kinds, and so does the
overlay, even if the contents differ at other positions of the parameter's referent. -/
theorem HasKinds.overlay {σ : StateSetting} (laws : StateLaws σ) {cs : List ChangedPlace}
    {pj : Bool} {ty : σ.Ty} {ks : KindPath} {o y x : Owned}
    (ok : cs.any ChangedPlace.everyValue = false)
    (ends : DiffersAt (namedAt σ cs pj ty) (roomsAt σ cs pj ty) o y)
    (hy : HasKinds (some y) ks) (hx : HasKinds (some x) ks) :
    HasKinds (some (headerOverlay σ pj o x ty cs)) ks := by
  obtain ⟨takes, roomy⟩ := overlay_matched laws ok pj o x ty
  exact overlay_kinds ks ends (overlay_differs pj o x ty cs) takes roomy hy hx

end Kernel.StateProof.NamedPlaces
