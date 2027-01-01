module

public import Whitefoot.StateProof.Header.OverlayDiffers
public import Whitefoot.StateProof.Header.KeyReach

/-!
# An overlay at listed places (STATE-5, #2128)

The overlay of a content by another at the places of a list differs from it
only at what they name (`overlay_differs`). Along paths with matching
table defaults, it takes the named parts and reserves room for each
listed measure (`overlay_matched`).
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace HeaderPlaces

variable {σ : StateSetting}

/-- The paths used by Stands and Holds have aggregate parents. This
comparison deliberately makes no assertion about an implicit sparse key. -/
def AggregateTakes (N : PlaceSet) (z x : Owned) : Prop :=
  ∀ p, N (tagsTo (some z) p) → Reaches z p → HasAbove x p → z.at? p = x.at? p

def AggregateRoomy (R : PlaceSet) (z x : Owned) : Prop :=
  ∀ p hp hp' t ps qs, R (tagsTo (some z) p) → Reaches z p → z.at? p = some (.agg hp t ps) →
    x.at? p = some (.agg hp' t qs) → qs.length ≤ ps.length

variable {N R : PlaceSet}

theorem AggregateTakes.child {hp : Bool} {t i : Nat} {rs : Parts} {w u x : Owned}
    (h : AggregateTakes N (.agg hp t rs) x) (hw : (rs.get? i).join = some w) (hu : x.at? [i] = some u) :
    AggregateTakes (placesBelow N [(some t, i)]) w u := by
  intro p n r1 r2
  have one := h (i :: p) (by rw [tagsTo_agg, hw]; exact n) (r1.cons hw) (r2.cons hu)
  rw [at_cons, at_part, hw, at_cons, hu] at one
  exact one

theorem AggregateRoomy.child {hp : Bool} {t i : Nat} {rs : Parts} {w u x : Owned}
    (h : AggregateRoomy R (.agg hp t rs) x) (hw : (rs.get? i).join = some w) (hu : x.at? [i] = some u) :
    AggregateRoomy (placesBelow R [(some t, i)]) w u := by
  intro p hp1 hp2 t1 ps qs r r1 h1 h2
  refine h (i :: p) hp1 hp2 t1 ps qs (by rw [tagsTo_agg, hw]; exact r) (r1.cons hw) ?_ ?_
  · rw [at_cons, at_part, hw]
    exact h1
  · rw [at_cons, hu]
    exact h2

/-- What a content has of the other, it keeps. -/
theorem place_kept {h w : Owned} (projected : Bool) (ty : σ.Ty) (c : ChangedPlace) {p : Path} (e : w.at? p = h.at? p) :
    (overlayPlace σ projected w h ty c).at? p = h.at? p := by
  have rooms : ∀ (l : List Path) (x : Owned), x.at? p = h.at? p → (l.foldl (roomFrom h) x).at? p = h.at? p := by
    intro l
    induction l with
    | nil => exact fun _ e => e
    | cons q l ih => exact fun x e => ih _ (room_own e)
  have takes : ∀ (l : List Path) (x : Owned), x.at? p = h.at? p → (l.foldl (takeFrom h) x).at? p = h.at? p := by
    intro l
    induction l with
    | nil => exact fun _ e => e
    | cons q l ih => exact fun x e => ih _ (take_own e)
  exact takes _ _ (rooms _ _ e)

/-- Each table on the path uses the same encoding for absent keys. -/
def CompatibleKeys (w h : Owned) (p : Path) : Prop :=
  ∀ q i, q ++ [i] <+: p → ∀ s, w.at? q = some (.keyed s) →
    ∃ t, h.at? q = some (.keyed t) ∧ s.numbers = t.numbers

/-- A key missing from both enumerations already supplies the same default.
Otherwise the overlay visits the named part. -/
theorem place_takes_key (laws : StateLaws σ) {c : ChangedPlace} (hc : c.everyValue = false)
    {projected : Bool} {ty : σ.Ty} {h w : Owned} {p : Path}
    (named : namedAt σ [c] projected ty (tagsTo (some w) p)) (above : HasAbove h p)
    (reach : ReachesWithKeys w p) (layout : CompatibleKeys w h p) :
    (overlayPlace σ projected w h ty c).at? p = h.at? p := by
  rcases listed_or_equal (h := h) reach layout with listed | eq
  · exact place_takes_compatible laws hc named above reach listed (fun q i pre _ => layout q i pre)
  · exact place_kept projected ty c eq

/-- A part a content has is the other's after a place that names it. -/
theorem place_takes (laws : StateLaws σ) {c : ChangedPlace} (hc : c.everyValue = false) {projected : Bool} {ty : σ.Ty}
    {h w : Owned} {p : Path} (named : namedAt σ [c] projected ty (tagsTo (some w) p)) (r1 : Reaches w p)
    (r2 : HasAbove h p) : (overlayPlace σ projected w h ty c).at? p = h.at? p := by
  apply place_takes_listed laws hc named r2
  intro q pre _
  refine ⟨listed_of_reaches (r1.above pre), ?_⟩
  rcases (r1.above pre).part (h.at? q) with h0 | ⟨set, _⟩
  · exact .inl h0
  · exact .inr set

/-- A slot behind a sequence's own holds nothing after a place is taken, or
what the other holds there. -/
theorem place_vacant {h w : Owned} (projected : Bool) (ty : σ.Ty) (c : ChangedPlace) {x : Path} (hx : w.at? x = none) :
    (overlayPlace σ projected w h ty c).at? x = h.at? x ∨ (overlayPlace σ projected w h ty c).at? x = none := by
  have room : ∀ (y : Owned) (q : Path), y.at? x = h.at? x ∨ y.at? x = none →
      (roomFrom h y q).at? x = h.at? x ∨ (roomFrom h y q).at? x = none := by
    intro y q e
    rcases e with e | e
    · exact .inl (room_own e)
    · refine .inr ?_
      by_cases le : x <+: q
      · rcases roomFrom_cases h y q with e' | ⟨hp, t, ps, n, i, rest, z, rfl, hw, _⟩
        · rw [e', e]
        · obtain ⟨r, hr⟩ := le
          rw [← hr, rel_at?_append, e] at hw
          cases hw
      · rw [room_beside le, e]
  have take : ∀ (y : Owned) (q : Path), y.at? x = h.at? x ∨ y.at? x = none →
      (takeFrom h y q).at? x = h.at? x ∨ (takeFrom h y q).at? x = none := by
    intro y q e
    rcases e with e | e
    · exact .inl (take_own e)
    · rcases takeFrom_cases h y q with e' | ⟨rfl, e'⟩ | ⟨i, rest, z, rfl, hz, e'⟩
      · rw [e']
        exact .inr e
      · rw [e']
        exact .inl rfl
      · rw [e']
        by_cases h1 : i :: rest <+: x
        · exact .inl (at_below (setAt_reads rest i y z _ hz).1 h1)
        · by_cases h2 : x <+: i :: rest
          · obtain ⟨r, hr⟩ := h2
            cases r with
            | nil => exact absurd (by rw [← hr, List.append_nil]; exact List.prefix_refl _) h1
            | cons j r =>
              rw [← hr] at hz
              obtain ⟨a, _, ha, _⟩ := setAt_above x j r y z _ hz
              rw [e] at ha
              cases ha
          · rw [(setAt_reads rest i y z _ hz).2 x h1 h2]
            exact .inr e
  have rooms : ∀ (l : List Path) (y : Owned), y.at? x = h.at? x ∨ y.at? x = none →
      (l.foldl (roomFrom h) y).at? x = h.at? x ∨ (l.foldl (roomFrom h) y).at? x = none := by
    intro l
    induction l with
    | nil => exact fun _ e => e
    | cons q l ih => exact fun y e => ih _ (room y q e)
  have takes : ∀ (l : List Path) (y : Owned), y.at? x = h.at? x ∨ y.at? x = none →
      (l.foldl (takeFrom h) y).at? x = h.at? x ∨ (l.foldl (takeFrom h) y).at? x = none := by
    intro l
    induction l with
    | nil => exact fun _ e => e
    | cons q l ih => exact fun y e => ih _ (take y q e)
  exact takes _ _ (rooms _ _ (.inr hx))

/-- Trace a reachable path back across one overlay, including paths
through sparse tables. A newly reached part outside a replacement is
either already the store's or the final vacant slot of a growth. -/
theorem place_key_reaches {projected : Bool} {ty : σ.Ty} {c : ChangedPlace}
    {h w : Owned} {p : Path} (after : ReachesWithKeys (overlayPlace σ projected w h ty c) p)
    (outside : ¬ namedAt σ [c] projected ty (tagsTo (some w) p)) :
    ReachesWithKeys w p ∨ (overlayPlace σ projected w h ty c).at? p = h.at? p ∨
      ∃ q i, p = q ++ [i] ∧ roomsAt σ [c] projected ty (tagsTo (some w) q) ∧
        w.at? p = none ∧ (overlayPlace σ projected w h ty c).at? p = none := by
  rcases key_reaches_or (w := w) p with r | ⟨q, i, pre, _, stop⟩
  · exact .inl r
  have out : ¬ namedAt σ [c] projected ty (tagsTo (some w) q) := by
    intro here
    obtain ⟨s, eq⟩ := (List.prefix_append q [i]).trans pre
    apply outside
    rw [← eq, tagsTo_append]
    exact named_closed _ _ _ _ _ here
  have d := place_differs (cs := [c]) (List.mem_singleton.2 rfl) (h := h)
    (DiffersAt.same (N := namedAt σ [c] projected ty) (R := roomsAt σ [c] projected ty) w)
  obtain ⟨room, vacant⟩ := new_step d (named_closed _ _ _) out stop (after q i pre)
  rcases place_vacant projected ty c (h := h) vacant with same | empty
  · exact .inr (.inl (at_below same pre))
  obtain ⟨r, hr⟩ := pre
  cases r with
  | nil =>
    rw [List.append_nil] at hr
    subst hr
    exact .inr (.inr ⟨q, i, rfl, room, vacant, empty⟩)
  | cons j r =>
    have next := after (q ++ [i]) j ⟨r, by rw [← hr, List.append_assoc (q ++ [i])]; rfl⟩
    rcases next with ⟨_, _, _, hit, _⟩ | ⟨_, hit⟩ <;> rw [empty] at hit <;> cases hit

/-- A step is in bounds and, when keyed, the incoming table has the same
default. Aggregate parents impose no condition on the incoming content. -/
def MatchedStep (w h : Owned) (q : Path) (i : Nat) : Prop :=
  HasStep w q i ∧ ∀ s, w.at? q = some (.keyed s) →
    ∃ t, h.at? q = some (.keyed t) ∧ s.numbers = t.numbers

def Matched (w h : Owned) (p : Path) : Prop :=
  ∀ q i, q ++ [i] <+: p → MatchedStep w h q i

theorem Matched.reach {w h : Owned} {p : Path} (r : Matched w h p) : ReachesWithKeys w p :=
  fun q i pre => (r q i pre).1

theorem Matched.layout {w h : Owned} {p : Path} (r : Matched w h p) : CompatibleKeys w h p :=
  fun q i pre => (r q i pre).2

theorem matched_of_reaches {w h : Owned} {p : Path} (r : Reaches w p) : Matched w h p := by
  intro q i pre
  refine ⟨.inl (r q i pre), ?_⟩
  intro s at_
  obtain ⟨_, _, _, agg, _⟩ := r q i pre
  rw [agg] at at_
  cases at_

def MatchedTakes (N : PlaceSet) (z x : Owned) : Prop :=
  ∀ p, N (tagsTo (some z) p) → Matched z x p → HasAbove x p → z.at? p = x.at? p

def MatchedRoomy (R : PlaceSet) (z x : Owned) : Prop :=
  ∀ p hp hp' t ps qs, R (tagsTo (some z) p) → Matched z x p → z.at? p = some (.agg hp t ps) →
    x.at? p = some (.agg hp' t qs) → qs.length ≤ ps.length

/-- Isolate the first missing slot or incompatible table on a path. -/
theorem matched_or {w h : Owned} : ∀ p : Path, Matched w h p ∨ ∃ q i, q ++ [i] <+: p ∧ Matched w h q ∧
    ¬ MatchedStep w h q i := by
  have ind : ∀ n (p : Path), p.length = n → Matched w h p ∨ ∃ q i, q ++ [i] <+: p ∧ Matched w h q ∧
      ¬ MatchedStep w h q i := by
    intro n
    induction n with
    | zero =>
      intro p hp
      rw [List.length_eq_zero_iff.1 hp]
      exact .inl (matched_of_reaches (.nil w))
    | succ n ih =>
      intro p hp
      obtain ⟨q, i, rfl⟩ := snoc_of_ne (q := p) (fun h0 => by rw [h0] at hp; cases hp)
      rcases ih q (by simpa using hp) with prior | ⟨q', j, pre, prior⟩
      · by_cases e : MatchedStep w h q i
        · refine .inl fun x j pre => ?_
          obtain ⟨r, hr⟩ := pre
          cases hr' : r with
          | nil =>
            rw [hr', List.append_nil] at hr
            obtain ⟨rfl, e'⟩ := List.append_inj' hr rfl
            cases e'
            exact e
          | cons k r' =>
            refine prior x j ?_
            have := congrArg List.dropLast hr
            rw [List.dropLast_concat, List.dropLast_append_of_ne_nil (by rw [hr']; simp)] at this
            exact ⟨_, this⟩
        · exact .inr ⟨q, i, List.prefix_refl _, prior, e⟩
      · exact .inr ⟨q', j, pre.trans (List.prefix_append _ _), prior⟩
  exact fun p => ind _ p rfl

/-- After one more place of a list is taken, a part the content reaches and the
other has a value directly above is the other's where the place or one before it names the part; and where the
first content did not reach it, the path left it at a sequence the place made
longer. -/
theorem place_reaches (laws : StateLaws σ) {cs : List ChangedPlace} {c : ChangedPlace} (hc : c.everyValue = false)
    {projected : Bool} {ty : σ.Ty} {h w : Owned} (before : MatchedTakes (namedAt σ cs projected ty) w h) {p : Path}
    (r1 : Matched (overlayPlace σ projected w h ty c) h p) (r2 : HasAbove h p) :
    (overlayPlace σ projected w h ty c).at? p = h.at? p ∨ Matched w h p ∨
      ∃ q i, p = q ++ [i] ∧ roomsAt σ [c] projected ty (tagsTo (some w) q) ∧
        ¬ namedAt σ [c] projected ty (tagsTo (some w) q) ∧ ¬ namedAt σ cs projected ty (tagsTo (some w) q) ∧
        w.at? p = none ∧ (overlayPlace σ projected w h ty c).at? p = none := by
  rcases matched_or (w := w) (h := h) p with r | ⟨q, i, pre, r, stop⟩
  · exact .inr (.inl r)
  have le : q <+: p := (List.prefix_append q [i]).trans pre
  by_cases n1 : namedAt σ [c] projected ty (tagsTo (some w) q)
  · exact .inl (at_below (place_takes_key laws hc n1 (r2.above le) r.reach r.layout) le)
  by_cases n2 : namedAt σ cs projected ty (tagsTo (some w) q)
  · exact .inl (at_below (place_kept projected ty c (before q n2 r (r2.above le))) le)
  have d := place_differs (cs := [c]) (List.mem_singleton.2 rfl) (h := h)
    (DiffersAt.same (N := namedAt σ [c] projected ty) (R := roomsAt σ [c] projected ty) w)
  have old : ¬ HasStep w q i := by
    intro hit
    refine stop ⟨hit, ?_⟩
    intro s hs
    have no : ¬ placesBelow (namedAt σ [c] projected ty) (tagsTo (some w) q) [] := by
      simpa [placesBelow] using n1
    rcases d.at_ (named_closed _ _ _) q with n | ⟨empty, _⟩ | ⟨u, v, hu, hv, diff⟩
    · exact absurd n no
    · rw [hs] at empty
      cases empty
    rw [hs] at hu
    cases hu
    cases diff with
    | named n => exact absurd n no
    | same => exact (r1 q i pre).2 s hv
    | keyed same _ _ =>
      obtain ⟨t, ht, eq⟩ := (r1 q i pre).2 _ hv
      exact ⟨t, ht, same.trans eq⟩
  obtain ⟨room, vacant⟩ := new_step d (named_closed _ _ _) n1 old (r1 q i pre).1
  rcases place_vacant projected ty c (h := h) vacant with same | empty
  · exact .inl (at_below same pre)
  obtain ⟨r, hr⟩ := pre
  cases r with
  | nil =>
    rw [List.append_nil] at hr
    subst hr
    exact .inr (.inr ⟨q, i, rfl, room, n1, n2, vacant, empty⟩)
  | cons j r =>
    have next := r1.reach (q ++ [i]) j ⟨r, by rw [← hr, List.append_assoc (q ++ [i])]; rfl⟩
    rcases next with ⟨_, _, _, hit, _⟩ | ⟨_, hit⟩ <;> rw [empty] at hit <;> cases hit

theorem place_takesAt (laws : StateLaws σ) {cs : List ChangedPlace} {c : ChangedPlace}
    (hc : (c :: cs).any ChangedPlace.everyValue = false) {projected : Bool} {ty : σ.Ty} {h w : Owned}
    (before : MatchedTakes (namedAt σ cs projected ty) w h) :
    MatchedTakes (namedAt σ (c :: cs) projected ty) (overlayPlace σ projected w h ty c) h := by
  have plain : ∀ d ∈ c :: cs, d.everyValue = false := fun d hd => Bool.eq_false_iff.2 (List.any_eq_false.1 hc d hd)
  have hc := plain c List.mem_cons_self
  intro p n r1 r2
  have d := place_differs (cs := [c]) (List.mem_singleton.2 rfl) (h := h) (DiffersAt.same (N := namedAt σ [c] projected ty)
    (R := roomsAt σ [c] projected ty) w)
  have either : namedAt σ [c] projected ty (tagsTo (some w) p) ∨ namedAt σ cs projected ty (tagsTo (some w) p) := by
    rcases named_back (named_closed _ _ _) d n with n | ⟨d, hd, rest⟩
    · exact .inl n
    · rcases List.mem_cons.1 hd with eq | hd
      · exact .inl ⟨d, List.mem_singleton.2 eq, rest⟩
      · exact .inr ⟨d, hd, rest⟩
  rcases place_reaches laws hc before r1 r2 with e | r | ⟨q, i, rfl, room, n1, n2, _, _⟩
  · exact e
  · rcases either with n | n
    · exact place_takes_key laws hc n r2 r.reach r.layout
    · exact place_kept projected ty c (before p n r r2)
  · -- The part would be exactly a new slot of the sequence.
    exfalso
    obtain ⟨c', mem, room⟩ := room
    rw [tagsTo_append] at either
    have last : ∀ l : List ChangedPlace, (∀ d ∈ l, d.everyValue = false) →
        ¬ namedAt σ l projected ty (tagsTo (some w) q) →
        ¬ namedAt σ l projected ty (tagsTo (some w) q ++ tagsTo ((some w).bind fun a => a.at? q) [i]) := by
      rintro l plain no ⟨d, hd, s1, s2, e, n⟩
      by_cases h0 : s2 = []
      · subst h0
        rw [List.append_nil] at e
        rw [← e] at n
        exact room_no_part laws (plain d hd) room n
      · obtain ⟨s3, x, rfl⟩ : ∃ s3 x, s2 = s3 ++ [x] :=
          ⟨s2.dropLast, s2.getLast h0, (List.dropLast_concat_getLast h0).symm⟩
        rw [← List.append_assoc] at e
        obtain ⟨e, _⟩ := List.append_inj' e rfl
        exact no ⟨d, hd, s1, s3, e, n⟩
    rcases either with n | n
    · exact last _ (fun d hd => by rw [List.mem_singleton.1 hd]; exact hc) n1 n
    · exact last _ (fun d hd => plain d (List.mem_cons_of_mem _ hd)) n2 n

/-- The content has at the path what the other has, or a sequence of at least
that many parts. -/
def LongAt (h : Owned) (p : Path) (hp : Bool) (t n : Nat) (x : Owned) : Prop :=
  x.at? p = h.at? p ∨ ∃ ps, x.at? p = some (.agg hp t ps) ∧ n ≤ ps.length

/-- At a sparse slot the only nonempty aggregate is a Some payload. -/
private theorem sparse_aggregate {s : Sparse} {i t : Nat} {hp : Bool} {ps : Parts}
    (read : s.get i = some (.agg hp t ps)) : hp = false ∧ (t = 1 ∨ ps = .nil) := by
  unfold Sparse.get at read
  cases cell : s.find? i with
  | none =>
    rw [cell] at read
    cases layout : s.numbers with
    | map b =>
      rw [layout] at read
      cases b <;> simp only [Sparse.unpack, Sparse.absent, Bool.false_eq_true, ↓reduceIte] at read
      · cases read
        exact ⟨rfl, .inr rfl⟩
      · cases read
    | filled w =>
      rw [layout] at read
      simp only [Sparse.unpack, Sparse.absent, Option.some.injEq, Owned.agg.injEq] at read
      obtain ⟨rfl, rfl, rfl⟩ := read
      exact ⟨rfl, .inl rfl⟩
  | some r =>
    rw [cell] at read
    by_cases empty : r = .nil
    · subst r
      cases read
    rw [Sparse.unpack_present empty] at read
    rcases Sparse.present_cases s.numbers r with e | ⟨e, _⟩ <;> rw [e] at read <;> cases read <;> simp

/-- The overlay can reserve a nonempty sequence here whenever growth is
needed. The property survives a reservation elsewhere by room_part. -/
def RoomFits (x : Owned) (p : Path) (hp : Bool) (t : Nat) : Prop :=
  ∀ r : Parts, r ≠ .nil → (x.setAt p (some (.agg hp t r))).isSome = true

theorem room_fits {w h : Owned} {p : Path} {hp hp' : Bool} {t : Nat} {ps qs : Parts}
    (hw : w.at? p = some (.agg hp t ps)) (hh : h.at? p = some (.agg hp' t qs))
    (reach : ReachesWithKeys w p) (layout : CompatibleKeys w h p)
    (ne : p ≠ []) (lt : ps.length < qs.length) : RoomFits w p hp t := by
  obtain ⟨q, i, rfl⟩ := snoc_of_ne ne
  intro r nonempty
  refine (setAt_isSome q w i _).2 ?_
  rcases reach q i (List.prefix_refl _) with ⟨_, _, _, at_, bound⟩ | ⟨s, at_⟩
  · exact ⟨_, at_, setAt_lt bound _⟩
  obtain ⟨u, hu, _⟩ := layout q i (List.prefix_refl _) s at_
  rw [rel_at?_append, at_, Option.bind_some, at_keyed] at hw
  rw [rel_at?_append, hu, Option.bind_some, at_keyed] at hh
  obtain ⟨rfl, _⟩ := sparse_aggregate hw
  obtain ⟨_, tag | empty⟩ := sparse_aggregate hh
  · subst t
    refine ⟨_, at_, ?_⟩
    change (s.set? i (some (.agg false 1 r))).isSome = true
    simp [Sparse.set?, Sparse.pack_some nonempty]
  · subst qs
    exact absurd lt (Nat.not_lt_zero _)

/-- A sequence as long as the other's stays so, and a listed window's becomes
so. -/
theorem place_long {h w : Owned} (projected : Bool) (ty : σ.Ty) (c : ChangedPlace) {p : Path} {hp hp' hp1 : Bool} {t : Nat}
    {ps qs : Parts} (hw : w.at? p = some (.agg hp t ps)) (hh : h.at? p = some (.agg hp' t qs))
    (fits : p ≠ [] → ps.length < qs.length → RoomFits w p hp t)
    (long : qs.length ≤ ps.length ∨ (p ∈ c.roomsIn σ projected w ty (h.storedKeys (h.size + 1)) ∧ p ≠ [])) {rs : Parts}
    (hz : (overlayPlace σ projected w h ty c).at? p = some (.agg hp1 t rs)) : qs.length ≤ rs.length := by
  have shaped : ∀ {x y : Owned}, shapeAt (some y) p = shapeAt (some x) p → ∀ {ps : Parts}, x.at? p = some (.agg hp t ps) →
      ∃ ps', y.at? p = some (.agg hp t ps') ∧ ps'.length = ps.length := by
    intro x y e ps hx
    rw [CallWrites.shapeAt_some, CallWrites.shapeAt_some, hx] at e
    obtain ⟨u, hu, e⟩ := Option.map_eq_some_iff.1 e
    cases u with
    | agg hp' t' ps' =>
      simp only [Owned.shape, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨heap, tag, len⟩ := e
      subst hp' t'
      exact ⟨ps', hu, len⟩
    | _ => simp [Owned.shape] at e
  have roomLong : ∀ (x : Owned) (q : Path), LongAt h p hp t qs.length x → LongAt h p hp t qs.length (roomFrom h x q) := by
    rintro x q (e | ⟨ps, e, l⟩)
    · exact .inl (room_own e)
    · by_cases e' : p = q
      · subst e'
        have same : roomFrom h x p = x := by
          unfold roomFrom
          rw [e, hh]
          exact ite_eq_right fun hc => absurd hc.2 (by omega)
        exact .inr ⟨ps, by rw [same]; exact e, l⟩
      · obtain ⟨ps', h1, h2⟩ := shaped (room_shape e') e
        exact .inr ⟨ps', h1, by omega⟩
  have takeLong : ∀ (x : Owned) (q : Path), LongAt h p hp t qs.length x → LongAt h p hp t qs.length (takeFrom h x q) := by
    rintro x q (e | ⟨ps, e, l⟩)
    · exact .inl (take_own e)
    · by_cases e' : q <+: p
      · rcases takeFrom_cases h x q with e1 | ⟨rfl, e1⟩ | ⟨i, rest, z, rfl, hz, e1⟩
        · rw [e1]
          exact .inr ⟨ps, e, l⟩
        · rw [e1]
          exact .inl rfl
        · rw [e1]
          exact .inl (at_below (setAt_reads rest i x z _ hz).1 e')
      · obtain ⟨ps', h1, h2⟩ := shaped (take_shape e') e
        exact .inr ⟨ps', h1, by omega⟩
  let pending := fun x : Owned => ∃ a, x.at? p = some (.agg hp t a) ∧ a.length = ps.length ∧ RoomFits x p hp t
  have grown : p ≠ [] → ∀ x : Owned, pending x → LongAt h p hp t qs.length (roomFrom h x p) := by
    rintro ne x ⟨ps, e, _, can⟩
    by_cases l : qs.length ≤ ps.length
    · exact roomLong x p (.inr ⟨ps, e, l⟩)
    have nonempty : ps.withRoom (qs.length - ps.length) ≠ .nil := by
      intro empty
      have len := withRoom_length (qs.length - ps.length) ps
      rw [empty] at len
      change 0 = _ at len
      omega
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (can _ nonempty)
    refine .inr ⟨ps.withRoom (qs.length - ps.length), ?_, by rw [withRoom_length]; omega⟩
    have made : roomFrom h x p = z := by
      unfold roomFrom
      rw [e, hh]
      exact (ite_eq_left ⟨rfl, Nat.lt_of_not_le l⟩).trans (by rw [hz]; rfl)
    rw [made]
    cases p with
    | nil => exact absurd rfl ne
    | cons i rest => exact (setAt_reads rest i x z _ hz).1
  have rooms : ∀ (l : List Path) (x : Owned), LongAt h p hp t qs.length x → LongAt h p hp t qs.length (l.foldl (roomFrom h) x) := by
    intro l
    induction l with
    | nil => exact fun _ e => e
    | cons q l ih => exact fun x e => ih _ (roomLong x q e)
  have takes : ∀ (l : List Path) (x : Owned), LongAt h p hp t qs.length x → LongAt h p hp t qs.length (l.foldl (takeFrom h) x) := by
    intro l
    induction l with
    | nil => exact fun _ e => e
    | cons q l ih => exact fun x e => ih _ (takeLong x q e)
  have reached : p ≠ [] → ∀ (l : List Path) (x : Owned), p ∈ l → pending x → LongAt h p hp t qs.length (l.foldl (roomFrom h) x) := by
    intro ne l
    induction l with
    | nil => exact fun _ mem => nomatch mem
    | cons q l ih =>
      intro x mem e
      by_cases e' : p = q
      · subst e'
        exact rooms l _ (grown ne x e)
      · obtain ⟨a, at_, len, can⟩ := e
        obtain ⟨b, hb, same⟩ := shaped (room_shape (h := h) e') at_
        exact ih _ ((List.mem_cons.1 mem).resolve_left e')
          ⟨b, hb, same.trans len, fun r hr => room_part (can r hr)⟩
  have after : LongAt h p hp t qs.length (overlayPlace σ projected w h ty c) := by
    refine takes _ _ ?_
    rcases long with l | ⟨mem, ne⟩
    · exact rooms _ _ (.inr ⟨ps, hw, l⟩)
    · by_cases le : qs.length ≤ ps.length
      · exact rooms _ _ (.inr ⟨ps, hw, le⟩)
      · exact reached ne _ _ mem ⟨ps, hw, rfl, fits ne (Nat.lt_of_not_le le)⟩
  rcases after with e | ⟨ps', e, l⟩
  · rw [hz, hh] at e
    cases e
    exact Nat.le_refl _
  · rw [hz] at e
    cases e
    exact l

/-- A window whose measure is a word has its slots beside it. -/
theorem rooms_ne_nil (laws : StateLaws σ) {c : ChangedPlace} {projected : Bool} {ty : σ.Ty} {s : Tagged}
    (h : FromEach σ (TagRooms σ c) c projected ty s) : s ≠ [] := by
  obtain ⟨_, w, _, b, _, _, _, _, ne, rfl⟩ := room_window laws h
  exact fun h0 => ne (List.append_eq_nil_iff.1 h0).2

/-- A listed measure provides room even below a sparse entry. If a key
is absent on both sides the two sequences already agree. -/
theorem place_room_key (laws : StateLaws σ) {projected : Bool} {ty : σ.Ty} {c : ChangedPlace}
    {w h : Owned} {p : Path} {hp hp' hp1 : Bool} {t : Nat} {ps qs rs : Parts}
    (hw : w.at? p = some (.agg hp t ps)) (hh : h.at? p = some (.agg hp' t qs))
    (reach : ReachesWithKeys w p) (layout : CompatibleKeys w h p)
    (room : qs.length ≤ ps.length ∨ FromEach σ (TagRooms σ c) c projected ty (tagsTo (some w) p))
    (hz : (overlayPlace σ projected w h ty c).at? p = some (.agg hp1 t rs)) :
    qs.length ≤ rs.length := by
  refine place_long projected ty c hw hh (room_fits hw hh reach layout) ?_ hz
  rcases room with le | named
  · exact .inl le
  rcases listed_or_equal (h := h) reach layout with listed | eq
  · refine .inr ⟨named_roomsIn laws named listed, fun empty => rooms_ne_nil laws named ?_⟩
    rw [empty]
    rfl
  · rw [hw, hh] at eq
    cases eq
    exact .inl (Nat.le_refl _)

theorem place_roomy (laws : StateLaws σ) {cs : List ChangedPlace} {c : ChangedPlace}
    (hc : (c :: cs).any ChangedPlace.everyValue = false) {projected : Bool} {ty : σ.Ty} {h w : Owned}
    (takes : MatchedTakes (namedAt σ cs projected ty) w h) (before : MatchedRoomy (roomsAt σ cs projected ty) w h) :
    MatchedRoomy (roomsAt σ (c :: cs) projected ty) (overlayPlace σ projected w h ty c) h := by
  have hc := Bool.eq_false_iff.2 (List.any_eq_false.1 hc c List.mem_cons_self)
  intro p hp hp' t rs qs room r1 hz hh
  have r2 : HasAbove h p := .of_value hh
  have same : (overlayPlace σ projected w h ty c).at? p = h.at? p → qs.length ≤ rs.length := fun e => by
    rw [hz, hh] at e
    cases e
    exact Nat.le_refl _
  rcases place_reaches laws hc takes r1 r2 with e | r | ⟨_, _, _, _, _, _, _, e⟩
  · exact same e
  · have d := place_differs (cs := [c]) (List.mem_singleton.2 rfl) (h := h) (DiffersAt.same (N := namedAt σ [c] projected ty)
      (R := roomsAt σ [c] projected ty) w)
    by_cases n : namedAt σ [c] projected ty (tagsTo (some w) p)
    · exact same (place_takes_key laws hc n r2 r.reach r.layout)
    have room := (named_back (named_closed _ _ _) d room).resolve_left n
    obtain ⟨ps, hw⟩ : ∃ ps, w.at? p = some (.agg hp t ps) := by
      rcases d.at_ (named_closed _ _ _) p with h | ⟨_, h2⟩ | ⟨u, v, h1, h2, d⟩
      · exact absurd (by simpa [placesBelow] using h) n
      · rw [hz] at h2
        cases h2
      · rw [hz] at h2
        cases h2
        rcases d.to_agg with h | ⟨ps, rfl, _⟩
        · exact absurd (by simpa [placesBelow] using h) n
        · exact ⟨ps, h1⟩
    refine place_room_key laws hw hh r.reach r.layout ?_ hz
    obtain ⟨d', hd, atRoom⟩ := room
    rcases List.mem_cons.1 hd with eq | hd
    · subst d'
      exact .inr atRoom
    · exact .inl (before p hp hp' t ps qs ⟨d', hd, atRoom⟩ r hw hh)
  · rw [hz] at e
    cases e

/-- The overlay holds the other content's parts at the places listed, and its
sequences are as long where a measure is listed. -/
theorem overlay_matched (laws : StateLaws σ) {cs : List ChangedPlace} (hc : cs.any ChangedPlace.everyValue = false)
    (projected : Bool) (o h : Owned) (ty : σ.Ty) :
    MatchedTakes (namedAt σ cs projected ty) (headerOverlay σ projected o h ty cs) h ∧
      MatchedRoomy (roomsAt σ cs projected ty) (headerOverlay σ projected o h ty cs) h := by
  have plain : ∀ d ∈ cs, d.everyValue = false := fun d hd => Bool.eq_false_iff.2 (List.any_eq_false.1 hc d hd)
  have all : ∀ (l done : List ChangedPlace) (w : Owned), (∀ d ∈ l ++ done, d.everyValue = false) →
      MatchedTakes (namedAt σ done projected ty) w h → MatchedRoomy (roomsAt σ done projected ty) w h →
      MatchedTakes (namedAt σ (l ++ done) projected ty) (headerOverlay σ projected w h ty l) h ∧
        MatchedRoomy (roomsAt σ (l ++ done) projected ty) (headerOverlay σ projected w h ty l) h := by
    intro l
    induction l with
    | nil => exact fun _ _ _ h1 h2 => ⟨h1, h2⟩
    | cons c l ih =>
      intro done w plain h1 h2
      have ok : (c :: done).any ChangedPlace.everyValue = false := List.any_eq_false.2 fun d hd => Bool.eq_false_iff.1 (by
        refine plain d ?_
        rcases List.mem_cons.1 hd with rfl | hd
        · exact List.mem_append_left _ List.mem_cons_self
        · exact List.mem_append_right _ hd)
      obtain ⟨h3, h4⟩ := ih (c :: done) (overlayPlace σ projected w h ty c) (fun d hd => plain d (by
        rcases List.mem_append.1 hd with hd | hd
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ hd)
        · rcases List.mem_cons.1 hd with rfl | hd
          · exact List.mem_append_left _ List.mem_cons_self
          · exact List.mem_append_right _ hd)) (place_takesAt laws ok h1) (place_roomy laws ok h1 h2)
      have order : ∀ d, d ∈ l ++ c :: done ↔ d ∈ c :: l ++ done := fun d => by
        simp only [List.mem_append, List.mem_cons]
        constructor
        · rintro (h | h | h)
          · exact .inl (.inr h)
          · exact .inl (.inl h)
          · exact .inr h
        · rintro ((h | h) | h)
          · exact .inr (.inl h)
          · exact .inl h
          · exact .inr (.inr h)
      refine ⟨fun p n => h3 p ?_, fun p hp hp' t ps qs n => h4 p hp hp' t ps qs ?_⟩
      · obtain ⟨d, hd, n⟩ := n
        exact ⟨d, (order d).2 hd, n⟩
      · obtain ⟨d, hd, n⟩ := n
        exact ⟨d, (order d).2 hd, n⟩
  have := all cs [] o (by simpa using plain) (fun p ⟨_, hd, _⟩ => nomatch hd) (fun p _ _ _ _ _ ⟨_, hd, _⟩ => nomatch hd)
  rw [List.append_nil] at this
  exact this

/-- Ordinary paths never need a key comparison. -/
theorem overlay_aggregate (laws : StateLaws σ) {cs : List ChangedPlace} (hc : cs.any ChangedPlace.everyValue = false)
    (projected : Bool) (o h : Owned) (ty : σ.Ty) :
    AggregateTakes (namedAt σ cs projected ty) (headerOverlay σ projected o h ty cs) h ∧
      AggregateRoomy (roomsAt σ cs projected ty) (headerOverlay σ projected o h ty cs) h := by
  obtain ⟨takes, rooms⟩ := overlay_matched laws hc projected o h ty
  exact ⟨fun p n r => takes p n (matched_of_reaches r),
    fun p hp hp' t ps qs n r => rooms p hp hp' t ps qs n (matched_of_reaches r)⟩

end HeaderPlaces
end StateProof
end Kernel
