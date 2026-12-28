import Whitefoot.StateProof.Header.Names

/-!
# An overlay at listed places (STATE-5, #2128)

The overlay of a content by another at the places of a list differs from it
only at what they name (`overlay_differs`). It holds the other's parts
there and has sequences at least as long as the other's where a measure
is listed (`overlay_takes`).
-/

namespace Kernel
namespace StateProof
namespace HeaderPlaces

variable {σ : StateSetting}

/-! ## It differs from the content only there -/

theorem take_differs {N R : PlaceSet} {h o w : Owned} {q : Path} (d : DiffersAt N R o w)
    (named : N (tagsTo (some o) q)) : DiffersAt N R o (takeFrom h w q) := by
  cases q with
  | nil => exact .named named
  | cons i rest =>
    unfold takeFrom
    split
    · next hc =>
      show DiffersAt N R o ((w.setAt (i :: rest) (h.at? (i :: rest))).getD w)
      cases hs : w.setAt (i :: rest) (h.at? (i :: rest)) with
      | none => exact d
      | some z => exact d.write named hs (Bool.and_eq_true_iff.1 hc).2
    · exact d

theorem room_differs {N R : PlaceSet} (closed : ∀ r s, N r → N (r ++ s)) {h o w : Owned} {q : Path}
    (d : DiffersAt N R o w) (named : N (tagsTo (some o) q) ∨ R (tagsTo (some o) q)) :
    DiffersAt N R o (roomFrom h w q) := by
  unfold roomFrom
  split
  · next hp t ps hp' t' qs hw hh =>
    split
    · next hc =>
      cases hs : w.setAt q (some (.agg hp t (ps.withRoom (qs.length - ps.length)))) with
      | none => exact d
      | some z => exact d.grow closed named hw hs hc.2.2
    · exact d
  · exact d

/-- A path of one content that a list names is named by its tags in another
that differs only at what the list names. -/
theorem named_back {N R M : PlaceSet} (closed : ∀ r s, N r → N (r ++ s)) {o w : Owned} (d : DiffersAt N R o w) {p : Path}
    (h : M (tagsTo (some w) p)) : N (tagsTo (some o) p) ∨ M (tagsTo (some o) p) :=
  (d.tags closed p).imp id fun e => by rw [e]; exact h

theorem place_differs {cs : List ChangedPlace} {c : ChangedPlace} (hc : c ∈ cs) {projected : Bool} {ty : σ.Ty}
    {h o w : Owned} (d : DiffersAt (namedAt σ cs projected ty) (roomsAt σ cs projected ty) o w) :
    DiffersAt (namedAt σ cs projected ty) (roomsAt σ cs projected ty) o (overlayPlace σ projected w h ty c) := by
  have closed := named_closed cs projected ty
  have rooms : ∀ (l : List Path) (x : Owned),
      (∀ q ∈ l, namedAt σ cs projected ty (tagsTo (some o) q) ∨ roomsAt σ cs projected ty (tagsTo (some o) q)) →
      DiffersAt (namedAt σ cs projected ty) (roomsAt σ cs projected ty) o x →
      DiffersAt (namedAt σ cs projected ty) (roomsAt σ cs projected ty) o (l.foldl (roomFrom h) x) := by
    intro l
    induction l with
    | nil => exact fun _ _ d => d
    | cons q l ih =>
      exact fun x all d => ih _ (fun q hq => all q (List.mem_cons_of_mem _ hq))
        (room_differs closed d (all q List.mem_cons_self))
  have takes : ∀ (l : List Path) (x : Owned), (∀ q ∈ l, namedAt σ cs projected ty (tagsTo (some o) q)) →
      DiffersAt (namedAt σ cs projected ty) (roomsAt σ cs projected ty) o x →
      DiffersAt (namedAt σ cs projected ty) (roomsAt σ cs projected ty) o (l.foldl (takeFrom h) x) := by
    intro l
    induction l with
    | nil => exact fun _ _ d => d
    | cons q l ih =>
      exact fun x all d => ih _ (fun q hq => all q (List.mem_cons_of_mem _ hq)) (take_differs d (all q List.mem_cons_self))
  refine takes _ _ (fun q hq => ?_) (rooms _ _ (fun q hq => ?_) d)
  · exact (named_back closed d (partsIn_named hc hq)).elim id id
  · exact named_back closed d (roomsIn_named hc hq)

/-- An overlay differs from the content it is laid over only at what the
places name, with room where a measure is one. -/
theorem overlay_differs (projected : Bool) (o h : Owned) (ty : σ.Ty) (cs : List ChangedPlace) :
    DiffersAt (namedAt σ cs projected ty) (roomsAt σ cs projected ty) o (headerOverlay σ projected o h ty cs) := by
  have all : ∀ (l : List ChangedPlace) (w : Owned), (∀ c ∈ l, c ∈ cs) →
      DiffersAt (namedAt σ cs projected ty) (roomsAt σ cs projected ty) o w →
      DiffersAt (namedAt σ cs projected ty) (roomsAt σ cs projected ty) o (headerOverlay σ projected w h ty l) := by
    intro l
    induction l with
    | nil => exact fun _ _ d => d
    | cons c l ih =>
      exact fun w sub d => ih _ (fun c hc => sub c (List.mem_cons_of_mem _ hc))
        (place_differs (sub c List.mem_cons_self) d)
  exact all cs o (fun _ hc => hc) (.same o)

/-! ## And holds the other's parts there -/

theorem place_laid (h w : Owned) (projected : Bool) (ty : σ.Ty) (c : ChangedPlace) :
    Laid h w (overlayPlace σ projected w h ty c) (c.partsIn σ projected w ty) (c.roomsIn σ projected w ty) :=
  Laid.takes (c.partsIn σ projected w ty) [] _
    (Laid.rooms (c.roomsIn σ projected w ty) [] w (Laid.start h w))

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

/-- A part a content has is the other's after a place that names it. -/
theorem place_takes (laws : StateLaws σ) {c : ChangedPlace} (hc : c.everyValue = false) {projected : Bool} {ty : σ.Ty}
    {h w : Owned} {p : Path} (named : namedAt σ [c] projected ty (tagsTo (some w) p)) (r1 : Reaches w p)
    (r2 : Reaches h p) : (overlayPlace σ projected w h ty c).at? p = h.at? p := by
  obtain ⟨c', mem, s1, s2, e, n⟩ := named
  rw [List.mem_singleton.1 mem] at n
  obtain ⟨p1, p2, rfl, rfl, _⟩ := tags_split e
  have r1 := r1.above (List.prefix_append p1 p2)
  have r2 := r2.above (List.prefix_append p1 p2)
  refine at_below ((place_laid h w projected ty c).own p1 (named_partsIn laws hc n r1) ?_) (List.prefix_append p1 p2)
  rcases r1.part (h.at? p1) with h0 | ⟨h1, _, h3⟩
  · exact .inl h0
  · rcases r2.part none with h0 | ⟨_, h2, _⟩
    · exact .inl h0
    · exact .inr ⟨h1, h2, h3⟩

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

/-- A path that a content does not reach leaves it at some sequence. -/
theorem reaches_or {w : Owned} : ∀ p : Path, Reaches w p ∨ ∃ q i, q ++ [i] <+: p ∧ Reaches w q ∧
    ¬ ∃ hp t ps, w.at? q = some (.agg hp t ps) ∧ i < ps.length := by
  have ind : ∀ n (p : Path), p.length = n → Reaches w p ∨ ∃ q i, q ++ [i] <+: p ∧ Reaches w q ∧
      ¬ ∃ hp t ps, w.at? q = some (.agg hp t ps) ∧ i < ps.length := by
    intro n
    induction n with
    | zero =>
      intro p hp
      rw [List.length_eq_zero_iff.1 hp]
      exact .inl (.nil w)
    | succ n ih =>
      intro p hp
      obtain ⟨q, i, rfl⟩ := snoc_of_ne (q := p) (fun h0 => by rw [h0] at hp; cases hp)
      rcases ih q (by simpa using hp) with h | ⟨q', j, pre, h⟩
      · by_cases e : ∃ hp t ps, w.at? q = some (.agg hp t ps) ∧ i < ps.length
        · refine .inl fun x j pre => ?_
          obtain ⟨r, hr⟩ := pre
          cases hr' : r with
          | nil =>
            rw [hr', List.append_nil] at hr
            obtain ⟨rfl, e'⟩ := List.append_inj' hr rfl
            cases e'
            exact e
          | cons k r' =>
            refine h x j ?_
            have := congrArg List.dropLast hr
            rw [List.dropLast_concat, List.dropLast_append_of_ne_nil (by rw [hr']; simp)] at this
            exact ⟨_, this⟩
        · exact .inr ⟨q, i, List.prefix_refl _, h, e⟩
      · exact .inr ⟨q', j, pre.trans (List.prefix_append _ _), h⟩
  exact fun p => ind _ p rfl

/-- After one more place of a list is taken, a part both contents reach is
the other's where the place or one before it names the part; and where the
first content did not reach it, the path left it at a sequence the place made
longer. -/
theorem place_reaches (laws : StateLaws σ) {cs : List ChangedPlace} {c : ChangedPlace} (hc : c.everyValue = false)
    {projected : Bool} {ty : σ.Ty} {h w : Owned} (before : TakesAt (namedAt σ cs projected ty) w h) {p : Path}
    (r1 : Reaches (overlayPlace σ projected w h ty c) p) (r2 : Reaches h p) :
    (overlayPlace σ projected w h ty c).at? p = h.at? p ∨ Reaches w p ∨
      ∃ q i, p = q ++ [i] ∧ roomsAt σ [c] projected ty (tagsTo (some w) q) ∧
        ¬ namedAt σ [c] projected ty (tagsTo (some w) q) ∧ ¬ namedAt σ cs projected ty (tagsTo (some w) q) ∧
        w.at? p = none ∧ (overlayPlace σ projected w h ty c).at? p = none := by
  rcases reaches_or (w := w) p with r | ⟨q, i, pre, r, stop⟩
  · exact .inr (.inl r)
  have le : q <+: p := (List.prefix_append q [i]).trans pre
  by_cases n1 : namedAt σ [c] projected ty (tagsTo (some w) q)
  · exact .inl (at_below (place_takes laws hc n1 r (r2.above le)) le)
  by_cases n2 : namedAt σ cs projected ty (tagsTo (some w) q)
  · exact .inl (at_below (place_kept projected ty c (before q n2 r (r2.above le))) le)
  obtain ⟨hp, t, ps', at_, below⟩ := r1 q i pre
  have d := place_differs (cs := [c]) (List.mem_singleton.2 rfl) (h := h) (DiffersAt.same (N := namedAt σ [c] projected ty)
    (R := roomsAt σ [c] projected ty) w)
  rcases d.at_ (named_closed _ _ _) q with n | ⟨_, h2⟩ | ⟨u, v, h1, h2, d⟩
  · exact absurd (by simpa [placesBelow] using n) n1
  · rw [at_] at h2
    cases h2
  · rw [at_] at h2
    cases h2
    rcases d.to_agg with n | ⟨ps, rfl, len, _⟩
    · exact absurd (by simpa [placesBelow] using n) n1
    have short : ps.length ≤ i := Nat.le_of_not_lt fun lt => stop ⟨hp, t, ps, h1, lt⟩
    rcases len with len | ⟨room, _⟩
    · omega
    have none_ : w.at? (q ++ [i]) = none := by
      rw [rel_at?_append, h1, Option.bind_some, at_part]
      cases hg : ps.get? i with
      | none => rfl
      | some o =>
        have := get?_lt ps i o hg
        omega
    rcases place_vacant projected ty c (h := h) none_ with e | e
    · exact .inl (at_below e pre)
    obtain ⟨r, hr⟩ := pre
    cases r with
    | nil =>
      rw [List.append_nil] at hr
      subst hr
      exact .inr (.inr ⟨q, i, rfl, by simpa [placesBelow] using room, n1, n2, none_, e⟩)
    | cons j r =>
      obtain ⟨_, _, _, h3, _⟩ := r1 (q ++ [i]) j ⟨r, by rw [← hr, List.append_assoc (q ++ [i])]; rfl⟩
      rw [e] at h3
      cases h3

theorem place_takesAt (laws : StateLaws σ) {cs : List ChangedPlace} {c : ChangedPlace}
    (hc : (c :: cs).any ChangedPlace.everyValue = false) {projected : Bool} {ty : σ.Ty} {h w : Owned}
    (before : TakesAt (namedAt σ cs projected ty) w h) :
    TakesAt (namedAt σ (c :: cs) projected ty) (overlayPlace σ projected w h ty c) h := by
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
    · exact place_takes laws hc n r r2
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

/-- The same of a sequence of any length, inside no map. -/
def SomeAt (h : Owned) (p : Path) (hp : Bool) (t : Nat) (x : Owned) : Prop :=
  x.at? p = h.at? p ∨ ∃ ps, x.at? p = some (.agg hp t ps) ∧ x.unmapped p = true

/-- A sequence as long as the other's stays so, and a listed window's becomes
so. -/
theorem place_long {h w : Owned} (projected : Bool) (ty : σ.Ty) (c : ChangedPlace) {p : Path} {hp hp' hp1 : Bool} {t : Nat}
    {ps qs : Parts} (hw : w.at? p = some (.agg hp t ps)) (hh : h.at? p = some (.agg hp' t qs)) (plain : w.unmapped p = true)
    (long : qs.length ≤ ps.length ∨ (p ∈ c.roomsIn σ projected w ty ∧ p ≠ [])) {rs : Parts}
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
          exact ite_eq_right fun hc => absurd hc.2.1 (by omega)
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
  have roomSome : ∀ (x : Owned) (q : Path), SomeAt h p hp t x → SomeAt h p hp t (roomFrom h x q) := by
    rintro x q (e | ⟨ps, e, u⟩)
    · exact .inl (room_own e)
    · by_cases e' : p = q
      · subst e'
        rcases roomFrom_cases h x p with e1 | ⟨hp1, t1, ps1, n, i, rest, z, rfl, hx, _, hz, e1⟩
        · rw [e1]
          exact .inr ⟨ps, e, u⟩
        · rw [e] at hx
          cases hx
          exact .inr ⟨_, by rw [e1]; exact (setAt_reads rest i x z _ hz).1, room_unmapped u⟩
      · obtain ⟨ps', h1, _⟩ := shaped (room_shape e') e
        exact .inr ⟨ps', h1, room_unmapped u⟩
  have grown : p ≠ [] → ∀ x : Owned, SomeAt h p hp t x → LongAt h p hp t qs.length (roomFrom h x p) := by
    rintro ne x (e | ⟨ps, e, u⟩)
    · exact .inl (room_own e)
    · by_cases l : qs.length ≤ ps.length
      · exact roomLong x p (.inr ⟨ps, e, l⟩)
      obtain ⟨z, hz⟩ : ∃ z, x.setAt p (some (.agg hp t (ps.withRoom (qs.length - ps.length)))) = some z := by
        obtain ⟨q, i, rfl⟩ := snoc_of_ne ne
        have e' := e
        rw [rel_at?_append] at e'
        obtain ⟨u', hu, hi⟩ := Option.bind_eq_some_iff.1 e'
        refine Option.isSome_iff_exists.1 ((setAt_isSome q x i _).2 ⟨u', hu, ?_⟩)
        cases u' with
        | agg hp1 t1 ps1 =>
          refine setAt_lt ?_ _
          rw [at_part] at hi
          cases hg : ps1.get? i with
          | none =>
            rw [hg] at hi
            cases hi
          | some o => exact get?_lt ps1 i o hg
        | keyed m => exact absurd hu (unmapped_iff.1 u q [i] rfl (by simp) m)
        | _ => simp [Owned.at?] at hi
      refine .inr ⟨ps.withRoom (qs.length - ps.length), ?_, by rw [withRoom_length]; omega⟩
      have made : roomFrom h x p = z := by
        unfold roomFrom
        rw [e, hh]
        exact (ite_eq_left ⟨rfl, Nat.lt_of_not_le l, u⟩).trans (by rw [hz]; rfl)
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
  have reached : p ≠ [] → ∀ (l : List Path) (x : Owned), p ∈ l → SomeAt h p hp t x → LongAt h p hp t qs.length (l.foldl (roomFrom h) x) := by
    intro ne l
    induction l with
    | nil => exact fun _ mem => nomatch mem
    | cons q l ih =>
      intro x mem e
      by_cases e' : p = q
      · subst e'
        exact rooms l _ (grown ne x e)
      · exact ih _ ((List.mem_cons.1 mem).resolve_left e') (roomSome x q e)
  have after : LongAt h p hp t qs.length (overlayPlace σ projected w h ty c) := by
    refine takes _ _ ?_
    rcases long with l | ⟨mem, ne⟩
    · exact rooms _ _ (.inr ⟨ps, hw, l⟩)
    · exact reached ne _ _ mem (.inr ⟨ps, hw, plain⟩)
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
  obtain ⟨_, s1, t, r, _, own, rfl, _⟩ := fromEach_site h
  cases own with
  | @room s b t' m w q hw hr own he hm hb =>
    intro h0
    have h1 : b = [] := (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 h0).2).2
    rw [h1] at hb
    obtain ⟨el, he⟩ := Option.isSome_iff_exists.1 he
    have apart := laws.slots_beside t' el w (some m) 0 he q (List.mem_append_left _ (by
      show _ ∈ (σ.measurePath t' w m).toList
      rw [hm]
      exact List.mem_cons_self))
    rw [← hb] at apart
    simp [pathsApart] at apart

theorem place_roomy (laws : StateLaws σ) {cs : List ChangedPlace} {c : ChangedPlace}
    (hc : (c :: cs).any ChangedPlace.everyValue = false) {projected : Bool} {ty : σ.Ty} {h w : Owned}
    (takes : TakesAt (namedAt σ cs projected ty) w h) (before : Roomy (roomsAt σ cs projected ty) w h) :
    Roomy (roomsAt σ (c :: cs) projected ty) (overlayPlace σ projected w h ty c) h := by
  have hc := Bool.eq_false_iff.2 (List.any_eq_false.1 hc c List.mem_cons_self)
  intro p hp hp' t rs qs room r1 r2 hz hh
  have same : (overlayPlace σ projected w h ty c).at? p = h.at? p → qs.length ≤ rs.length := fun e => by
    rw [hz, hh] at e
    cases e
    exact Nat.le_refl _
  rcases place_reaches laws hc takes r1 r2 with e | r | ⟨_, _, _, _, _, _, _, e⟩
  · exact same e
  · have d := place_differs (cs := [c]) (List.mem_singleton.2 rfl) (h := h) (DiffersAt.same (N := namedAt σ [c] projected ty)
      (R := roomsAt σ [c] projected ty) w)
    by_cases n : namedAt σ [c] projected ty (tagsTo (some w) p)
    · exact same (place_takes laws hc n r r2)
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
    have plain : w.unmapped p = true := by
      rcases r.part none with rfl | ⟨_, _, h⟩
      · exact unmapped_nil w
      · exact h
    refine place_long projected ty c hw hh plain ?_ hz
    obtain ⟨d', hd, atRoom⟩ := room
    rcases List.mem_cons.1 hd with eq | hd
    · subst d'
      refine .inr ⟨named_roomsIn laws atRoom r, fun h0 => rooms_ne_nil laws atRoom ?_⟩
      rw [h0]
      rfl
    · exact .inl (before p hp hp' t ps qs ⟨d', hd, atRoom⟩ r r2 hw hh)
  · rw [hz] at e
    cases e

/-- The overlay holds the other content's parts at the places listed, and its
sequences are as long where a measure is listed. -/
theorem overlay_takes (laws : StateLaws σ) {cs : List ChangedPlace} (hc : cs.any ChangedPlace.everyValue = false)
    (projected : Bool) (o h : Owned) (ty : σ.Ty) :
    TakesAt (namedAt σ cs projected ty) (headerOverlay σ projected o h ty cs) h ∧
      Roomy (roomsAt σ cs projected ty) (headerOverlay σ projected o h ty cs) h := by
  have plain : ∀ d ∈ cs, d.everyValue = false := fun d hd => Bool.eq_false_iff.2 (List.any_eq_false.1 hc d hd)
  have all : ∀ (l done : List ChangedPlace) (w : Owned), (∀ d ∈ l ++ done, d.everyValue = false) →
      TakesAt (namedAt σ done projected ty) w h → Roomy (roomsAt σ done projected ty) w h →
      TakesAt (namedAt σ (l ++ done) projected ty) (headerOverlay σ projected w h ty l) h ∧
        Roomy (roomsAt σ (l ++ done) projected ty) (headerOverlay σ projected w h ty l) h := by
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

end HeaderPlaces
end StateProof
end Kernel
