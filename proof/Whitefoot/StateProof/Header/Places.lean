import Whitefoot.StateProof.CallWrites.Mixed
import Whitefoot.StateProof.Header.Iterations

/-!
# What a header version keeps of the entering content (STATE-5, #1903)

A loop's header version is the entering content with parts taken from the
header's own value. `headerVersionReads` says, for every own value, that each
part taken is one a changed place names, and what the version reads at, above,
below and beside the parts taken. It follows the overlay step by step: `Laid`
is what holds after any number of parts taken (`takeFrom`) and slot sequences
lengthened (`roomFrom`).

`changedPlaceCoversRow` relates the places to the calls that change them: the
parts an entry of a row selects lie at or below the parts its changed place
names, whichever positions the call evaluates.
-/

namespace Kernel
namespace StateProof
namespace HeaderPlaces

open Owned (setAt_reads)
open Writes (observe_prefix)

variable {σ : StateSetting}

/-! ## The parts a changed place gives are those it names -/

theorem wildParts_steps : ∀ (path : SPath) (projected : Bool) (o : Option Owned) (ty : σ.Ty) (x : Path × σ.Ty),
    x ∈ wildParts σ projected o ty path → StepsTo σ projected ty path x.1 x.2
  | [], projected, o, ty, x, h => by
    rw [wildParts, List.mem_singleton] at h
    subst h
    exact .here projected ty
  | .field f :: rest, projected, o, ty, x, h => by
    rw [wildParts] at h
    cases hf : σ.field ty f with
    | none =>
      rw [hf] at h
      cases h
    | some r =>
      obtain ⟨i, el⟩ := r
      rw [hf] at h
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
      exact .field hf (wildParts_steps rest false _ el y hy)
  | .payload vn f :: rest, projected, o, ty, x, h => by
    rw [wildParts] at h
    cases hf : σ.payloadField ty vn f with
    | none =>
      rw [hf] at h
      cases h
    | some r =>
      obtain ⟨i, el⟩ := r
      rw [hf] at h
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
      exact .payload hf (wildParts_steps rest false _ el y hy)
  | .index s :: rest, projected, o, ty, x, h => by
    rw [wildParts] at h
    cases he : σ.element ty with
    | none =>
      rw [he] at h
      cases h
    | some el =>
      rw [he] at h
      cases hs : o.bind (·.at? (slotsBelow σ projected ty)) with
      | none =>
        rw [hs] at h
        cases h
      | some slots =>
        rw [hs] at h
        obtain ⟨k, _, hk⟩ := List.mem_flatMap.1 h
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hk
        exact .index k he (wildParts_steps rest false _ el y hy)

/-- Where no measure is changed, the place ends at a subscript or its path
names its parts. -/
theorem partsIn_slots {projected : Bool} {o : Owned} {ty : σ.Ty} {c : ChangedPlace} {x : String}
    (hw : c.word = none) (hl : c.path.getLast? = some (.index x)) :
    c.partsIn σ projected o ty = (wildParts σ projected (some o) ty c.path.dropLast).filterMap fun y =>
      (σ.element y.2).map fun _ => y.1 ++ slotsBelow σ (projected && c.path.dropLast.isEmpty) y.2 := by
  unfold ChangedPlace.partsIn
  rw [hw, hl]

theorem partsIn_path {projected : Bool} {o : Owned} {ty : σ.Ty} {c : ChangedPlace}
    (hw : c.word = none) (hl : ∀ x, c.path.getLast? ≠ some (.index x)) :
    c.partsIn σ projected o ty = (wildParts σ projected (some o) ty c.path).map (·.1) := by
  unfold ChangedPlace.partsIn
  rw [hw]
  cases h : c.path.getLast? with
  | none => rfl
  | some s =>
    cases s with
    | index x => exact absurd h (hl x)
    | _ => rfl

theorem partsIn_word {projected : Bool} {o : Owned} {ty : σ.Ty} {c : ChangedPlace} {m : String}
    (hw : c.word = some m) :
    c.partsIn σ projected o ty = (wildParts σ projected (some o) ty c.path).flatMap fun x =>
      (((o.at? x.1).bind fun w => σ.measurePath x.2 w m).map (x.1 ++ ·)).toList := by
  unfold ChangedPlace.partsIn
  rw [hw]

theorem partsIn_names {projected : Bool} {o : Owned} {ty : σ.Ty} {c : ChangedPlace} {p : Path}
    (h : p ∈ c.partsIn σ projected o ty) : c.Names σ projected ty p := by
  cases hw : c.word with
  | some m =>
    rw [partsIn_word hw] at h
    obtain ⟨x, hx, hp⟩ := List.mem_flatMap.1 h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hp)
    obtain ⟨w, _, hm⟩ := Option.bind_eq_some_iff.1 hq
    exact .word hw (wildParts_steps _ _ _ _ x hx) hm
  | none =>
    by_cases hl : ∃ x, c.path.getLast? = some (.index x)
    · obtain ⟨x, hl⟩ := hl
      rw [partsIn_slots hw hl] at h
      obtain ⟨y, hy, hp⟩ := List.mem_filterMap.1 h
      obtain ⟨el, he, rfl⟩ := Option.map_eq_some_iff.1 hp
      exact .slots hw hl (wildParts_steps _ _ _ _ y hy) (by rw [he]; rfl)
    · have hl : ∀ x, c.path.getLast? ≠ some (.index x) := fun x hx => hl ⟨x, hx⟩
      rw [partsIn_path hw hl] at h
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
      exact .part hw hl (wildParts_steps _ _ _ _ y hy)

/-! ## One part taken, one sequence lengthened -/

theorem bind_at_append (w : Option Owned) (q r : Path) :
    (w.bind fun a => a.at? (q ++ r)) = (w.bind fun a => a.at? q).bind fun a => a.at? r := by
  cases w with
  | none => rfl
  | some a => exact rel_at?_append a q r

theorem setAt_nil (w : Owned) (x : Option Owned) : w.setAt [] x = none := by
  cases w <;> simp [Owned.setAt]

/-- What a value has at a part it keeps having whatever part of it, or below
it, is set. -/
theorem one_kept {a b : Owned} {i j : Nat} {r : Path} {x y : Option Owned} (h : a.setAt (j :: r) y = some b)
    (hi : (a.setAt [i] x).isSome = true) : (b.setAt [i] x).isSome = true := by
  cases a
  case agg hp tg ps =>
    refine setAt_lt ?_ x
    rw [← (setAt_shape h).2]
    simpa [Owned.setAt, Owned.partCount, set?_isSome] using hi
  case keyed s =>
    rcases setAt_tag h with ⟨t, ht, _⟩ | ⟨_, _, _, rfl⟩
    · simp [Owned.tag?] at ht
    · simpa [Owned.setAt, Sparse.set?] using hi
  all_goals simp [Owned.setAt] at h

/-- A part of a value stays one where another is set, or one below it. -/
theorem part_kept {w z : Owned} {p q : Path} {x y : Option Owned} (hz : w.setAt q y = some z) (hn : ¬ q <+: p)
    (hw : (w.setAt p x).isSome = true) : (z.setAt p x).isSome = true := by
  by_cases hp : p = []
  · rw [hp, setAt_nil] at hw
    cases hw
  obtain ⟨p', i, rfl⟩ := snoc_of_ne hp
  obtain ⟨c, hc, hi⟩ := (setAt_isSome p' w i x).1 hw
  refine (setAt_isSome p' z i x).2 ?_
  by_cases hq : p' <+: q
  · obtain ⟨r, rfl⟩ := hq
    cases r with
    | nil => exact absurd (by rw [List.append_nil]; exact List.prefix_append p' [i]) hn
    | cons j r =>
      obtain ⟨a, b, ha, hb, hs⟩ := setAt_above p' j r w z y hz
      rw [hc] at ha
      cases ha
      exact ⟨b, hb, one_kept hs hi⟩
  · cases q with
    | nil => exact absurd List.nil_prefix hn
    | cons j r =>
      refine ⟨c, ?_, hi⟩
      rw [(setAt_reads r j w z y hz).2 p' (fun h => hn (h.trans (List.prefix_append p' [i]))) hq]
      exact hc

theorem takeFrom_cases (h w : Owned) (q : Path) : takeFrom h w q = w ∨ (q = [] ∧ takeFrom h w q = h) ∨
    ∃ i rest z, q = i :: rest ∧ w.setAt q (h.at? q) = some z ∧ takeFrom h w q = z := by
  cases q with
  | nil => exact .inr (.inl ⟨rfl, by simp [takeFrom, Owned.takePart, Owned.at?]⟩)
  | cons i rest =>
    unfold takeFrom
    split
    · show ((w.setAt (i :: rest) (h.at? (i :: rest))).getD w = w ∨ _)
      cases hs : w.setAt (i :: rest) (h.at? (i :: rest)) with
      | none => exact .inl rfl
      | some z => exact .inr (.inr ⟨i, rest, z, rfl, rfl, by simp [Owned.takePart, hs]⟩)
    · exact .inl rfl

/-- Two contents that agree at a path agree below it. -/
theorem at_below {a b : Owned} {p q : Path} (h : a.at? p = b.at? p) (hq : p <+: q) : a.at? q = b.at? q := by
  obtain ⟨r, rfl⟩ := hq
  rw [rel_at?_append, rel_at?_append, h]

theorem take_beside {h w : Owned} {q x : Path} (h1 : ¬ q <+: x) (h2 : ¬ x <+: q) :
    (takeFrom h w q).at? x = w.at? x := by
  rcases takeFrom_cases h w q with e | ⟨rfl, _⟩ | ⟨i, rest, z, rfl, hz, e⟩
  · rw [e]
  · exact absurd List.nil_prefix h1
  · rw [e]
    exact (setAt_reads rest i w z _ hz).2 x h1 h2

theorem take_shape {h w : Owned} {q x : Path} (h1 : ¬ q <+: x) :
    shapeAt (some (takeFrom h w q)) x = shapeAt (some w) x := by
  rcases takeFrom_cases h w q with e | ⟨rfl, _⟩ | ⟨i, rest, z, rfl, hz, e⟩
  · rw [e]
  · exact absurd List.nil_prefix h1
  · by_cases h2 : x <+: i :: rest
    · rw [e]
      exact CallWrites.setAt_shape_above hz h2 fun he => h1 (he ▸ List.prefix_refl _)
    · rw [CallWrites.shapeAt_some, CallWrites.shapeAt_some, take_beside h1 h2]

theorem take_own {h w : Owned} {q p : Path} (hp : w.at? p = h.at? p) : (takeFrom h w q).at? p = h.at? p := by
  rcases takeFrom_cases h w q with e | ⟨rfl, e⟩ | ⟨i, rest, z, rfl, hz, e⟩
  · rw [e, hp]
  · rw [e]
  · rw [e]
    by_cases h1 : i :: rest <+: p
    · exact at_below (setAt_reads rest i w z _ hz).1 h1
    · by_cases h2 : p <+: i :: rest
      · rw [← at_below hp h2] at hz
        rw [setAt_same rest i w z hz, hp]
      · rw [(setAt_reads rest i w z _ hz).2 p h1 h2, hp]

theorem take_part {h w : Owned} {q p : Path} (hp : (w.setAt p (h.at? p)).isSome = true) :
    ((takeFrom h w q).setAt p (h.at? p)).isSome = true ∨ (takeFrom h w q).at? p = h.at? p := by
  rcases takeFrom_cases h w q with e | ⟨rfl, e⟩ | ⟨i, rest, z, rfl, hz, e⟩
  · rw [e]
    exact .inl hp
  · rw [e]
    exact .inr rfl
  · rw [e]
    by_cases h1 : i :: rest <+: p
    · exact .inr (at_below (setAt_reads rest i w z _ hz).1 h1)
    · exact .inl (part_kept hz h1 hp)

theorem take_taken {h w : Owned} {q : Path} (hh : (h.at? q.dropLast).isSome = true)
    (hw : (w.setAt q (h.at? q)).isSome = true) : (takeFrom h w q).at? q = h.at? q := by
  cases q with
  | nil =>
    rw [setAt_nil] at hw
    cases hw
  | cons i rest =>
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hw
    have e : takeFrom h w (i :: rest) = z := by
      unfold takeFrom
      rw [ite_eq_left hh]
      simp [Owned.takePart, hz]
    rw [e]
    exact (setAt_reads rest i w z _ hz).1

/-- A sequence lengthened holds what it held, and vacant slots behind it. -/
theorem roomFrom_cases (h w : Owned) (q : Path) : roomFrom h w q = w ∨
    ∃ hp t ps n i rest z, q = i :: rest ∧ w.at? q = some (.agg hp t ps) ∧ w.at? q ≠ h.at? q ∧
      w.setAt q (some (.agg hp t (ps.withRoom n))) = some z ∧ roomFrom h w q = z := by
  unfold roomFrom
  split
  · next hp t ps hp' t' qs hw hh =>
    split
    · next hc =>
      obtain ⟨_, _, hl⟩ := hc
      cases hs : w.setAt q (some (.agg hp t (ps.withRoom (qs.length - ps.length)))) with
      | none => exact .inl rfl
      | some z =>
        cases q with
        | nil =>
          rw [setAt_nil] at hs
          cases hs
        | cons i rest =>
          refine .inr ⟨hp, t, ps, qs.length - ps.length, i, rest, z, rfl, hw, ?_, hs, rfl⟩
          rw [hw, hh]
          intro he
          cases he
          exact Nat.lt_irrefl _ hl
    · exact .inl rfl
  · exact .inl rfl

theorem room_beside {h w : Owned} {q x : Path} (h1 : ¬ x <+: q) : (roomFrom h w q).at? x = w.at? x := by
  rcases roomFrom_cases h w q with e | ⟨hp, t, ps, n, i, rest, z, rfl, hw, _, hz, e⟩
  · rw [e]
  · rw [e]
    by_cases h2 : i :: rest <+: x
    · obtain ⟨r, rfl⟩ := h2
      cases r with
      | nil => exact absurd (by rw [List.append_nil]; exact List.prefix_refl _) h1
      | cons k r =>
        rw [rel_at?_append, rel_at?_append, (setAt_reads rest i w z _ hz).1, hw, Option.bind_some, Option.bind_some,
          at_cons (.agg hp t (ps.withRoom n)) k r, at_cons (.agg hp t ps) k r, at_part, at_part, withRoom_get]
    · exact (setAt_reads rest i w z _ hz).2 x h2 h1

theorem header_of_shape {a b : Owned} {x : Path} (h : shapeAt (some a) x = shapeAt (some b) x) :
    (a.at? x).map Owned.header = (b.at? x).map Owned.header := by
  rw [CallWrites.shapeAt_some, CallWrites.shapeAt_some] at h
  have e : ∀ w : Option Owned, w.map Owned.header = (w.map Owned.shape).map fun s => s.map fun s => (s.1, s.2.1) := by
    intro w
    cases w <;> rfl
  rw [e, e, h]

theorem room_shape {h w : Owned} {q x : Path} (h1 : x ≠ q) :
    shapeAt (some (roomFrom h w q)) x = shapeAt (some w) x := by
  by_cases h2 : x <+: q
  · rcases roomFrom_cases h w q with e | ⟨hp, t, ps, n, i, rest, z, rfl, hw, _, hz, e⟩
    · rw [e]
    · rw [e]
      exact CallWrites.setAt_shape_above hz h2 h1
  · rw [CallWrites.shapeAt_some, CallWrites.shapeAt_some, room_beside h2]

theorem room_header {h w : Owned} {q : Path} (x : Path) :
    ((roomFrom h w q).at? x).map Owned.header = (w.at? x).map Owned.header := by
  by_cases h1 : x = q
  · subst h1
    rcases roomFrom_cases h w x with e | ⟨hp, t, ps, n, i, rest, z, rfl, hw, _, hz, e⟩
    · rw [e]
    · rw [e, (setAt_reads rest i w z _ hz).1, hw]
      rfl
  · exact header_of_shape (room_shape h1)

theorem room_own {h w : Owned} {q p : Path} (hp : w.at? p = h.at? p) : (roomFrom h w q).at? p = h.at? p := by
  by_cases h1 : p <+: q
  · rcases roomFrom_cases h w q with e | ⟨_, _, _, _, _, _, _, _, _, hne, _, _⟩
    · rw [e, hp]
    · exact absurd (at_below hp h1) hne
  · rw [room_beside h1, hp]

theorem room_part {h w : Owned} {q p : Path} {x : Option Owned} (hp : (w.setAt p x).isSome = true) :
    ((roomFrom h w q).setAt p x).isSome = true := by
  by_cases hne : p = []
  · rw [hne, setAt_nil] at hp
    cases hp
  obtain ⟨p', k, rfl⟩ := snoc_of_ne hne
  obtain ⟨c, hc, hi⟩ := (setAt_isSome p' w k x).1 hp
  refine (setAt_isSome p' _ k x).2 ?_
  by_cases h1 : p' <+: q
  · rcases roomFrom_cases h w q with e | ⟨hp, t, ps, n, i, rest, z, hq, hw, _, hz, e⟩
    · rw [e]
      exact ⟨c, hc, hi⟩
    · rw [e]
      obtain ⟨r, hr⟩ := h1
      cases r with
      | nil =>
        rw [List.append_nil] at hr
        rw [hr, hw] at hc
        cases hc
        rw [hr, hq]
        rw [hq] at hz
        refine ⟨_, (setAt_reads rest i w z _ hz).1, setAt_lt ?_ x⟩
        have hlt : k < ps.length := by simpa [Owned.setAt, set?_isSome] using hi
        simp only [Owned.partCount, withRoom_length]
        omega
      | cons j r =>
        rw [← hr] at hz
        obtain ⟨a, b, ha, hb, hs⟩ := setAt_above p' j r w z _ hz
        rw [hc] at ha
        cases ha
        exact ⟨b, hb, one_kept hs hi⟩
  · exact ⟨c, (room_beside h1).trans hc, hi⟩

/-! ## Any number of them -/

/-- `w` is `o` with the parts at the paths `P` taken from `h`, and the slot
sequences at `R` with room behind them. -/
structure Laid (h o w : Owned) (P R : List Path) : Prop where
  beside : ∀ q, (∀ p ∈ P, ¬ p <+: q ∧ ¬ q <+: p) → (∀ s ∈ R, ¬ q <+: s) → w.at? q = o.at? q
  header : ∀ q, (∀ p ∈ P, ¬ p <+: q) → (w.at? q).map Owned.header = (o.at? q).map Owned.header
  shape : ∀ q, (∀ p ∈ P, ¬ p <+: q) → q ∉ R → shapeAt (some w) q = shapeAt (some o) q
  own : ∀ p ∈ P, PartOfBoth o h p → w.at? p = h.at? p
  part : ∀ p, (o.setAt p (h.at? p)).isSome = true →
    (w.setAt p (h.at? p)).isSome = true ∨ w.at? p = h.at? p

theorem Laid.start (h o : Owned) : Laid h o o [] [] :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ hp => (nomatch hp), fun _ hp => .inl hp⟩

theorem Laid.take {h o w : Owned} {P R : List Path} (L : Laid h o w P R) (q : Path) :
    Laid h o (takeFrom h w q) (P ++ [q]) R where
  beside x hx hr := by
    obtain ⟨h1, h2⟩ := hx q (List.mem_append_right _ List.mem_cons_self)
    rw [take_beside h1 h2]
    exact L.beside x (fun p hp => hx p (List.mem_append_left _ hp)) hr
  header x hx :=
    (header_of_shape (take_shape (hx q (List.mem_append_right _ List.mem_cons_self)))).trans
      (L.header x fun p hp => hx p (List.mem_append_left _ hp))
  shape x hx hr :=
    (take_shape (hx q (List.mem_append_right _ List.mem_cons_self))).trans
      (L.shape x (fun p hp => hx p (List.mem_append_left _ hp)) hr)
  own p hp hb := by
    rcases List.mem_append.1 hp with hp | hp
    · exact take_own (L.own p hp hb)
    · rw [List.mem_singleton.1 hp] at hb ⊢
      rcases hb with rfl | ⟨h1, h2⟩
      · simp [takeFrom, Owned.takePart, Owned.at?]
      · rcases L.part q h1 with h1 | h1
        · exact take_taken h2 h1
        · exact take_own h1
  part p hp := by
    rcases L.part p hp with h1 | h1
    · exact take_part h1
    · exact .inr (take_own h1)

theorem Laid.room {h o w : Owned} {P R : List Path} (L : Laid h o w P R) (q : Path) :
    Laid h o (roomFrom h w q) P (R ++ [q]) where
  beside x hx hr := by
    rw [room_beside (hr q (List.mem_append_right _ List.mem_cons_self))]
    exact L.beside x hx fun s hs => hr s (List.mem_append_left _ hs)
  header x hx := (room_header x).trans (L.header x hx)
  shape x hx hr :=
    (room_shape fun he : x = q => hr (by rw [he]; exact List.mem_append_right _ List.mem_cons_self)).trans
      (L.shape x hx fun hs => hr (List.mem_append_left _ hs))
  own p hp hb := room_own (L.own p hp hb)
  part p hp := (L.part p hp).imp room_part room_own

theorem Laid.takes {h o : Owned} {R : List Path} : ∀ (l P : List Path) (w : Owned), Laid h o w P R →
    Laid h o (l.foldl (takeFrom h) w) (P ++ l) R
  | [], P, w, L => by
    rw [List.append_nil]
    exact L
  | q :: l, P, w, L => by
    have h1 := Laid.takes l (P ++ [q]) (takeFrom h w q) (L.take q)
    rw [List.append_assoc] at h1
    exact h1

theorem Laid.rooms {h o : Owned} {P : List Path} : ∀ (l R : List Path) (w : Owned), Laid h o w P R →
    Laid h o (l.foldl (roomFrom h) w) P (R ++ l)
  | [], R, w, L => by
    rw [List.append_nil]
    exact L
  | q :: l, R, w, L => by
    have h1 := Laid.rooms l (R ++ [q]) (roomFrom h w q) (L.room q)
    rw [List.append_assoc] at h1
    exact h1

theorem Laid.overlay {h o : Owned} {projected : Bool} {ty : σ.Ty} : ∀ (pats : List ChangedPlace) (w : Owned)
    (P R : List Path), Laid h o w P R →
      Laid h o (headerOverlay σ projected w h ty pats) (P ++ overlayParts σ projected h ty w pats)
        (R ++ overlayRooms σ projected h ty w pats)
  | [], w, P, R, L => by
    show Laid h o w (P ++ []) (R ++ [])
    rw [List.append_nil, List.append_nil]
    exact L
  | c :: cs, w, P, R, L => by
    have h1 := Laid.overlay (projected := projected) (ty := ty) cs (overlayPlace σ projected w h ty c) (P ++ c.partsIn σ projected w ty)
      (R ++ c.roomsIn σ projected w ty) (Laid.takes _ P _ (Laid.rooms _ R w L))
    rw [List.append_assoc, List.append_assoc] at h1
    exact h1

theorem overlayParts_named {h : Owned} {projected : Bool} {ty : σ.Ty} : ∀ (pats : List ChangedPlace) (o : Owned),
    ∀ p ∈ overlayParts σ projected h ty o pats, ∃ c ∈ pats, c.Names σ projected ty p
  | [], _, _, hp => nomatch hp
  | c :: cs, o, p, hp => by
    rcases List.mem_append.1 hp with hp | hp
    · exact ⟨c, List.mem_cons_self, partsIn_names hp⟩
    · obtain ⟨c', h1, h2⟩ := overlayParts_named cs _ p hp
      exact ⟨c', List.mem_cons_of_mem _ h1, h2⟩

/-! ## The parts a row's entry selects -/

/-- An observation's step that selects slots, or none. -/
def SelectsSlots : ObservationStep → Prop
  | .index _ | .missing | .group _ => True
  | _ => False

/-- A step of an entry's observation is one of the changed place's path. -/
def StepOf : ObservationStep → SStep → Prop
  | .field f, .field g => f = g
  | .payload v f, .payload u g => v = u ∧ f = g
  | s, .index _ => SelectsSlots s
  | _, _ => False

def StepsOf : ObservationPath → SPath → Prop
  | [], [] => True
  | s :: ss, t :: ts => StepOf s t ∧ StepsOf ss ts
  | _, _ => False

theorem stepsOf_append : ∀ {a : ObservationPath} {p : SPath} {b : ObservationPath} {q : SPath},
    StepsOf a p → StepsOf b q → StepsOf (a ++ b) (p ++ q)
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, h1, h2 => ⟨h1.1, stepsOf_append h1.2 h2⟩
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

theorem stepsOf_snoc : ∀ {S : ObservationPath} {D : SPath} {y : SStep}, StepsOf S (D ++ [y]) →
    ∃ S' s, S = S' ++ [s] ∧ StepsOf S' D ∧ StepOf s y
  | [], [], _, h => h.elim
  | [], _ :: _, _, h => h.elim
  | [s], [], _, h => ⟨[], s, rfl, trivial, h.1⟩
  | _ :: _ :: _, [], _, h => h.2.elim
  | s :: S, _ :: D, y, h => by
    obtain ⟨S', s', h1, h2, h3⟩ := stepsOf_snoc (S := S) (D := D) (y := y) h.2
    exact ⟨s :: S', s', by rw [h1]; rfl, ⟨h.1, h2⟩, h3⟩

theorem last_split : ∀ (Q : SPath) (y : SStep), Q.getLast? = some y → Q = Q.dropLast ++ [y]
  | [], _, h => by cases h
  | [a], y, h => by
    cases h
    rfl
  | a :: b :: l, y, h => congrArg (a :: ·) (last_split (b :: l) y h)

theorem last_tail {a : SStep} : ∀ {l : SPath} {y : SStep}, l.getLast? = some y → (a :: l).getLast? = some y
  | [], _, h => by cases h
  | _ :: _, _, h => h

theorem absent_support {base : Path} {part : ObservedPart} {P : Prop} (h : part ∈ [absentPart base])
    (hn : part.support = false) : P := by
  rw [List.mem_singleton.1 h] at hn
  cases hn

theorem words_support {projected : Bool} {base : Path} {ty : σ.Ty} {w : Option Owned} {q : LayoutQuery}
    {part : ObservedPart} {P : Prop} (h : part ∈ layoutWords σ projected base ty w q) (hn : part.support = false) : P := by
  cases w with
  | none => cases h
  | some a =>
    cases projected with
    | true => cases h
    | false =>
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 h
      cases hn

theorem tail_part {base : Path} {s : Option Nat} {child : Nat → List ObservedPart} {part : ObservedPart}
    (h : part ∈ slotTail base s child) (hn : part.support = false) : ∃ k, s = some k ∧ part ∈ child k := by
  cases s with
  | none => exact absent_support h hn
  | some k =>
    rcases List.mem_cons.1 h with rfl | h
    · cases hn
    · exact ⟨k, rfl, h⟩

theorem slotAt_eq (projected : Bool) (ty : σ.Ty) (k : Nat) : slotAt σ projected ty k = slotsBelow σ projected ty ++ [k] := by
  cases projected <;> rfl

/-- A part observed below a step that selects slots lies below one of them. -/
theorem slot_step {idx : String → Option Int} {s : ObservationStep} (hs : SelectsSlots s) {o : ObservationPath}
    {base : Path} {ty : σ.Ty} {w : Option Owned} {projected : Bool} {part : ObservedPart}
    (h : part ∈ observePath σ idx (s :: o) base ty w projected) (hn : part.support = false) :
    ∃ el k, σ.element ty = some el ∧
      part ∈ observePath σ idx o (base ++ slotAt σ projected ty k) el (w.bind fun a => a.at? (slotAt σ projected ty k))
        false := by
  have index : ∀ z, part ∈ observePath σ idx (.index z :: o) base ty w projected → ∃ el k, σ.element ty = some el ∧
      part ∈ observePath σ idx o (base ++ slotAt σ projected ty k) el (w.bind fun a => a.at? (slotAt σ projected ty k))
        false := by
    intro z h
    cases he : σ.element ty with
    | none =>
      rw [step_index_none idx z o base ty w projected he] at h
      exact absent_support h hn
    | some el =>
      rw [step_index idx z o base ty el w projected he] at h
      rcases List.mem_append.1 h with h | h
      · exact words_support h hn
      · obtain ⟨k, _, h⟩ := tail_part h hn
        exact ⟨el, k, rfl, h⟩
  have stored : ∀ k, part ∈ storedParts σ idx o base ty w projected k → ∃ el k, σ.element ty = some el ∧
      part ∈ observePath σ idx o (base ++ slotAt σ projected ty k) el (w.bind fun a => a.at? (slotAt σ projected ty k))
        false := by
    intro k h
    cases he : σ.element ty with
    | none =>
      rw [stored_none idx o base ty w projected k he] at h
      exact absent_support h hn
    | some el =>
      rw [stored_some idx o base ty el w projected k he] at h
      obtain ⟨k, _, h⟩ := tail_part h hn
      exact ⟨el, k, rfl, h⟩
  cases s with
  | index z => exact index z h
  | missing =>
    rw [observe_missing, List.mem_singleton] at h
    rw [h] at hn
    cases hn
  | group sel =>
    rw [step_group] at h
    rcases List.mem_append.1 h with h | h
    · cases sel with
      | interval => cases h
      | _ => exact words_support h hn
    · cases hp : positionsOf σ idx projected ty w sel with
      | none =>
        rw [hp] at h
        rw [List.mem_singleton.1 h] at hn
        cases hn
      | some ks =>
        rw [hp] at h
        rcases List.mem_cons.1 h with rfl | h
        · cases hn
        · obtain ⟨k, _, h⟩ := List.mem_flatMap.1 h
          cases sel with
          | interval => exact index _ h
          | _ => exact stored k h
  | _ => exact hs.elim

/-- Where there is no value, an observation that goes on selects no part. -/
theorem none_part {idx : String → Option Int} (s : ObservationStep) (o : ObservationPath) {base : Path} {ty : σ.Ty}
    {part : ObservedPart} {P : Prop} (h : part ∈ observePath σ idx (s :: o) base ty none false)
    (hn : part.support = false) : P := by
  have index : ∀ z, part ∈ observePath σ idx (.index z :: o) base ty none false → P := by
    intro z h
    cases he : σ.element ty with
    | none =>
      rw [step_index_none idx z o base ty none false he] at h
      exact absent_support h hn
    | some el =>
      rw [step_index idx z o base ty el none false he] at h
      exact absent_support (List.mem_append.1 h |>.resolve_left (fun h => nomatch h)) hn
  cases s with
  | field f =>
    cases hf : σ.field ty f with
    | none =>
      rw [step_field_none idx f o base ty none false hf] at h
      exact absent_support h hn
    | some r =>
      obtain ⟨k, el⟩ := r
      rw [step_field idx f o base ty el k none false hf] at h
      exact absent_support h hn
  | payload u f =>
    rw [step_payload] at h
    rcases List.mem_cons.1 h with rfl | h
    · cases hn
    · revert h
      cases σ.variants ty with
      | none => exact fun h => nomatch h
      | some vs =>
        cases σ.payloadField ty u f with
        | none => exact fun h => nomatch h
        | some r => exact fun h => nomatch h
  | index z => exact index z h
  | every =>
    rw [step_every] at h
    rcases List.mem_append.1 h with h | h
    · cases h
    · rcases List.mem_cons.1 h with rfl | h
      · cases hn
      · obtain ⟨k, _, h⟩ := List.mem_flatMap.1 h
        exact index _ h
  | group sel =>
    rw [step_group] at h
    rcases List.mem_append.1 h with h | h
    · cases sel <;> cases h
    · rw [List.mem_singleton.1 h] at hn
      cases hn
  | measure m =>
    rw [step_measure] at h
    rcases List.mem_append.1 h with h | h
    · cases h
    · rw [List.mem_singleton.1 h] at hn
      cases hn
  | missing =>
    rw [observe_missing, List.mem_singleton] at h
    rw [h] at hn
    cases hn

/-- Below a step the observed part lies strictly below where it starts. -/
theorem strict_below (laws : StateLaws σ) {idx : String → Option Int} (s : ObservationStep) (he : s ≠ .every)
    (o : ObservationPath) {base : Path} {ty : σ.Ty} {w : Option Owned} {part : ObservedPart}
    (h : part ∈ observePath σ idx (s :: o) base ty w false) (hn : part.support = false) : base ≠ part.path := by
  have below : ∀ (k : Nat) (r : Path), base ++ k :: r <+: part.path → base ≠ part.path := by
    intro k r hp hb
    rw [← hb] at hp
    exact not_below base k r hp
  have slots : SelectsSlots s → base ≠ part.path := by
    intro hs
    obtain ⟨el, k, _, h⟩ := slot_step hs h hn
    have hp := observe_prefix idx o _ el _ part h
    rw [slotAt_eq] at hp
    cases hq : slotsBelow σ false ty with
    | nil =>
      rw [hq] at hp
      exact below k [] hp
    | cons i r =>
      rw [hq] at hp
      exact below i (r ++ [k]) hp
  cases s with
  | field f =>
    cases hf : σ.field ty f with
    | none =>
      rw [step_field_none idx f o base ty w false hf] at h
      exact absent_support h hn
    | some r =>
      obtain ⟨k, el⟩ := r
      rw [step_field idx f o base ty el k w false hf] at h
      split at h
      · exact below k [] (observe_prefix idx o _ el _ part h)
      · exact absent_support h hn
  | payload u f =>
    rw [step_payload] at h
    rcases List.mem_cons.1 h with rfl | h
    · cases hn
    · revert h
      cases σ.variants ty with
      | none => exact fun h => nomatch h
      | some vs =>
        cases σ.payloadField ty u f with
        | none => exact fun h => nomatch h
        | some r =>
          obtain ⟨k, el⟩ := r
          dsimp only
          intro h
          split at h
          · exact below k [] (observe_prefix idx o _ el _ part h)
          · cases h
  | index z => exact slots trivial
  | group sel => exact slots trivial
  | missing => exact slots trivial
  | every => exact absurd rfl he
  | measure m =>
    rw [step_measure] at h
    rcases List.mem_append.1 h with h | h
    · exact words_support h hn
    · have hp := List.mem_singleton.1 h
      rw [hp] at hn ⊢
      cases hm : (w.bind fun a => σ.measurePath ty a m) with
      | none =>
        rw [hm] at hn
        cases hn
      | some q =>
        obtain ⟨a, _, ha⟩ := Option.bind_eq_some_iff.1 hm
        cases q with
        | nil => exact absurd ha (laws.measure_inside ty a m)
        | cons k r =>
          intro hb
          have hb : base = base ++ k :: r := hb
          have hl := congrArg List.length hb
          rw [List.length_append, List.length_cons] at hl
          omega

/-- A map's keys on the way to a part are ones it stores an entry for. -/
def KeysStored (w : Option Owned) (base path : Path) : Prop :=
  ∀ q s k, (w.bind fun a => a.at? q) = some (.keyed s) → base ++ (q ++ [k]) <+: path →
    k ∈ s.keys ∨ base ++ (q ++ [k]) = path

theorem KeysStored.below {w : Option Owned} {base path : Path} (h : KeysStored w base path) (t : Path) :
    KeysStored (w.bind fun a => a.at? t) (base ++ t) path := by
  intro q s k hq hp
  rw [← bind_at_append] at hq
  rw [List.append_assoc, ← List.append_assoc t q [k]] at hp ⊢
  exact h (t ++ q) s k hq hp

/-- An observation along the changed place's path meets the part at one that
`wildParts` lists. -/
theorem walk_part (laws : StateLaws σ) {idx : String → Option Int} {tail : ObservationPath}
    (hev : ObservationStep.every ∉ tail) {part : ObservedPart} (hn : part.support = false) :
    ∀ (S : ObservationPath) (P : SPath), StepsOf S P → (tail = [] → ∀ x, P.getLast? ≠ some (.index x)) →
      ∀ (base : Path) (ty : σ.Ty) (w : Option Owned) (projected : Bool), KeysStored w base part.path →
        part ∈ observePath σ idx (S ++ tail) base ty w projected →
        ∃ x ∈ wildParts σ projected w ty P,
          part ∈ observePath σ idx tail (base ++ x.1) x.2 (w.bind fun a => a.at? x.1) (projected && P.isEmpty)
  | [], [], _, _, base, ty, w, projected, _, h => by
    refine ⟨([], ty), by simp [wildParts], ?_⟩
    simp only [List.append_nil, Writes.bind_at_nil, List.isEmpty_nil, Bool.and_true]
    exact h
  | [], _ :: _, hS, _, _, _, _, _, _, _ => hS.elim
  | _ :: _, [], hS, _, _, _, _, _, _, _ => hS.elim
  | s :: S, t :: P, hS, hl, base, ty, w, projected, hk, h => by
    obtain ⟨hs, hS⟩ := hS
    have hl' : tail = [] → ∀ x, P.getLast? ≠ some (.index x) := fun ht x hx => hl ht x (last_tail hx)
    -- What the rest of the path gives below the part at `q`, of type `el`.
    have next : ∀ (q : Path) (el : σ.Ty),
        part ∈ observePath σ idx (S ++ tail) (base ++ q) el (w.bind fun a => a.at? q) false →
        ∃ x ∈ wildParts σ false (w.bind fun a => a.at? q) el P,
          part ∈ observePath σ idx tail (base ++ (q ++ x.1)) x.2 (w.bind fun a => a.at? (q ++ x.1))
            (projected && (t :: P).isEmpty) := by
      intro q el h
      obtain ⟨x, hx, hp⟩ := walk_part laws hev hn S P hS hl' (base ++ q) el _ false (hk.below q) h
      refine ⟨x, hx, ?_⟩
      rw [bind_at_append, ← List.append_assoc, List.isEmpty_cons, Bool.and_false]
      rw [Bool.false_and] at hp
      exact hp
    rw [List.cons_append] at h
    cases t with
    | field g =>
      cases s with
      | field f =>
        have hs : f = g := hs
        subst hs
        cases hf : σ.field ty f with
        | none =>
          rw [step_field_none idx f _ base ty w projected hf] at h
          exact absent_support h hn
        | some r =>
          obtain ⟨k, el⟩ := r
          rw [step_field idx f _ base ty el k w projected hf] at h
          split at h
          · obtain ⟨x, hx, hp⟩ := next [k] el h
            refine ⟨(k :: x.1, x.2), ?_, hp⟩
            rw [wildParts, hf]
            exact List.mem_map.2 ⟨x, hx, rfl⟩
          · exact absent_support h hn
      | _ => exact hs.elim
    | payload u g =>
      cases s with
      | payload v f =>
        obtain ⟨h1, h2⟩ : v = u ∧ f = g := hs
        subst h1
        subst h2
        rw [step_payload] at h
        rcases List.mem_cons.1 h with rfl | h
        · cases hn
        · cases hf : σ.payloadField ty v f with
          | none =>
            rw [hf] at h
            revert h
            cases σ.variants ty <;> exact fun h => nomatch h
          | some r =>
            obtain ⟨k, el⟩ := r
            rw [hf] at h
            revert h
            cases σ.variants ty with
            | none => exact fun h => nomatch h
            | some vs =>
              dsimp only
              intro h
              split at h
              · obtain ⟨x, hx, hp⟩ := next [k] el h
                refine ⟨(k :: x.1, x.2), ?_, hp⟩
                rw [wildParts, hf]
                exact List.mem_map.2 ⟨x, hx, rfl⟩
              · cases h
      | _ => exact hs.elim
    | index y =>
      have hs : SelectsSlots s := by cases s <;> exact hs
      obtain ⟨el, k, hel, h⟩ := slot_step hs h hn
      obtain ⟨x, hx, hp⟩ := next _ el h
      have rest : S ++ tail ≠ [] := by
        intro h0
        obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.1 h0
        subst h1
        cases P with
        | nil => exact hl h2 y rfl
        | cons _ _ => exact hS.elim
      cases hw : (w.bind fun a => a.at? (slotAt σ projected ty k)) with
      | none =>
        rw [hw] at h
        cases hst : S ++ tail with
        | nil => exact absurd hst rest
        | cons s' o =>
          rw [hst] at h
          exact none_part s' o h hn
      | some e =>
        rw [slotAt_eq, bind_at_append] at hw
        obtain ⟨slots, h1, h2⟩ := Option.bind_eq_some_iff.1 hw
        have hmem : k ∈ slots.partNumbers := by
          cases slots with
          | agg hp tg ps =>
            rw [at_part] at h2
            refine List.mem_range.2 ?_
            cases hg : ps.get? k with
            | none =>
              rw [hg] at h2
              cases h2
            | some o => exact rel_parts_get?_lt ps k o hg
          | keyed m =>
            -- The part lies below the entry, so the map stores the entry.
            have hbelow := observe_prefix idx _ _ el _ part h
            rw [slotAt_eq] at hbelow
            refine (hk _ m k h1 hbelow).resolve_right fun he => ?_
            cases hst : S ++ tail with
            | nil => exact rest hst
            | cons s' o =>
              rw [hst] at h
              refine strict_below laws s' ?_ o h hn (by rw [slotAt_eq]; exact he)
              rintro rfl
              have hin : ObservationStep.every ∈ S ++ tail := by
                rw [hst]
                exact List.mem_cons_self
              rcases List.mem_append.1 hin with hin | hin
              · exact stepsOf_every S P hS hin
              · exact hev hin
          | _ => simp [Owned.at?] at h2
        have e1 : (w.bind fun a => a.at? (slotAt σ projected ty k)) = slots.at? [k] := by
          rw [slotAt_eq, bind_at_append, h1]
          rfl
        rw [e1] at hx
        rw [slotAt_eq, List.append_assoc] at hp
        refine ⟨(slotsBelow σ projected ty ++ k :: x.1, x.2), ?_, hp⟩
        rw [wildParts, hel]
        have h1 : w.bind (·.at? (slotsBelow σ projected ty)) = some slots := h1
        rw [h1]
        exact List.mem_flatMap.2 ⟨k, hmem, List.mem_map.2 ⟨x, hx, rfl⟩⟩
where
  /-- No step of a changed place's path stands for every element at once. -/
  stepsOf_every : ∀ (S : ObservationPath) (P : SPath), StepsOf S P → ObservationStep.every ∉ S
    | [], _, _ => fun h => nomatch h
    | _ :: _, [], h => h.elim
    | s :: S, t :: P, h => by
      intro hm
      rcases List.mem_cons.1 hm with he | hm
      · have h1 := h.1
        rw [← he] at h1
        cases t <;> exact h1.elim
      · exact stepsOf_every S P h.2 hm

/-- An observation of whole contents lists parts at or below its place. -/
theorem nil_below {idx : String → Option Int} {base : Path} {ty : σ.Ty} {w : Option Owned} {projected : Bool}
    {part : ObservedPart} (h : part ∈ observePath σ idx [] base ty w projected) : base <+: part.path := by
  cases projected with
  | false => exact observe_prefix idx [] base ty w part h
  | true =>
    simp only [observePath, ↓reduceIte] at h
    split at h
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 h
      exact List.prefix_append _ _
    · rw [List.mem_singleton.1 h]
      exact List.prefix_refl _

/-- Where an entry ends at contents, its parts lie at or below those of the
place that follows the same steps. -/
theorem contents_covered (laws : StateLaws σ) {idx : String → Option Int} {S : ObservationPath} {P : SPath}
    (hS : StepsOf S P) {ty : σ.Ty} {w : Owned} {projected : Bool} {part : ObservedPart} (hn : part.support = false)
    (hk : KeysStored (some w) [] part.path) (h : part ∈ observePath σ idx S [] ty (some w) projected) :
    ∃ p ∈ ({ path := P } : ChangedPlace).partsIn σ projected w ty, p <+: part.path := by
  by_cases hl : ∃ y, P.getLast? = some (.index y)
  · obtain ⟨y, hl⟩ := hl
    have hP := last_split P _ hl
    rw [hP] at hS
    obtain ⟨S', s, rfl, h1, h2⟩ := stepsOf_snoc hS
    have hs : SelectsSlots s := by cases s <;> exact h2
    obtain ⟨x, hx, hp⟩ := walk_part laws (tail := [s])
      (fun he => by rw [← List.mem_singleton.1 he] at hs; exact hs) hn S' P.dropLast h1
      (fun h0 => nomatch h0) [] ty (some w) projected hk h
    obtain ⟨el, k, hel, hp⟩ := slot_step hs hp hn
    refine ⟨x.1 ++ slotsBelow σ (projected && P.dropLast.isEmpty) x.2, ?_, ?_⟩
    · rw [partsIn_slots rfl hl]
      exact List.mem_filterMap.2 ⟨x, hx, by rw [hel]; rfl⟩
    · have hb := nil_below hp
      rw [slotAt_eq, List.nil_append, ← List.append_assoc] at hb
      exact (List.prefix_append _ _).trans hb
  · have hl : ∀ y, P.getLast? ≠ some (.index y) := fun y hy => hl ⟨y, hy⟩
    rw [← List.append_nil S] at h
    obtain ⟨x, hx, hp⟩ := walk_part laws (tail := []) (fun he => nomatch he) hn S P hS (fun _ => hl) [] ty (some w)
      projected hk h
    refine ⟨x.1, ?_, nil_below hp⟩
    rw [partsIn_path rfl hl]
    exact List.mem_map.2 ⟨x, hx, rfl⟩

/-- The steps an entry's path is observed by. -/
theorem stepsOf_path {F : SStep → ObservationStep} (hF : ∀ s, StepOf (F s) s) : ∀ p : SPath, StepsOf (p.map F) p
  | [] => trivial
  | s :: p => ⟨hF s, stepsOf_path hF p⟩

end HeaderPlaces
end StateProof

open StateProof StateProof.HeaderPlaces

/-- STATE-5 of a header version: the entering content with the parts the
changed places name, and nothing else, taken from the header's own value. -/
theorem headerVersionReads : HeaderVersionReads := by
  intro σ st v name entering pats projected ty cur o hw hn hp ht ho
  have hp : ¬ pats.any (·.whole) = true := by
    rw [hp]
    exact Bool.false_ne_true
  by_cases hown : ∃ h, v.own name = some (.owned h)
  · obtain ⟨h, hown⟩ := hown
    refine ⟨headerOverlay σ projected o h cur pats, Iterations.header_over hw v hn hp ho ht hown,
      fun hno => absurd hown (hno h), fun h' h1 => ?_⟩
    rw [hown] at h1
    cases h1
    have L := Laid.overlay (σ := σ) (projected := projected) (ty := cur) pats o [] [] (Laid.start h o)
    rw [List.nil_append, List.nil_append] at L
    exact ⟨overlayParts_named pats o, L.beside, fun q hq => ⟨L.header q hq, L.shape q hq⟩,
      fun p hp hb q hq => at_below (L.own p hp hb) hq⟩
  · have hno : ∀ h, v.own name ≠ some (.owned h) := fun h h1 => hown ⟨h, h1⟩
    refine ⟨o, ?_, fun _ => rfl, fun h h1 => absurd h1 (hno h)⟩
    rw [Iterations.header_entering hw v hn hp (.inr hno)]
    exact Growing.contentValue_some ho

/-- The changed place of an entry of a call's row covers what the entry
selects. -/
theorem changedPlaceCoversRow : ChangedPlaceCoversRow := by
  intro σ idx ty w projected base r c laws hc part hpart hn hkeys
  obtain ⟨path, sel, suffix⟩ := r
  have hk : KeysStored (some w) [] part.path := hkeys
  unfold RowRegion.parts RowRegion.region at hpart
  dsimp only at hpart
  -- Each step of the entry's path is observed as a step of the place's.
  generalize hF : (fun s : SStep => (match s with
    | .field f => ObservationStep.field f
    | .payload v f => .payload v f
    | .index x => ((idx x).map ObservationStep.index).getD .missing)) = F at hpart
  have hF : ∀ s, StepOf (F s) s := by
    intro s
    rw [← hF]
    cases s with
    | field f => exact rfl
    | payload v f => exact ⟨rfl, rfl⟩
    | index x =>
      show StepOf (((idx x).map ObservationStep.index).getD .missing) (.index x)
      cases idx x <;> trivial
  have hpath := stepsOf_path hF (base ++ path)
  have hsuffix := stepsOf_path hF suffix
  have slots : ∀ s : ObservationStep, SelectsSlots s →
      StepsOf ((base ++ path).map F ++ [s] ++ suffix.map F) (base ++ path ++ (SStep.index "*" :: suffix)) := by
    intro s hs
    rw [List.append_assoc]
    refine stepsOf_append hpath (stepsOf_append (p := [SStep.index "*"]) ⟨?_, trivial⟩ hsuffix)
    cases s <;> exact hs
  cases sel with
  | whole =>
    have hc := Option.some.inj hc
    subst hc
    dsimp only at hpart
    rw [List.append_nil] at hpart
    exact contents_covered laws (stepsOf_append hpath hsuffix) hn hk hpart
  | measure m =>
    simp only [RowRegion.changed] at hc
    split at hc
    · next hs =>
      have hc := Option.some.inj hc
      subst hc
      rw [List.isEmpty_iff.1 hs] at hpart
      have hpart := Eq.mp (congrArg (fun O => part ∈ observePath σ idx O [] ty (some w) projected)
        (List.append_nil ((base ++ path).map F ++ [ObservationStep.measure m]))) hpart
      obtain ⟨x, hx, hp⟩ := walk_part laws (tail := [.measure m])
        (fun he => by cases List.mem_singleton.1 he) hn _ _ hpath (fun h0 => nomatch h0) [] ty (some w) projected hk hpart
      cases hb : (projected && (base ++ path).isEmpty) with
      | true =>
        rw [hb, step_length, List.mem_singleton] at hp
        rw [hp] at hn
        cases hn
      | false =>
        rw [hb, step_measure] at hp
        rcases List.mem_append.1 hp with hp | hp
        · exact words_support hp hn
        · have hp := List.mem_singleton.1 hp
          cases hm : ((some w).bind fun a => a.at? x.1).bind fun a => σ.measurePath x.2 a m with
          | none =>
            rw [hp, hm] at hn
            cases hn
          | some q =>
            rw [hm] at hp
            refine ⟨x.1 ++ q, ?_, ?_⟩
            · rw [partsIn_word rfl]
              refine List.mem_flatMap.2 ⟨x, hx, ?_⟩
              have hm : (w.at? x.1).bind (fun a => σ.measurePath x.2 a m) = some q := hm
              rw [hm]
              exact List.mem_cons_self
            · rw [hp]
              exact List.prefix_refl _
    · cases hc
  | _ =>
    have hc := Option.some.inj hc
    subst hc
    exact contents_covered laws (slots (.group _) trivial) hn hk hpart

end Kernel
