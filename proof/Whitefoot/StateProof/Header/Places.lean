module

public import Whitefoot.StateProof.CallWrites.Mixed
public import Whitefoot.StateProof.Header.Iterations
public import Whitefoot.OwnProofs.RowHeldFit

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
names, whichever positions the call evaluates. `changedPlaceCoversTail` does
so below an unknown tail: whatever path the tail stands for, the value it
leads to is one that `valuesBelow` lists.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace HeaderPlaces

open Writes (observe_prefix)

variable {σ : StateSetting}

/-! ## The parts a changed place gives are those it names -/

/-- What a payload step gives where the content holds the step's variant. -/
theorem wildParts_payload {extra : List Nat} {projected : Bool} {o : Option Owned} {ty el : σ.Ty} {vn f : String} {vs : List String}
    {i : Nat} {P : SPath} (hv : σ.variants ty = some vs) (hf : σ.payloadField ty vn f = some (i, el))
    (hc : ((o.bind Owned.tag?).isSome && indexIn vn vs == o.bind Owned.tag?) = true) :
    wildParts σ projected o ty (.payload vn f :: P) extra =
      (wildParts σ false (o.bind (·.at? [i])) el P extra).map fun x => (i :: x.1, x.2) := by
  rw [wildParts, hv, hf]
  exact ite_eq_left hc

/-- A payload step gives a part only where the content holds its variant. -/
theorem payload_mem {extra : List Nat} {projected : Bool} {o : Option Owned} {ty : σ.Ty} {vn f : String} {P : SPath}
    {x : Path × σ.Ty} (h : x ∈ wildParts σ projected o ty (.payload vn f :: P) extra) :
    ∃ vs i el, σ.variants ty = some vs ∧ σ.payloadField ty vn f = some (i, el) ∧
      ((o.bind Owned.tag?).isSome && indexIn vn vs == o.bind Owned.tag?) = true ∧
      ∃ z ∈ wildParts σ false (o.bind (·.at? [i])) el P extra, x = (i :: z.1, z.2) := by
  rw [wildParts] at h
  cases hv : σ.variants ty with
  | none =>
    rw [hv] at h
    cases h
  | some vs =>
    cases hf : σ.payloadField ty vn f with
    | none =>
      rw [hv, hf] at h
      cases h
    | some r =>
      obtain ⟨i, el⟩ := r
      rw [hv, hf] at h
      dsimp only at h
      split at h
      · next hc =>
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
        exact ⟨vs, i, el, rfl, rfl, hc, z, hz, rfl⟩
      · cases h

theorem wildParts_steps {extra : List Nat} : ∀ (path : SPath) (projected : Bool) (o : Option Owned) (ty : σ.Ty) (x : Path × σ.Ty),
    x ∈ wildParts σ projected o ty path extra → StepsTo σ projected ty path x.1 x.2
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
    obtain ⟨_, i, el, _, hf, _, y, hy, rfl⟩ := payload_mem h
    exact .payload hf (wildParts_steps rest false _ el y hy)
  | .index s :: rest, projected, o, ty, x, h => by
    rw [wildParts] at h
    cases he : σ.wildElement ty with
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
theorem partsFrom_slots {extra : List Nat} {projected : Bool} {o : Owned} {ty : σ.Ty} {c : ChangedPlace} {x : String}
    (hw : c.word = none) (hl : c.path.getLast? = some (.index x)) :
    c.partsFrom σ projected o ty extra = (wildParts σ projected (some o) ty c.path.dropLast extra).filterMap fun y =>
      (σ.wildElement y.2).map fun _ => y.1 ++ slotsBelow σ (projected && c.path.dropLast.isEmpty) y.2 := by
  unfold ChangedPlace.partsFrom
  rw [hw, hl]

theorem partsFrom_path {extra : List Nat} {projected : Bool} {o : Owned} {ty : σ.Ty} {c : ChangedPlace}
    (hw : c.word = none) (hl : ∀ x, c.path.getLast? ≠ some (.index x)) :
    c.partsFrom σ projected o ty extra = (wildParts σ projected (some o) ty c.path extra).map (·.1) := by
  unfold ChangedPlace.partsFrom
  rw [hw]
  cases h : c.path.getLast? with
  | none => rfl
  | some s =>
    cases s with
    | index x => exact absurd h (hl x)
    | _ => rfl

theorem partsFrom_word {extra : List Nat} {projected : Bool} {o : Owned} {ty : σ.Ty} {c : ChangedPlace} {m : String}
    (hw : c.word = some m) (hp : (projected && c.path.isEmpty) = false) :
    c.partsFrom σ projected o ty extra = (wildParts σ projected (some o) ty c.path extra).flatMap fun x =>
      (((o.at? x.1).bind fun w => σ.measurePath x.2 w m).map (x.1 ++ ·)).toList := by
  unfold ChangedPlace.partsFrom
  rw [hw]
  exact ite_eq_right (by rw [hp]; decide)

/-- A captured range has no measure's word. -/
theorem partsFrom_run {extra : List Nat} {projected : Bool} {o : Owned} {ty : σ.Ty} {c : ChangedPlace} {m : String}
    (hw : c.word = some m) (hp : (projected && c.path.isEmpty) = true) : c.partsFrom σ projected o ty extra = [] := by
  unfold ChangedPlace.partsFrom
  rw [hw]
  exact ite_eq_left hp

theorem partsFrom_names {extra : List Nat} {projected : Bool} {o : Owned} {ty : σ.Ty} {c : ChangedPlace} {p : Path}
    (h : p ∈ c.partsFrom σ projected o ty extra) : c.NamesFrom σ projected ty p := by
  cases hw : c.word with
  | some m =>
    cases hr : (projected && c.path.isEmpty) with
    | true =>
      rw [partsFrom_run hw hr] at h
      cases h
    | false =>
    rw [partsFrom_word hw hr] at h
    obtain ⟨x, hx, hp⟩ := List.mem_flatMap.1 h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hp)
    obtain ⟨w, _, hm⟩ := Option.bind_eq_some_iff.1 hq
    exact .word hw (wildParts_steps _ _ _ _ x hx) hm
  | none =>
    by_cases hl : ∃ x, c.path.getLast? = some (.index x)
    · obtain ⟨x, hl⟩ := hl
      rw [partsFrom_slots hw hl] at h
      obtain ⟨y, hy, hp⟩ := List.mem_filterMap.1 h
      obtain ⟨el, he, rfl⟩ := Option.map_eq_some_iff.1 hp
      exact .slots hw hl (wildParts_steps _ _ _ _ y hy) (by rw [he]; rfl)
    · have hl : ∀ x, c.path.getLast? ≠ some (.index x) := fun x hx => hl ⟨x, hx⟩
      rw [partsFrom_path hw hl] at h
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
      exact .part hw hl (wildParts_steps _ _ _ _ y hy)

/-! ## The values below a known prefix -/

theorem mem_underParts {τ β : Type} {o : Owned} {parts : List (Path × τ)} {f : Path → Owned → τ → List (Path × β)}
    {y : Path × β} : y ∈ underParts o parts f ↔
      ∃ x ∈ parts, ∃ w, o.at? x.1 = some w ∧ ∃ z ∈ f x.1 w x.2, y = (x.1 ++ z.1, z.2) := by
  unfold underParts
  constructor
  · intro h
    obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
    cases hw : o.at? x.1 with
    | none =>
      rw [hw] at h
      cases h
    | some w =>
      rw [hw] at h
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
      exact ⟨x, hx, w, hw, z, hz, rfl⟩
  · rintro ⟨x, hx, w, hw, z, hz, rfl⟩
    refine List.mem_flatMap.2 ⟨x, hx, ?_⟩
    rw [hw]
    exact List.mem_map.2 ⟨z, hz, rfl⟩

theorem stepsTo_isEmpty {projected : Bool} {ty t : σ.Ty} {P : SPath} {q : Path} (h : StepsTo σ projected ty P q t) :
    q.isEmpty = P.isEmpty := by
  cases h with
  | here => rfl
  | field => rfl
  | payload => rfl
  | index k => simp

theorem stepsTo_append {projected : Bool} {ty t u : σ.Ty} {a b : SPath} {p q : Path}
    (h1 : StepsTo σ projected ty a p t) (h2 : StepsTo σ (projected && a.isEmpty) t b q u) :
    StepsTo σ projected ty (a ++ b) (p ++ q) u := by
  revert h2
  induction h1 with
  | here projected ty =>
    intro h2
    rw [List.isEmpty_nil, Bool.and_true] at h2
    exact h2
  | field hf _ ih =>
    intro h2
    rw [List.isEmpty_cons, Bool.and_false] at h2
    exact .field hf (ih (by rw [Bool.false_and]; exact h2))
  | payload hf _ ih =>
    intro h2
    rw [List.isEmpty_cons, Bool.and_false] at h2
    exact .payload hf (ih (by rw [Bool.false_and]; exact h2))
  | index k he _ ih =>
    intro h2
    rw [List.isEmpty_cons, Bool.and_false] at h2
    rw [List.append_assoc]
    exact .index k he (ih (by rw [Bool.false_and]; exact h2))

theorem tailValues_steps {extra : List Nat} : ∀ (n : Nat) (projected : Bool) (o : Owned) (ty : σ.Ty) (y : Path × Owned × σ.Ty),
    y ∈ tailValues σ n projected o ty extra → ∃ T, StepsTo σ projected ty T y.1 y.2.2
  | 0, projected, o, ty, y, h => by
    rw [tailValues, List.mem_singleton] at h
    subst h
    exact ⟨[], .here projected ty⟩
  | n + 1, projected, o, ty, y, h => by
    rw [tailValues] at h
    rcases List.mem_cons.1 h with h | h
    · subst h
      exact ⟨[], .here projected ty⟩
    · obtain ⟨s, _, h⟩ := List.mem_flatMap.1 h
      obtain ⟨x, hx, w, _, z, hz, rfl⟩ := mem_underParts.1 h
      obtain ⟨T, hT⟩ := tailValues_steps n false w x.2 z hz
      refine ⟨[s] ++ T, stepsTo_append (wildParts_steps [s] projected _ ty x hx) ?_⟩
      rw [List.isEmpty_cons, Bool.and_false]
      exact hT

theorem valuesBelow_steps {extra : List Nat} {projected : Bool} {o : Owned} {ty : σ.Ty} {R : SPath} {y : Path × Owned × σ.Ty}
    (h : y ∈ valuesBelow σ projected o ty R extra) : ∃ T, StepsTo σ projected ty (R ++ T) y.1 y.2.2 := by
  unfold valuesBelow at h
  obtain ⟨x, hx, w, _, z, hz, rfl⟩ := mem_underParts.1 h
  obtain ⟨T, hT⟩ := tailValues_steps _ _ _ _ z hz
  have hs := wildParts_steps R projected _ ty x hx
  rw [stepsTo_isEmpty hs] at hT
  exact ⟨T, stepsTo_append hs hT⟩

/-- A place known from the root names its own path's parts. -/
theorem partsIn_here {extra : List Nat} {projected : Bool} {o : Owned} {ty : σ.Ty} {c : ChangedPlace} (ha : c.above = none) :
    c.partsIn σ projected o ty extra = c.partsFrom σ projected o ty extra := by
  unfold ChangedPlace.partsIn ChangedPlace.fromEach
  rw [ha]

theorem partsIn_names {extra : List Nat} {projected : Bool} {o : Owned} {ty : σ.Ty} {c : ChangedPlace} {p : Path}
    (h : p ∈ c.partsIn σ projected o ty extra) : c.Names σ projected ty p := by
  unfold ChangedPlace.partsIn ChangedPlace.fromEach at h
  unfold ChangedPlace.Names
  cases ha : c.above with
  | none =>
    rw [ha] at h
    exact partsFrom_names h
  | some R =>
    rw [ha] at h
    obtain ⟨y, hy, h⟩ := List.mem_flatMap.1 h
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h
    obtain ⟨T, hT⟩ := valuesBelow_steps hy
    exact ⟨T, y.1, r, y.2.2, hT, partsFrom_names hr, rfl⟩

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
    rcases setAt_tag h with ⟨t, ht, _⟩ | ⟨m, n, eq, rfl⟩
    · simp [Owned.tag?] at ht
    · obtain rfl : s = m := by cases eq; rfl
      have kept := setAt_numbers h
      simpa [Owned.setAt, Sparse.set?, kept] using hi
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

/-- No map is above a part once another is set that is not above it. -/
theorem unmapped_set_below {w z : Owned} {p q : Path} {y : Option Owned} (hz : w.setAt q y = some z)
    (hn : q <+: p → q = p)
    (hw : w.unmapped p = true) : z.unmapped p = true := by
  refine unmapped_iff.2 fun x r e hr m hm => ?_
  have h1 : ¬ q <+: x := by
    intro h
    have eq := hn (h.trans (e ▸ List.prefix_append x r))
    have le := h.length_le
    rw [eq, e, List.length_append] at le
    exact hr (List.length_eq_zero_iff.mp (by omega))
  have hx := unmapped_iff.1 hw x r e hr
  cases q with
  | nil => exact absurd List.nil_prefix h1
  | cons i rest =>
    by_cases h2 : x <+: i :: rest
    · obtain ⟨t, ht⟩ := h2
      cases t with
      | nil =>
        rw [List.append_nil] at ht
        exact h1 (ht ▸ List.prefix_refl _)
      | cons j t =>
        rw [← ht] at hz
        obtain ⟨a, b, ha, hb, hs⟩ := setAt_above x j t w z y hz
        rw [hb] at hm
        cases hm
        rcases setAt_tag hs with ⟨_, _, ht⟩ | ⟨n, _, rfl, _⟩
        · simp [Owned.tag?] at ht
        · exact hx n ha
    · rw [(setAt_reads rest i w z y hz).2 x h1 h2] at hm
      exact hx m hm

theorem unmapped_set {w z : Owned} {p q : Path} {y : Option Owned} (hz : w.setAt q y = some z) (hn : ¬ q <+: p)
    (hw : w.unmapped p = true) : z.unmapped p = true :=
  unmapped_set_below hz (fun h => (hn h).elim) hw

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

theorem take_part {h w : Owned} {q p : Path}
    (hp : (w.setAt p (h.at? p)).isSome = true) :
    ((takeFrom h w q).setAt p (h.at? p)).isSome = true ∨
      (takeFrom h w q).at? p = h.at? p := by
  rcases takeFrom_cases h w q with e | ⟨rfl, e⟩ | ⟨i, rest, z, rfl, hz, e⟩
  · rw [e]
    exact .inl hp
  · rw [e]
    exact .inr rfl
  · rw [e]
    by_cases h1 : i :: rest <+: p
    · exact .inr (at_below (setAt_reads rest i w z _ hz).1 h1)
    · exact .inl (part_kept hz h1 hp)

theorem take_unmapped {h w : Owned} {q p : Path} (hn : ¬ q <+: p) (hw : w.unmapped p = true) :
    (takeFrom h w q).unmapped p = true := by
  rcases takeFrom_cases h w q with e | ⟨rfl, _⟩ | ⟨i, rest, z, rfl, hz, e⟩
  · rw [e]
    exact hw
  · exact absurd List.nil_prefix hn
  · rw [e]
    exact unmapped_set hz hn hw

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
      obtain ⟨_, hl⟩ := hc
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

theorem room_unmapped {h w : Owned} {q p : Path} (hw : w.unmapped p = true) : (roomFrom h w q).unmapped p = true := by
  refine unmapped_iff.2 fun x r e hr m hm => ?_
  have hx := unmapped_iff.1 hw x r e hr
  by_cases h1 : x <+: q
  · rcases roomFrom_cases h w q with e' | ⟨hp, t, ps, n, i, rest, z, rfl, hq, _, hz, e'⟩
    · rw [e'] at hm
      exact hx m hm
    · rw [e'] at hm
      obtain ⟨u, hu⟩ := h1
      cases u with
      | nil =>
        rw [List.append_nil] at hu
        rw [hu, (setAt_reads rest i w z _ hz).1] at hm
        cases hm
      | cons j u =>
        rw [← hu] at hz
        obtain ⟨a, b, ha, hb, hs⟩ := setAt_above x j u w z _ hz
        rw [hb] at hm
        cases hm
        rcases setAt_tag hs with ⟨_, _, ht⟩ | ⟨n', _, rfl, _⟩
        · simp [Owned.tag?] at ht
        · exact hx n' ha
  · rw [room_beside h1] at hm
    exact hx m hm

/-! ## Any number of them -/

/-- `w` is `o` with the parts at the paths `P` taken from `h`, and the slot
sequences at `R` with room behind them. -/
structure Laid (h o w : Owned) (P R : List Path) : Prop where
  beside : ∀ q, (∀ p ∈ P, ¬ p <+: q ∧ ¬ q <+: p) → (∀ s ∈ R, ¬ q <+: s) → w.at? q = o.at? q
  header : ∀ q, (∀ p ∈ P, ¬ p <+: q) → (w.at? q).map Owned.header = (o.at? q).map Owned.header
  shape : ∀ q, (∀ p ∈ P, ¬ p <+: q) → q ∉ R → shapeAt (some w) q = shapeAt (some o) q
  own : ∀ p ∈ P, p = [] ∨ ((o.setAt p (h.at? p)).isSome = true ∧ (h.at? p.dropLast).isSome = true) → w.at? p = h.at? p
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
  part p hp := (L.part p hp).imp (fun h1 => room_part h1) room_own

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
    have h1 := Laid.overlay (projected := projected) (ty := ty) cs (overlayPlace σ projected w h ty c)
      (P ++ c.partsIn σ projected w ty (h.storedKeys (h.size + 1)))
      (R ++ c.roomsIn σ projected w ty (h.storedKeys (h.size + 1))) (Laid.takes _ P _ (Laid.rooms _ R w L))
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

/-- The wildcard traversal includes each key needed above a part. -/
def KeysStored (w : Option Owned) (base path : Path) (extra : List Nat := []) : Prop :=
  ∀ q s k, (w.bind fun a => a.at? q) = some (.keyed s) → base ++ (q ++ [k]) <+: path →
    k ∈ (Owned.keyed s).wildNumbers extra ∨ base ++ (q ++ [k]) = path

theorem KeysStored.below {extra : List Nat} {w : Option Owned} {base path : Path} (h : KeysStored w base path extra) (t : Path) :
    KeysStored (w.bind fun a => a.at? t) (base ++ t) path extra := by
  intro q s k hq hp
  rw [← bind_at_append] at hq
  rw [List.append_assoc, ← List.append_assoc t q [k]] at hp ⊢
  exact h (t ++ q) s k hq hp

/-- An observation along the changed place's path meets the part at one that
`wildParts` lists. -/
theorem walk_part {extra : List Nat} (laws : StateLaws σ) {idx : String → Option Int} {tail : ObservationPath}
    (hev : ObservationStep.every ∉ tail) {part : ObservedPart} (hn : part.support = false) :
    ∀ (S : ObservationPath) (P : SPath), StepsOf S P → (tail = [] → ∀ x, P.getLast? ≠ some (.index x)) →
      ∀ (base : Path) (ty : σ.Ty) (w : Option Owned) (projected : Bool), KeysStored w base part.path extra →
        part ∈ observePath σ idx (S ++ tail) base ty w projected →
        ∃ x ∈ wildParts σ projected w ty P extra,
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
        ∃ x ∈ wildParts σ false (w.bind fun a => a.at? q) el P extra,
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
            cases hv : σ.variants ty with
            | none =>
              rw [hv] at h
              cases h
            | some vs =>
              rw [hv] at h
              dsimp only at h
              split at h
              · next hc =>
                obtain ⟨x, hx, hp⟩ := next [k] el h
                refine ⟨(k :: x.1, x.2), ?_, hp⟩
                rw [wildParts_payload hv hf hc]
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
        have hmem : k ∈ slots.wildNumbers extra := by
          cases slots with
          | agg hp tg ps =>
            rw [at_part] at h2
            rw [show (Owned.agg hp tg ps).wildNumbers extra = List.range ps.length by cases extra <;> rfl]
            refine List.mem_range.2 ?_
            cases hg : ps.get? k with
            | none =>
              rw [hg] at h2
              cases h2
            | some o => exact get?_lt ps k o hg
          | keyed m =>
            -- The key is stored or supplied by the observed path.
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
        rw [wildParts, StateSetting.wild_of_element hel]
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

/-- A part observed from one that a path names lies at or below it, where it
lies at or below the place the path starts at. -/
theorem from_part {extra : List Nat} {idx : String → Option Int} {P : SPath} {projected : Bool} {o W : Option Owned} {ty t : σ.Ty}
    {x : Path × σ.Ty} (hx : x ∈ wildParts σ projected o ty P extra) {base : Path} {tail : ObservationPath}
    {part : ObservedPart} (hb : base <+: part.path)
    (hp : part ∈ observePath σ idx tail (base ++ x.1) t W (projected && P.isEmpty)) : base ++ x.1 <+: part.path := by
  cases hf : (projected && P.isEmpty) with
  | false =>
    rw [hf] at hp
    exact observe_prefix idx tail _ t W part hp
  | true =>
    have e := stepsTo_isEmpty (wildParts_steps P _ _ _ x hx)
    rw [(Bool.and_eq_true_iff.1 hf).2] at e
    rw [List.isEmpty_iff.1 e, List.append_nil]
    exact hb

/-- Where an entry's steps start with a place's, its parts lie at or below
those of the place. -/
theorem contents_covered {extra : List Nat} (laws : StateLaws σ) {idx : String → Option Int} {S : ObservationPath} {P : SPath}
    (hS : StepsOf S P) {tail : ObservationPath} (hev : ObservationStep.every ∉ tail) {base : Path} {ty : σ.Ty}
    {w : Owned} {projected : Bool} {part : ObservedPart} (hn : part.support = false)
    (hk : KeysStored (some w) base part.path extra) (hb : base <+: part.path)
    (h : part ∈ observePath σ idx (S ++ tail) base ty (some w) projected) :
    ∃ p ∈ ({ path := P } : ChangedPlace).partsFrom σ projected w ty extra, base ++ p <+: part.path := by
  by_cases hl : ∃ y, P.getLast? = some (.index y)
  · obtain ⟨y, hl⟩ := hl
    have hP := last_split P _ hl
    rw [hP] at hS
    obtain ⟨S', s, rfl, h1, h2⟩ := stepsOf_snoc hS
    have hs : SelectsSlots s := by cases s <;> exact h2
    rw [List.append_assoc] at h
    obtain ⟨x, hx, hp⟩ := walk_part laws (tail := [s] ++ tail)
      (fun he => by
        rcases List.mem_append.1 he with he | he
        · rw [← List.mem_singleton.1 he] at hs
          exact hs
        · exact hev he) hn S' P.dropLast h1
      (fun h0 => absurd h0 (by simp)) base ty (some w) projected hk h
    have hp : part ∈ observePath σ idx (s :: tail) (base ++ x.1) x.2 ((some w).bind fun a => a.at? x.1)
      (projected && P.dropLast.isEmpty) := hp
    obtain ⟨el, k, hel, hp⟩ := slot_step hs hp hn
    refine ⟨x.1 ++ slotsBelow σ (projected && P.dropLast.isEmpty) x.2, ?_, ?_⟩
    · rw [partsFrom_slots rfl hl]
      exact List.mem_filterMap.2 ⟨x, hx, by rw [StateSetting.wild_of_element hel]; rfl⟩
    · have hb := observe_prefix idx tail _ el _ part hp
      rw [slotAt_eq, ← List.append_assoc] at hb
      rw [← List.append_assoc]
      exact (List.prefix_append _ _).trans hb
  · have hl : ∀ y, P.getLast? ≠ some (.index y) := fun y hy => hl ⟨y, hy⟩
    obtain ⟨x, hx, hp⟩ := walk_part laws hev hn S P hS (fun _ => hl) base ty (some w) projected hk h
    refine ⟨x.1, ?_, from_part hx hb hp⟩
    rw [partsFrom_path rfl hl]
    exact List.mem_map.2 ⟨x, hx, rfl⟩

/-! ## The observation of an entry -/

/-- The steps a storage path is observed by. -/
def pathSteps (ev : Term → Option Int) (P : SPath) : ObservationPath := ({ path := P } : RowRegion).region ev

/-- The step an entry's selection is observed by. -/
def selSteps : SRowSelection → ObservationPath
  | .whole => []
  | .measure m => [.measure m]
  | sel => [.group sel]

theorem steps_path (ev : Term → Option Int) : ∀ P : SPath, StepsOf (pathSteps ev P) P
  | [] => trivial
  | s :: P => by
    refine ⟨?_, steps_path ev P⟩
    cases s with
    | field f => exact rfl
    | payload v f => exact ⟨rfl, rfl⟩
    | index x =>
      show StepOf (((ev (.name x)).map ObservationStep.index).getD .missing) (.index x)
      cases ev (.name x) <;> trivial

theorem region_split (ev : Term → Option Int) (r : RowRegion) :
    r.region ev = pathSteps ev r.path ++ selSteps r.selection ++ pathSteps ev r.suffix := by
  obtain ⟨path, sel, suffix⟩ := r
  cases sel <;> simp [RowRegion.region, pathSteps, selSteps]

theorem pathSteps_append (ev : Term → Option Int) (a b : SPath) :
    pathSteps ev (a ++ b) = pathSteps ev a ++ pathSteps ev b := by
  simp [RowRegion.region, pathSteps]

theorem path_no_every (ev : Term → Option Int) (P : SPath) : ObservationStep.every ∉ pathSteps ev P :=
  walk_part.stepsOf_every _ P (steps_path ev P)

theorem region_no_every (ev : Term → Option Int) (r : RowRegion) : ObservationStep.every ∉ r.region ev := by
  intro h
  rw [region_split] at h
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · exact path_no_every ev _ h
    · revert h
      cases r.selection <;> simp [selSteps]
  · exact path_no_every ev _ h

/-- An entry's place is known from where it starts. -/
theorem changed_above {base : SPath} {r : RowRegion} {c : ChangedPlace} (hc : r.changed base = some c) :
    c.above = none := by
  obtain ⟨path, sel, suffix⟩ := r
  cases sel with
  | measure m =>
    simp only [RowRegion.changed] at hc
    split at hc
    · rw [← Option.some.inj hc]
    · cases hc
  | _ => rw [← Option.some.inj hc]

/-- Below a value at any path, the changed place of an entry covers what the
entry selects there. -/
theorem row_covered {extra : List Nat} (laws : StateLaws σ) {idx : String → Option Int} {ev : Term → Option Int} {start : Path}
    {ty : σ.Ty} {w : Owned} {projected : Bool} {base : SPath} {r : RowRegion} {c : ChangedPlace}
    (hc : r.changed base = some c) {part : ObservedPart} (hn : part.support = false)
    (hk : KeysStored (some w) start part.path extra) (hb : start <+: part.path)
    (h : part ∈ observePath σ idx (({ r with path := base ++ r.path } : RowRegion).region ev) start ty (some w)
      projected) :
    ∃ p ∈ c.partsFrom σ projected w ty extra, start ++ p <+: part.path := by
  obtain ⟨path, sel, suffix⟩ := r
  rw [region_split] at h
  have h : part ∈ observePath σ idx (pathSteps ev (base ++ path) ++ selSteps sel ++ pathSteps ev suffix) start ty
    (some w) projected := h
  have hpath := steps_path ev (base ++ path)
  have hsuffix := steps_path ev suffix
  have noTail : ObservationStep.every ∉ ([] : ObservationPath) := fun he => nomatch he
  have slots : ∀ s : ObservationStep, SelectsSlots s →
      StepsOf (pathSteps ev (base ++ path) ++ [s] ++ pathSteps ev suffix)
        (base ++ path ++ (SStep.index "*" :: suffix)) := by
    intro s hs
    rw [List.append_assoc]
    refine stepsOf_append hpath (stepsOf_append (p := [SStep.index "*"]) ⟨?_, trivial⟩ hsuffix)
    cases s <;> exact hs
  cases sel with
  | whole =>
    have hc := Option.some.inj hc
    subst hc
    have h : part ∈ observePath σ idx (pathSteps ev (base ++ path) ++ [] ++ pathSteps ev suffix) start ty (some w)
      projected := h
    rw [List.append_nil, ← List.append_nil (pathSteps ev (base ++ path) ++ pathSteps ev suffix)] at h
    exact contents_covered laws (stepsOf_append hpath hsuffix) noTail hn hk hb h
  | measure m =>
    simp only [RowRegion.changed] at hc
    split at hc
    · next hs =>
      have hc := Option.some.inj hc
      subst hc
      rw [List.isEmpty_iff.1 hs] at h
      have h : part ∈ observePath σ idx (pathSteps ev (base ++ path) ++ [ObservationStep.measure m] ++ []) start ty
        (some w) projected := h
      rw [List.append_nil] at h
      obtain ⟨x, hx, hp⟩ := walk_part laws (tail := [.measure m])
        (fun he => by cases List.mem_singleton.1 he) hn _ _ hpath (fun h0 => nomatch h0) start ty (some w) projected
        hk h
      cases hf : (projected && (base ++ path).isEmpty) with
      | true =>
        rw [hf, step_length, List.mem_singleton] at hp
        rw [hp] at hn
        cases hn
      | false =>
        rw [hf, step_measure] at hp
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
            · rw [partsFrom_word (c := { path := base ++ path, word := some m }) rfl hf]
              refine List.mem_flatMap.2 ⟨x, hx, ?_⟩
              have hm : (w.at? x.1).bind (fun a => σ.measurePath x.2 a m) = some q := hm
              rw [hm]
              exact List.mem_cons_self
            · rw [hp, ← List.append_assoc]
              exact List.prefix_refl _
    · cases hc
  | _ =>
    have hc := Option.some.inj hc
    subst hc
    rw [← List.append_nil (_ ++ pathSteps ev suffix)] at h
    exact contents_covered laws (slots (.group _) trivial) noTail hn hk hb h

/-! ## The values an unknown tail leads to are listed -/

theorem wildParts_cons {extra : List Nat} {s : SStep} {P : SPath} {projected : Bool} {o : Option Owned} {ty : σ.Ty} {x : Path × σ.Ty} :
    x ∈ wildParts σ projected o ty (s :: P) extra ↔ ∃ y ∈ wildParts σ projected o ty [s] extra,
      ∃ z ∈ wildParts σ false (o.bind fun w => w.at? y.1) y.2 P extra, x = (y.1 ++ z.1, z.2) := by
  cases s with
  | field f =>
    constructor
    · intro h
      rw [wildParts] at h
      cases hf : σ.field ty f with
      | none =>
        rw [hf] at h
        cases h
      | some r =>
        obtain ⟨i, el⟩ := r
        rw [hf] at h
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
        exact ⟨([i], el), by simp [wildParts, hf], z, hz, rfl⟩
    · rintro ⟨y, hy, z, hz, rfl⟩
      rw [wildParts] at hy
      cases hf : σ.field ty f with
      | none =>
        rw [hf] at hy
        cases hy
      | some r =>
        obtain ⟨i, el⟩ := r
        rw [hf] at hy
        have hy : y = ([i], el) := by simpa [wildParts] using hy
        subst hy
        rw [wildParts, hf]
        exact List.mem_map.2 ⟨z, hz, rfl⟩
  | payload vn f =>
    constructor
    · intro h
      obtain ⟨vs, i, el, hv, hf, hc, z, hz, rfl⟩ := payload_mem h
      refine ⟨([i], el), ?_, z, hz, rfl⟩
      rw [wildParts_payload hv hf hc]
      simp [wildParts]
    · rintro ⟨y, hy, z, hz, rfl⟩
      obtain ⟨vs, i, el, hv, hf, hc, u, hu, rfl⟩ := payload_mem hy
      rw [wildParts, List.mem_singleton] at hu
      subst hu
      rw [wildParts_payload hv hf hc]
      exact List.mem_map.2 ⟨z, hz, rfl⟩
  | index t =>
    constructor
    · intro h
      rw [wildParts] at h
      cases he : σ.wildElement ty with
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
          obtain ⟨k, hk, h⟩ := List.mem_flatMap.1 h
          obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
          refine ⟨(slotsBelow σ projected ty ++ [k], el), ?_, z, ?_, ?_⟩
          · rw [wildParts, he, hs]
            exact List.mem_flatMap.2 ⟨k, hk, by simp [wildParts]⟩
          · show z ∈ wildParts σ false (o.bind fun w => w.at? (slotsBelow σ projected ty ++ [k])) el P extra
            rw [bind_at_append, hs]
            exact hz
          · show (slotsBelow σ projected ty ++ k :: z.1, z.2) = (slotsBelow σ projected ty ++ [k] ++ z.1, z.2)
            rw [List.append_assoc]
            rfl
    · rintro ⟨y, hy, z, hz, rfl⟩
      rw [wildParts] at hy
      cases he : σ.wildElement ty with
      | none =>
        rw [he] at hy
        cases hy
      | some el =>
        rw [he] at hy
        cases hs : o.bind (·.at? (slotsBelow σ projected ty)) with
        | none =>
          rw [hs] at hy
          cases hy
        | some slots =>
          rw [hs] at hy
          obtain ⟨k, hk, hy⟩ := List.mem_flatMap.1 hy
          have hy : y = (slotsBelow σ projected ty ++ [k], el) := by simpa [wildParts] using hy
          subst hy
          have hz : z ∈ wildParts σ false (o.bind fun w => w.at? (slotsBelow σ projected ty ++ [k])) el P extra := hz
          rw [bind_at_append, hs] at hz
          rw [wildParts, he, hs]
          refine List.mem_flatMap.2 ⟨k, hk, List.mem_map.2 ⟨z, hz, ?_⟩⟩
          show (slotsBelow σ projected ty ++ k :: z.1, z.2) = (slotsBelow σ projected ty ++ [k] ++ z.1, z.2)
          rw [List.append_assoc]
          rfl

/-- The parts of a path are those the rest of it names from the parts of its
start. -/
theorem wildParts_append {extra : List Nat} : ∀ (a : SPath) {b : SPath} {projected : Bool} {o : Option Owned} {ty : σ.Ty}
    {x : Path × σ.Ty}, x ∈ wildParts σ projected o ty (a ++ b) extra → ∃ y ∈ wildParts σ projected o ty a extra,
      ∃ z ∈ wildParts σ (projected && a.isEmpty) (o.bind fun w => w.at? y.1) y.2 b extra, x = (y.1 ++ z.1, z.2)
  | [], b, projected, o, ty, x, h => by
    refine ⟨([], ty), by simp [wildParts], x, ?_, rfl⟩
    rw [List.isEmpty_nil, Bool.and_true]
    show x ∈ wildParts σ projected (o.bind fun w => w.at? []) ty b extra
    rw [Writes.bind_at_nil]
    exact h
  | s :: a, b, projected, o, ty, x, h => by
    rw [List.cons_append] at h
    obtain ⟨y, hy, z, hz, rfl⟩ := wildParts_cons.1 h
    obtain ⟨u, hu, v, hv, rfl⟩ := wildParts_append a hz
    refine ⟨(y.1 ++ u.1, u.2), wildParts_cons.2 ⟨y, hy, u, hu, rfl⟩, v, ?_, ?_⟩
    · rw [List.isEmpty_cons, Bool.and_false]
      show v ∈ wildParts σ false (o.bind fun w => w.at? (y.1 ++ u.1)) u.2 b extra
      rw [bind_at_append]
      rw [Bool.false_and] at hv
      exact hv
    · show (y.1 ++ (u.1 ++ v.1), v.2) = (y.1 ++ u.1 ++ v.1, v.2)
      rw [List.append_assoc]

/-- `n` steps down reach all of a value: it has at most `n` nodes, or no part.
A map's absent entry reads as a value with no part, of which the map's size
counts none. -/
def Enough (n : Nat) (o : Owned) : Prop := o.size ≤ n ∨ ∀ i, o.at? [i] = none

theorem Enough.mono {m n : Nat} {o : Owned} (h : Enough m o) (hn : m ≤ n) : Enough n o :=
  h.imp (fun e => Nat.le_trans e hn) id

/-- An absent entry of a component with a filled default is no larger than the
component. -/
theorem filled_size {w : EntryFill} : ∀ s : Sparse, s.numbers = .filled w → w.parts.size + 1 ≤ s.size
  | .nil _, h => by
    obtain rfl : _ = EntryDefault.filled w := h
    cases w <;> simp [EntryFill.parts, Sparse.size, Parts.size, Owned.size]
  | .cell _ _ tail, h => by
    have := filled_size tail h
    simp only [Sparse.size]
    omega

theorem Enough.step {n i : Nat} {o w : Owned} (h : o.at? [i] = some w) (he : Enough n o) :
    ∃ m, n = m + 1 ∧ Enough m w := by
  rcases he with he | he
  · cases o with
    | agg hp t ps =>
      rw [at_part] at h
      have hg : ps.get? i = some (some w) := by
        cases hg : ps.get? i with
        | none =>
          rw [hg] at h
          cases h
        | some v =>
          rw [hg] at h
          exact congrArg some h
      have := CallWrites.part_size ps i w hg
      simp only [Owned.size] at he
      exact ⟨n - 1, by omega, .inl (by omega)⟩
    | keyed s =>
      rw [at_entry] at h
      unfold Sparse.get at h
      simp only [Owned.size] at he
      cases hf : s.find? i with
      | none =>
        rw [hf] at h
        have h : some (Sparse.absent s.numbers i) = some w := h
        cases h
        cases kind : s.numbers with
        | map b =>
          refine ⟨n - 1, by omega, .inr fun j => ?_⟩
          cases b <;> simp [Sparse.absent, Owned.at?, Parts.get?]
        | filled f =>
          have := filled_size s kind
          exact ⟨n - 1, by omega, .inl (by simp only [Sparse.absent, Owned.size]; omega)⟩
      | some ps =>
        rw [hf] at h
        have hs := RowHeldFit.find_size s i ps hf
        by_cases empty : ps = .nil
        · subst empty
          cases h
        rw [Sparse.unpack_present empty] at h
        obtain rfl := Option.some.inj h
        rcases Sparse.present_cases s.numbers ps with eq | ⟨eq, _⟩
        · exact ⟨n - 1, by omega, .inl (by rw [eq]; simp only [Owned.size]; omega)⟩
        · exact ⟨n - 1, by omega, .inl (by rw [eq]; simp only [Owned.size, Parts.size]; omega)⟩
    | _ => simp [Owned.at?] at h
  · rw [he i] at h
    cases h

theorem Enough.path : ∀ (q : Path) {n : Nat} {o w : Owned}, q ≠ [] → o.at? q = some w → Enough n o →
    ∃ m, n = m + 1 ∧ Enough m w
  | [], _, _, _, hq, _, _ => absurd rfl hq
  | [_], _, _, _, _, h, he => Enough.step h he
  | i :: j :: r, n, o, w, _, h, he => by
    have h : o.at? ([i] ++ (j :: r)) = some w := h
    rw [rel_at?_append] at h
    obtain ⟨u, hu, hw⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨m, rfl, hm⟩ := Enough.step hu he
    obtain ⟨k, rfl, hk⟩ := Enough.path (j :: r) (by simp) hw hm
    exact ⟨k + 1, rfl, hk.mono (Nat.le_succ k)⟩

/-- What a step names, one of the steps a tail tries names. -/
theorem step_listed {extra : List Nat} (laws : StateLaws σ) {s : SStep} {projected : Bool} {o : Option Owned} {ty : σ.Ty}
    {y : Path × σ.Ty} (h : y ∈ wildParts σ projected o ty [s] extra) :
    ∃ t ∈ (σ.partSteps ty).map Prod.fst ++ [SStep.index "*"], y ∈ wildParts σ projected o ty [t] extra := by
  cases s with
  | field f =>
    cases hf : σ.field ty f with
    | none =>
      rw [wildParts, hf] at h
      cases h
    | some r =>
      obtain ⟨i, el⟩ := r
      exact ⟨.field f, List.mem_append_left _ (List.mem_map.2 ⟨_, laws.steps_fields ty f i el hf, rfl⟩), h⟩
  | payload vn f =>
    obtain ⟨_, i, el, _, hf, _⟩ := payload_mem h
    exact ⟨.payload vn f, List.mem_append_left _ (List.mem_map.2 ⟨_, laws.steps_payloads ty vn f i el hf, rfl⟩), h⟩
  | index t =>
    refine ⟨.index "*", List.mem_append_right _ (List.mem_singleton.2 rfl), ?_⟩
    rw [wildParts] at h ⊢
    exact h

theorem tail_listed {extra : List Nat} (laws : StateLaws σ) : ∀ (T : SPath) (n : Nat) (projected : Bool) (o : Owned) (ty : σ.Ty)
    (x : Path × σ.Ty) (v : Owned), Enough n o → x ∈ wildParts σ projected (some o) ty T extra → o.at? x.1 = some v →
      (x.1, v, x.2) ∈ tailValues σ n projected o ty extra
  | [], n, projected, o, ty, x, v, _, hx, hv => by
    rw [wildParts, List.mem_singleton] at hx
    subst hx
    have hv : o.at? [] = some v := hv
    rw [Writes.at_nil] at hv
    cases hv
    cases n <;> rw [tailValues] <;> exact List.mem_cons_self
  | s :: T, n, projected, o, ty, x, v, he, hx, hv => by
    obtain ⟨y, hy, z, hz, rfl⟩ := wildParts_cons.1 hx
    have hv : o.at? (y.1 ++ z.1) = some v := hv
    rw [rel_at?_append] at hv
    obtain ⟨w, hw, hv⟩ := Option.bind_eq_some_iff.1 hv
    have hne : y.1 ≠ [] := by
      intro h0
      have e := stepsTo_isEmpty (wildParts_steps [s] _ _ _ y hy)
      rw [h0] at e
      cases e
    obtain ⟨m, rfl, hm⟩ := Enough.path y.1 hne hw he
    have e : ((some o).bind fun a => a.at? y.1) = some w := hw
    rw [e] at hz
    obtain ⟨t, ht, hy⟩ := step_listed laws hy
    rw [tailValues]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨t, ht, mem_underParts.2
      ⟨y, hy, w, hw, (z.1, v, z.2), tail_listed laws T m false w y.2 z v hm hz hv, rfl⟩⟩)

/-- Each value that some path below a prefix leads to is among those listed. -/
theorem below_listed {extra : List Nat} (laws : StateLaws σ) {R T : SPath} {projected : Bool} {o v : Owned} {ty : σ.Ty}
    {x : Path × σ.Ty} (hx : x ∈ wildParts σ projected (some o) ty (R ++ T) extra) (hv : o.at? x.1 = some v) :
    (x.1, v, x.2) ∈ valuesBelow σ projected o ty R extra := by
  obtain ⟨y, hy, z, hz, rfl⟩ := wildParts_append R hx
  have hv : o.at? (y.1 ++ z.1) = some v := hv
  rw [rel_at?_append] at hv
  obtain ⟨w, hw, hv⟩ := Option.bind_eq_some_iff.1 hv
  have e : ((some o).bind fun a => a.at? y.1) = some w := hw
  rw [e, ← stepsTo_isEmpty (wildParts_steps R _ _ _ y hy)] at hz
  unfold valuesBelow
  exact mem_underParts.2 ⟨y, hy, w, hw, (z.1, v, z.2),
    tail_listed laws T w.size _ w y.2 z v (.inl (Nat.le_refl _)) hz hv, rfl⟩

/-- An entry that selects all there is at its start changes all of it. -/
theorem region_nil {ev : Term → Option Int} {base : SPath} {r : RowRegion} {c : ChangedPlace}
    (h : ({ r with path := base ++ r.path } : RowRegion).region ev = []) (hc : r.changed base = some c) :
    c.whole = true := by
  obtain ⟨path, sel, suffix⟩ := r
  cases sel with
  | whole =>
    simp [RowRegion.region] at h
    rw [← Option.some.inj hc]
    simp [ChangedPlace.whole, h]
  | _ => simp [RowRegion.region] at h

/-- What an entry selects at a path below a prefix, its changed place below
the prefix covers. -/
theorem tail_covered (laws : StateLaws σ) {idx : String → Option Int} {ev : Term → Option Int} {ty : σ.Ty}
    {w : Owned} {projected : Bool} {R T base : SPath} {r : RowRegion} {c : ChangedPlace}
    (hc : r.changed base = some c) {part : ObservedPart} (hn : part.support = false)
    (hk : KeysStored (some w) [] part.path)
    (hpart : part ∈ observePath σ idx (({ r with path := R ++ T ++ base ++ r.path } : RowRegion).region ev) [] ty
      (some w) projected) :
    ∃ p ∈ (c.belowAny R).partsIn σ projected w ty, p <+: part.path := by
  -- The observation follows the prefix, the tail and then the entry's own steps.
  have parted : ({ r with path := R ++ T ++ base ++ r.path } : RowRegion).region ev =
      pathSteps ev (R ++ T) ++ ({ r with path := base ++ r.path } : RowRegion).region ev := by
    rw [region_split, region_split, List.append_assoc (R ++ T), pathSteps_append ev (R ++ T)]
    simp only [List.append_assoc]
  rw [parted] at hpart
  have own := region_no_every ev { r with path := base ++ r.path }
  unfold ChangedPlace.belowAny
  by_cases hw : c.whole = true
  · rw [ite_eq_left hw]
    rw [pathSteps_append, List.append_assoc] at hpart
    exact contents_covered laws (steps_path ev R)
      (fun he => (List.mem_append.1 he).elim (path_no_every ev T) own) hn hk List.nil_prefix hpart
  · rw [ite_eq_right hw]
    have hne : ({ r with path := base ++ r.path } : RowRegion).region ev ≠ [] := fun h0 => hw (region_nil h0 hc)
    obtain ⟨x, hx, hp⟩ := walk_part laws own hn _ _ (steps_path ev (R ++ T)) (fun h0 => absurd h0 hne) [] ty (some w)
      projected hk hpart
    have flag := stepsTo_isEmpty (wildParts_steps _ _ _ _ x hx)
    have hb := from_part hx List.nil_prefix hp
    cases hv : w.at? x.1 with
    | none =>
      -- The tail leads to no value, so nothing is selected below it.
      have e : ((some w).bind fun a => a.at? x.1) = none := hv
      have hf : (projected && (R ++ T).isEmpty) = false := by
        rw [← flag]
        cases h0 : x.1 with
        | nil =>
          rw [h0, Writes.at_nil] at hv
          cases hv
        | cons _ _ => exact Bool.and_false _
      rw [hf, e] at hp
      cases hr : ({ r with path := base ++ r.path } : RowRegion).region ev with
      | nil => exact absurd hr hne
      | cons s o =>
        rw [hr] at hp
        exact none_part s o hp hn
    | some v =>
      have e : ((some w).bind fun a => a.at? x.1) = some v := hv
      have hk := hk.below x.1
      rw [e] at hp hk
      obtain ⟨p, hin, hpre⟩ := row_covered laws hc hn hk hb hp
      refine ⟨x.1 ++ p, ?_, hpre⟩
      show x.1 ++ p ∈ (valuesBelow σ projected w ty R).flatMap fun y =>
        (c.partsFrom σ (projected && y.1.isEmpty) y.2.1 y.2.2).map (y.1 ++ ·)
      refine List.mem_flatMap.2 ⟨(x.1, v, x.2), below_listed laws hx hv, List.mem_map.2 ⟨p, ?_, rfl⟩⟩
      show p ∈ c.partsFrom σ (projected && x.1.isEmpty) v x.2
      rw [flag]
      exact hin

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
      fun p hp hb q hq => at_below (L.own p hp (Or.imp id (fun a => ⟨a.1, a.2.1⟩) hb)) hq⟩
  · have hno : ∀ h, v.own name ≠ some (.owned h) := fun h h1 => hown ⟨h, h1⟩
    refine ⟨o, ?_, fun _ => rfl, fun h h1 => absurd h1 (hno h)⟩
    rw [Iterations.header_entering hw v hn hp (.inr hno)]
    exact Growing.contentValue_some ho

/-- The changed place of an entry of a call's row covers what the entry
selects. -/
theorem changedPlaceCoversRow : ChangedPlaceCoversRow := by
  intro σ idx ty w projected base r c laws hc part hpart hn hkeys
  have hk : KeysStored (some w) [] part.path := hkeys
  unfold RowRegion.parts at hpart
  obtain ⟨p, hp, h⟩ := row_covered laws hc hn hk List.nil_prefix hpart
  exact ⟨p, by rw [partsIn_here (changed_above hc)]; exact hp, h⟩

/-- The changed place of a write below an unknown tail covers what the write
selects wherever the tail leads. -/
theorem changedPlaceCoversTail : ChangedPlaceCoversTail := by
  intro σ idx ty w projected R T base r c laws hc part hpart hn hkeys
  have hk : KeysStored (some w) [] part.path := hkeys
  unfold RowRegion.parts at hpart
  exact tail_covered laws hc hn hk hpart

end Kernel
