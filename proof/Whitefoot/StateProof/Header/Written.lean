module

public import Whitefoot.StateProof.CallWrites.Fold
public import Whitefoot.StateProof.DomainAtom
public import Whitefoot.StateProof.Header.Names

/-!
# What a write through a reference writes is a place its changes name (STATE-5, #2128)

A write through a reference is made at the place the reference holds, which one
of its locations names (`RangeSource.within`), and at the parts the write's row
selects below it. `RangeSource.changes` gives a changed place for each
location, so one of them names what is written.

- `loc_named`, `loc_rooms`: what a row's changed place names below a value a
  location names, the location's changed place names from the root.
- `address_named`: the part a path below a reference leads to.
- `row_named`: the parts an entry of a call's row selects.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace HeaderPlaces

open CallWrites (placeOf physical_placeOf any_some)

variable {σ : StateSetting}

/-! ## The changed place of an entry -/

theorem anyOffsets_twice (P : SPath) : P.anyOffsets.anyOffsets = P.anyOffsets := by
  unfold SPath.anyOffsets
  rw [List.map_map]
  apply List.map_congr_left
  intro s _
  cases s <;> rfl

theorem takes_same {c d : ChangedPlace} (path : c.path.anyOffsets = d.path.anyOffsets) (word : c.word = d.word) :
    c.ownTakesIn d = true := by
  unfold ChangedPlace.ownTakesIn
  rw [path, word]
  cases d.word with
  | none => exact List.isPrefixOf_iff_prefix.2 (List.prefix_refl _)
  | some m => simp

/-- An entry's changed place below a path is its place below the root with the
path before it. -/
theorem changed_at {row : RowRegion} {c0 : ChangedPlace} (h : row.changed [] = some c0) (B : SPath) :
    row.changed B = some { c0 with path := B ++ c0.path } := by
  obtain ⟨path, sel, suffix⟩ := row
  cases sel with
  | measure m =>
    simp only [RowRegion.changed] at h ⊢
    split at h
    · next e =>
      rw [ite_eq_left e, ← Option.some.inj h]
      simp
    · cases h
  | _ =>
    rw [← Option.some.inj h]
    simp [RowRegion.changed]

theorem changed_root {row : RowRegion} {B : SPath} {c : ChangedPlace} (h : row.changed B = some c) :
    ∃ c0, row.changed [] = some c0 ∧ c = { c0 with path := B ++ c0.path } := by
  have some_ : ∃ c0, row.changed [] = some c0 := by
    obtain ⟨path, sel, suffix⟩ := row
    cases sel with
    | measure m =>
      simp only [RowRegion.changed] at h ⊢
      split at h
      · next e => exact ⟨_, ite_eq_left e⟩
      · cases h
    | _ => exact ⟨_, rfl⟩
  obtain ⟨c0, h0⟩ := some_
  exact ⟨c0, h0, Option.some.inj (h.symm.trans (changed_at h0 B))⟩

/-- An entry whose place has no step and no word writes the whole. -/
theorem changed_nil {row : RowRegion} {c0 : ChangedPlace} (h : row.changed [] = some c0) (path : c0.path = [])
    (word : c0.word = none) : row = { path := [] } := by
  obtain ⟨p, sel, suffix⟩ := row
  cases sel with
  | whole =>
    rw [← Option.some.inj h] at path
    have path : [] ++ p ++ suffix = [] := path
    obtain ⟨h1, rfl⟩ := List.append_eq_nil_iff.1 path
    obtain rfl : p = [] := h1
    rfl
  | measure m =>
    simp only [RowRegion.changed] at h
    split at h
    · rw [← Option.some.inj h] at word
      cases word
    · cases h
  | _ =>
    rw [← Option.some.inj h] at path
    have path : [] ++ p ++ (SStep.index "*" :: suffix) = [] := path
    exact absurd (List.append_eq_nil_iff.1 path).2 (List.cons_ne_nil _ _)

/-! ## What a place names below a value -/

/-- A place at or below one of the set. -/
def Under (F : Tagged → Prop) (s : Tagged) : Prop := ∃ a b, s = a ++ b ∧ F a

theorem Under.more {F : Tagged → Prop} {s : Tagged} (h : Under F s) (r : Tagged) : Under F (s ++ r) := by
  obtain ⟨a, b, rfl, h⟩ := h
  exact ⟨a, b ++ r, List.append_assoc _ _ _, h⟩

theorem TagNames.after {c0 : ChangedPlace} {B : SPath} {projected : Bool} {ty at_ : σ.Ty} {s r : Tagged}
    (h : TagSteps σ projected ty B s at_) (flag : (projected && s.isEmpty) = false) (own : TagNames σ c0 false at_ r) :
    Under (TagNames σ { c0 with path := B ++ c0.path } projected ty) (s ++ r) := by
  have flags : ∀ x : Tagged, (projected && (s ++ x).isEmpty) = false := fun x => by
    rw [empty_append, ← Bool.and_assoc, flag, Bool.false_and]
  have on : ∀ {P : SPath} {s' : Tagged} {t : σ.Ty}, TagSteps σ false at_ P s' t →
      TagSteps σ projected ty (B ++ P) (s ++ s') t := fun steps => h.append (by rw [flag]; exact steps)
  cases own with
  | part hw hl steps => exact TagSteps.named (c := { c0 with path := B ++ c0.path }) hw (on steps)
  | @slots s' b t x hw hl steps he hb =>
    have ne : c0.path ≠ [] := fun h0 => by rw [h0] at hl; cases hl
    have last : (B ++ c0.path).getLast? = some (.index x) := by
      rw [List.getLast?_append, hl]
      rfl
    have steps' : TagSteps σ projected ty (B ++ c0.path).dropLast (s ++ s') t := by
      rw [List.dropLast_append_of_ne_nil ne]
      exact on steps
    rw [Bool.false_and] at hb
    exact ⟨s ++ s' ++ b, [], by simp, .slots hw last steps' he (by rw [flags]; exact hb)⟩
  | @word s' b t m w hw hr steps hm =>
    exact ⟨s ++ s' ++ b, [], by simp, .word hw (flags s') (on steps) hm⟩

theorem TagRooms.after {c0 : ChangedPlace} {B : SPath} {projected : Bool} {ty at_ : σ.Ty} {s r : Tagged}
    (h : TagSteps σ projected ty B s at_) (flag : (projected && s.isEmpty) = false) (own : TagRooms σ c0 false at_ r) :
    TagRooms σ { c0 with path := B ++ c0.path } projected ty (s ++ r) := by
  cases own with
  | @room s' b t m w q hw hr steps he hm hb =>
    have steps' : TagSteps σ projected ty (B ++ c0.path) (s ++ s') t := h.append (by rw [flag]; exact steps)
    rw [← List.append_assoc]
    exact .room hw (by rw [empty_append, ← Bool.and_assoc, flag, Bool.false_and]) steps' he hm hb

/-- A path into a run starts with an offset. -/
theorem TagSteps.strip (laws : StateLaws σ) {arr el t : σ.Ty} {Q : SPath} {s : Tagged} (he : σ.element arr = some el)
    (h : TagSteps σ true arr Q s t) : (Q = [] ∧ s = [] ∧ t = arr) ∨
      ∃ x rest e s', Q = .index x :: rest ∧ s = e :: s' ∧ TagSteps σ false el rest s' t := by
  cases h with
  | here => exact .inl ⟨rfl, rfl, rfl⟩
  | field hf _ => exact (no_field laws (by rw [StateSetting.wild_of_element he]; rfl) hf).elim
  | payload hv hf hn _ => exact (no_payload laws (by rw [StateSetting.wild_of_element he]; rfl) hv hf hn).elim
  | @index _ _ el' _ x b e rest s he' hb steps =>
    rw [StateSetting.wild_of_element he] at he'
    cases he'
    obtain rfl : b = [] := List.map_eq_nil_iff.1 (show b.map Prod.snd = [] from hb)
    exact .inr ⟨x, rest, e, s, rfl, rfl, steps⟩

theorem anyOffsets_join {B rest : SPath} {x : String} :
    SPath.anyOffsets ((B ++ [.index "*"]) ++ rest) = SPath.anyOffsets (B ++ .index x :: rest) := by
  simp [SPath.anyOffsets]

/-- What an entry names of a run, its place below the run's names of the value
that has the elements. -/
theorem TagNames.afterRun (laws : StateLaws σ) {row : RowRegion} {c0 : ChangedPlace} (hc : row.changed [] = some c0)
    {root : String} {B : SPath} {projected : Bool} {ty arr el : σ.Ty} {s r1 r2 r : Tagged} {e0 : Option Nat × Nat}
    (h : TagSteps σ projected ty (B ++ [.index "*"]) s el) (he : σ.element arr = some el)
    (own : TagNames σ c0 true arr r1) (eq : e0 :: r = r1 ++ r2) :
    ∃ c, ReferentPlace.changed { root, path := B, elements := true } row = some c ∧
      Under (TagNames σ c projected ty) (s ++ r) := by
  have full : s.isEmpty = false := by rw [h.empty]; simp
  have flags : ∀ x : Tagged, (projected && (s ++ x).isEmpty) = false := fun x => by
    rw [empty_append, full, Bool.false_and, Bool.and_false]
  by_cases hr : row = { path := [] }
  · refine ⟨{ path := B ++ [.index "*"] }, ?_, ?_⟩
    · unfold ReferentPlace.changed
      simp [hr]
    · exact Under.more (TagSteps.named (c := { path := B ++ [.index "*"] }) rfl h) r
  refine ⟨{ c0 with path := B ++ c0.path }, ?_, ?_⟩
  · unfold ReferentPlace.changed
    rw [ite_eq_right (by simp [hr])]
    exact changed_at hc B
  have on : ∀ {x : String} {rest : SPath} {s' : Tagged} {t : σ.Ty}, TagSteps σ false el rest s' t →
      TagSteps σ projected ty (B ++ .index x :: rest) (s ++ s') t := fun steps =>
    (h.append (by rw [full, Bool.and_false]; exact steps)).wide anyOffsets_join
  cases own with
  | @part _ t hw hl steps =>
    rcases steps.strip laws he with ⟨path, _⟩ | ⟨x, rest, e, s', path, rfl, inner⟩
    · exact absurd (changed_nil hc path hw) hr
    · obtain ⟨_, rfl⟩ := List.cons.inj (show e0 :: r = e :: (s' ++ r2) from eq)
      have whole : TagSteps σ projected ty (B ++ c0.path) (s ++ s') t := by
        rw [path]
        exact on inner
      rw [← List.append_assoc]
      exact Under.more (TagSteps.named (c := { c0 with path := B ++ c0.path }) hw whole) r2
  | @slots s' b t x hw hl steps he' hb =>
    have split := last_split c0.path _ hl
    have last : (B ++ c0.path).getLast? = some (.index x) := by
      rw [List.getLast?_append, hl]
      rfl
    rcases steps.strip laws he with ⟨path, rfl, rfl⟩ | ⟨y, rest, e, s'', path, rfl, inner⟩
    · have whole : TagSteps σ projected ty (B ++ c0.path) s el := by
        rw [split, path]
        exact h.wide (by simp [SPath.anyOffsets])
      exact Under.more (TagSteps.named (c := { c0 with path := B ++ c0.path }) hw whole) r
    · obtain ⟨_, rfl⟩ := List.cons.inj (show e0 :: r = e :: (s'' ++ b ++ r2) from by simpa using eq)
      have ne : c0.path ≠ [] := fun h0 => by rw [h0] at hl; cases hl
      have steps' : TagSteps σ projected ty (B ++ c0.path).dropLast (s ++ s'') t := by
        rw [List.dropLast_append_of_ne_nil ne, path]
        exact on inner
      refine ⟨s ++ s'' ++ b, r2, by simp, .slots hw last steps' he' ?_⟩
      rw [flags]
      simpa using hb
  | @word s' b t m w hw hr' steps hm =>
    rcases steps.strip laws he with ⟨path, rfl, rfl⟩ | ⟨y, rest, e, s'', path, rfl, inner⟩
    · cases hr'
    · obtain ⟨_, rfl⟩ := List.cons.inj (show e0 :: r = e :: (s'' ++ b ++ r2) from by simpa using eq)
      have whole : TagSteps σ projected ty (B ++ c0.path) (s ++ s'') t := by
        rw [path]
        exact on inner
      exact ⟨s ++ s'' ++ b, r2, by simp, .word hw (flags s'') whole hm⟩

/-! ## A location's changed place -/

/-- The steps of a location's shape, below a known prefix from a value the
types' steps lead to there. -/
def LocSteps (σ : StateSetting) (l : HeaderLoc) (last : SPath) (projected : Bool) (ty : σ.Ty) (s : Tagged) (at_ : σ.Ty) :
    Prop :=
  if l.cover = true then ∃ T s1 s2 t, s = s1 ++ s2 ∧ TagSteps σ projected ty (l.storage ++ T) s1 t ∧
    TagSteps σ (projected && s1.isEmpty) t (shapeStorage l.suffix ++ last) s2 at_
  else TagSteps σ projected ty (l.storage ++ last) s at_

/-- A part at or below a prefix is reached by steps of the types. -/
theorem partsBelow_tags {projected : Bool} {w : Owned} {ty : σ.Ty} {R : SPath} {y : Path × σ.Ty}
    (h : y ∈ partsBelow σ projected w ty R) : ∃ T, TagSteps σ projected ty (R ++ T) (tagsTo (some w) y.1) y.2 := by
  rcases List.mem_append.1 h with h | h
  · exact ⟨[], by rw [List.append_nil]; exact wildParts_tags _ _ _ _ y h⟩
  · obtain ⟨u, hu, h⟩ := List.mem_flatMap.1 h
    obtain ⟨s, _, h⟩ := List.mem_flatMap.1 h
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
    obtain ⟨held, T, hT⟩ := valuesBelow_tags hu
    refine ⟨T ++ [s], ?_⟩
    show TagSteps σ projected ty (R ++ (T ++ [s])) (tagsTo (some w) (u.1 ++ z.1)) z.2
    rw [← List.append_assoc, tagsTo_append, Option.bind_some, held]
    refine hT.append ?_
    rw [tags_isEmpty]
    exact wildParts_tags _ _ _ _ z hz

theorem names_steps (laws : StateLaws σ) {l : HeaderLoc} {projected : Bool} {w : Owned} {ty at_ : σ.Ty} {q : Path}
    (h : l.names σ projected w ty at_ q = true) :
    LocSteps σ l (if l.mode.isSome = true then [.index "*"] else []) projected ty (tagsTo (some w) q) at_ := by
  unfold HeaderLoc.names at h
  dsimp only at h
  unfold LocSteps
  cases hc : l.cover with
  | false =>
    rw [hc, ite_eq_right Bool.false_ne_true] at h
    rw [ite_eq_right Bool.false_ne_true]
    obtain ⟨x, hx, e⟩ := List.any_eq_true.1 h
    obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.1 e
    have own := wildParts_tags _ _ _ _ x hx
    rw [beq_iff_eq.1 e1, laws.same_ty _ _ e2] at own
    exact own
  | true =>
    rw [hc, ite_eq_left (rfl : true = true)] at h
    rw [ite_eq_left (rfl : true = true)]
    obtain ⟨x, hx, e⟩ := List.any_eq_true.1 h
    obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.1 e
    have e1 : y.1 ++ z.1 = q := beq_iff_eq.1 e1
    have e2 : z.2 = at_ := laws.same_ty _ _ e2
    obtain ⟨T, hT⟩ := partsBelow_tags hy
    have own := wildParts_tags _ _ _ _ z hz
    refine ⟨T, tagsTo (some w) y.1, tagsTo (w.at? y.1) z.1, y.2, ?_, hT, ?_⟩
    · rw [← e1, tagsTo_append, Option.bind_some]
    · rw [tags_isEmpty, ← e2]
      exact own

/-- A selected place ends exactly one slot below the named map's
table. Only the path to the map is enumerated, so a first insertion
has the same evidence as a write to a stored key. -/
theorem namesEntry_steps (laws : StateLaws σ) {l : HeaderLoc} {projected : Bool} {w : Owned}
    {ty el : σ.Ty} {q : Path} (h : l.namesEntry σ projected w ty el q = true) :
    ∃ p map i s tc, q = p ++ [Layout.slots, i] ∧
      w.at? (p ++ [Layout.slots]) = some (.keyed s) ∧
      σ.rangeCells = some tc ∧ tc.keyed map = true ∧ tc.elem map = some el ∧
      LocSteps σ l [] projected ty (tagsTo (some w) p) map := by
  unfold HeaderLoc.namesEntry at h
  obtain ⟨_, found⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨⟨p, map⟩, path, test⟩ := List.any_eq_true.mp found
  simp only [Bool.and_eq_true] at test
  obtain ⟨⟨⟨typed, pre⟩, len⟩, table⟩ := test
  obtain ⟨tc, cells, key⟩ := any_some typed
  obtain ⟨keyed, elem⟩ := Bool.and_eq_true_iff.mp key
  obtain ⟨u, hu, same⟩ := any_some elem
  have equal : u = el := laws.same_ty _ _ same
  subst u
  obtain ⟨rest, eq⟩ := List.isPrefixOf_iff_prefix.mp pre
  have length : q.length = p.length + 2 := beq_iff_eq.mp len
  have size : rest.length = 1 := by
    have n := congrArg List.length eq
    simp only [List.length_append, List.length_cons, List.length_nil] at n
    omega
  obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp size
  obtain ⟨s, slots⟩ : ∃ s, w.at? (p ++ [Layout.slots]) = some (.keyed s) := by
    split at table
    · exact ⟨_, by assumption⟩
    · cases table
  rw [List.append_assoc, List.singleton_append] at eq
  refine ⟨p, map, i, s, tc, eq.symm, slots, cells, keyed, hu, ?_⟩
  unfold LocSteps
  cases cover : l.cover with
  | false =>
    rw [cover, ite_eq_right Bool.false_ne_true] at path
    rw [ite_eq_right Bool.false_ne_true, List.append_nil]
    exact wildParts_tags _ _ _ _ (p, map) path
  | true =>
    rw [cover, ite_eq_left rfl] at path
    rw [ite_eq_left rfl]
    obtain ⟨y, hy, mem⟩ := List.mem_flatMap.mp path
    obtain ⟨z, hz, eq⟩ := List.mem_map.mp mem
    obtain ⟨held, T, steps⟩ := valuesBelow_tags hy
    cases eq
    refine ⟨T, tagsTo (some w) y.1, tagsTo (some y.2.1) z.1, y.2.2, ?_, steps, ?_⟩
    · rw [tagsTo_append, Option.bind_some, held]
    · rw [tags_isEmpty, List.append_nil]
      exact wildParts_tags _ _ _ _ z hz

/-- Append the captured slot to the steps naming a map. The slot
number comes from the physical path, including for an absent key. -/
theorem LocSteps.entry (laws : StateLaws σ) {l : HeaderLoc} {projected : Bool} {ty map el : σ.Ty}
    {p : Path} {w : Owned} (steps : LocSteps σ l [] projected ty (tagsTo (some w) p) map)
    (single : (projected && p.isEmpty) = false) (entry : σ.entry map = some el) (i : Nat) :
    LocSteps σ l [.index "*"] projected ty (tagsTo (some w) (p ++ [Layout.slots, i])) el := by
  have wild : σ.wildElement map = some el := by
    rw [StateSetting.wildElement, (laws.entry_alone _ _ entry).1]
    exact entry
  have slot : TagSteps σ false map [.index "*"] (tagsTo (w.at? p) [Layout.slots, i]) el := by
    refine .index (b := [((w.at? p).bind Owned.tag?, Layout.slots)]) wild ?_ (.here _ _)
    exact (laws.entry_slots _ _ entry).symm
  rw [tagsTo_append, Option.bind_some]
  unfold LocSteps at steps ⊢
  split at steps
  · next cover =>
    rw [ite_eq_left cover]
    obtain ⟨T, a, b, t, eq, above, below⟩ := steps
    rw [List.append_nil] at below
    rw [eq, List.append_assoc]
    refine ⟨T, a, _, t, rfl, above, below.append ?_⟩
    rw [Bool.and_assoc, ← empty_append, ← eq, tags_isEmpty, single]
    exact slot
  · next plain =>
    rw [ite_eq_right plain]
    rw [List.append_nil] at steps
    refine steps.append ?_
    rw [tags_isEmpty, single]
    exact slot

/-- Recover the selected entry from the view's element type. A projected
root is a run, so its map lies strictly below the projection. -/
theorem namesEntry_loc (laws : StateLaws σ) {l : HeaderLoc} {projected : Bool} {w : Owned}
    {ty view el : σ.Ty} {q : Path} (h : l.namesEntry σ projected w ty el q = true)
    (viewed : σ.entryElement view = some el) (elem : σ.element view = some el)
    (proj : projected = true → (σ.element ty).isSome = true) :
    LocSteps σ l [.index "*"] projected ty (tagsTo (some w) q) el := by
  obtain ⟨p, map, i, _, tc, rfl, _, cells, keyed, member, steps⟩ := namesEntry_steps laws h
  unfold StateSetting.entryElement at viewed
  rw [cells, Option.bind_some] at viewed
  have entry := (laws.entries_viewed tc map view el el cells keyed member viewed elem).1
  refine steps.entry laws ?_ entry i
  apply Bool.eq_false_iff.mpr
  intro both
  obtain ⟨yes, empty⟩ := Bool.and_eq_true_iff.mp both
  obtain rfl := List.isEmpty_iff.mp empty
  have whole : ∀ {pj : Bool} {a b : σ.Ty} {P : SPath} {s : Tagged},
      TagSteps σ pj a P s b → s = [] → b = a := by
    intro pj a b P s path nil
    have e := path.empty
    rw [nil] at e
    exact (path.whole (List.isEmpty_iff.mp e.symm)).2
  have same : map = ty := by
    unfold LocSteps at steps
    split at steps
    · obtain ⟨_, _, _, _, eq, above, below⟩ := steps
      obtain ⟨a, b⟩ := List.append_eq_nil_iff.mp eq.symm
      exact (whole below b).trans (whole above a)
    · exact whole steps rfl
  have valid := proj yes
  rw [← same, (laws.entry_alone _ _ entry).1] at valid
  cases valid

/-- What an entry's own place names of the value a location names, or of the
run it names an element of. -/
def OwnNames (σ : StateSetting) (l : HeaderLoc) (row : RowRegion) (at_ : σ.Ty) (r : Tagged) : Prop :=
  ∀ c0, row.changed [] = some c0 →
    (l.mode.isSome = false ∧ Under (TagNames σ c0 false at_) r) ∨
      (l.mode.isSome = true ∧ ∃ arr e, σ.element arr = some at_ ∧ Under (TagNames σ c0 true arr) (e :: r))

theorem base_named (laws : StateLaws σ) {l : HeaderLoc} {row : RowRegion} {c1 : ChangedPlace} {B : SPath}
    {projected : Bool} {ty at_ : σ.Ty} {s r : Tagged}
    (hc : ReferentPlace.changed { root := l.root, path := B, elements := l.mode.isSome } row = some c1)
    (steps : TagSteps σ projected ty (B ++ if l.mode.isSome = true then [.index "*"] else []) s at_)
    (flag : (projected && s.isEmpty) = false) (own : OwnNames σ l row at_ r) :
    c1.above = none ∧ Under (TagNames σ c1 projected ty) (s ++ r) := by
  unfold OwnNames at own
  cases hm : l.mode.isSome with
  | false =>
    rw [hm] at hc steps own
    rw [ite_eq_right Bool.false_ne_true, List.append_nil] at steps
    have hc : row.changed B = some c1 := hc
    refine ⟨changed_above hc, ?_⟩
    obtain ⟨c0, h0, rfl⟩ := changed_root hc
    rcases own c0 h0 with ⟨_, a, b, rfl, n⟩ | ⟨h, _⟩
    · rw [← List.append_assoc]
      exact Under.more (TagNames.after steps flag n) b
    · cases h
  | true =>
    rw [hm] at hc steps own
    rw [ite_eq_left (rfl : true = true)] at steps
    have some_ : (∃ c0, row.changed [] = some c0) ∧ c1.above = none := by
      by_cases hr : row = { path := [] }
      · subst hr
        exact ⟨⟨_, rfl⟩, by rw [← Option.some.inj hc]⟩
      · unfold ReferentPlace.changed at hc
        rw [ite_eq_right (by simp [hr])] at hc
        obtain ⟨c0, h0, _⟩ := changed_root hc
        exact ⟨⟨c0, h0⟩, changed_above hc⟩
    obtain ⟨⟨c0, h0⟩, above⟩ := some_
    rcases own c0 h0 with ⟨h, _⟩ | ⟨_, arr, e, he, a, b, eq, n⟩
    · cases h
    · obtain ⟨c, h1, u⟩ := TagNames.afterRun laws h0 (root := l.root) steps he n eq
      rw [hc] at h1
      cases h1
      exact ⟨above, u⟩

theorem under_plain {c : ChangedPlace} (ha : c.above = none) {projected : Bool} {ty : σ.Ty} {s : Tagged}
    (h : Under (TagNames σ c projected ty) s) :
    Under (FromEach σ (TagNames σ { c with path := c.path.anyOffsets }) { c with path := c.path.anyOffsets } projected ty)
      s := by
  obtain ⟨p, w, above⟩ := c
  obtain rfl : above = none := ha
  obtain ⟨a, b, rfl, n⟩ := h
  obtain ⟨a1, a2, rfl, taken⟩ :=
    TagNames.taken (d := { path := p, word := w })
      (c := { path := SPath.anyOffsets p, word := w }) (takes_same (anyOffsets_twice _) rfl) n
  exact ⟨a1, a2 ++ b, List.append_assoc _ _ _, taken⟩

theorem under_cover {c : ChangedPlace} (ha : c.above = none) {R T : SPath} {projected : Bool} {ty t : σ.Ty}
    {s r : Tagged} (steps : TagSteps σ projected ty (R ++ T) s t)
    (h : Under (TagNames σ c (projected && s.isEmpty) t) r) :
    Under (FromEach σ (TagNames σ (ChangedPlace.belowAny R { c with path := c.path.anyOffsets }))
      (ChangedPlace.belowAny R { c with path := c.path.anyOffsets }) projected ty) (s ++ r) := by
  obtain ⟨p, w, above⟩ := c
  obtain rfl : above = none := ha
  by_cases whole : ({ path := SPath.anyOffsets p, word := w } : ChangedPlace).whole = true
  · have e : ChangedPlace.belowAny R { path := SPath.anyOffsets p, word := w } = { path := R } := ite_eq_left whole
    show Under (FromEach σ (TagNames σ (ChangedPlace.belowAny R { path := SPath.anyOffsets p, word := w }))
      (ChangedPlace.belowAny R { path := SPath.anyOffsets p, word := w }) projected ty) (s ++ r)
    rw [e]
    obtain ⟨a, b, rfl, n⟩ := TagNames.further (c := { path := R }) rfl
      (prefix_steps (List.isPrefixOf_iff_prefix.2 (List.prefix_refl _))) steps
    exact ⟨a, b ++ r, List.append_assoc _ _ _, n⟩
  · have e : ChangedPlace.belowAny R { path := SPath.anyOffsets p, word := w } =
        { path := SPath.anyOffsets p, word := w, above := some R } := ite_eq_right whole
    show Under (FromEach σ (TagNames σ (ChangedPlace.belowAny R { path := SPath.anyOffsets p, word := w }))
      (ChangedPlace.belowAny R { path := SPath.anyOffsets p, word := w }) projected ty) (s ++ r)
    rw [e]
    obtain ⟨a, b, rfl, n⟩ := h
    obtain ⟨a1, a2, rfl, taken⟩ := TagNames.taken (d := { path := p, word := w })
      (c := { path := SPath.anyOffsets p, word := w, above := some R })
      (takes_same (anyOffsets_twice _) rfl) n
    refine ⟨s ++ a1, a2 ++ b, by simp, ?_⟩
    show ∃ T s1 t r, TagSteps σ projected ty (R ++ T) s1 t ∧ TagNames σ _ (projected && s1.isEmpty) t r ∧
      s ++ a1 = s1 ++ r
    exact ⟨T, s, t, a1, steps, taken, rfl⟩

/-- What an entry names of what a reference holds, its place below the
location that names the held place names from the root. -/
theorem loc_named_of_steps (laws : StateLaws σ) {l : HeaderLoc} {projected : Bool} {ty at_ : σ.Ty} {w : Owned} {q : Path}
    (flag : (projected && q.isEmpty) = false)
    (steps : LocSteps σ l (if l.mode.isSome then [.index "*"] else []) projected ty (tagsTo (some w) q) at_) {row : RowRegion}
    {root : String} {c : ChangedPlace} (hc : l.changed row = some (root, c)) {r : Tagged}
    (own : OwnNames σ l row at_ r) :
    Under (FromEach σ (TagNames σ c) c projected ty) (tagsTo (some w) q ++ r) := by
  unfold HeaderLoc.changed at hc
  dsimp only at hc
  obtain ⟨c1, h1, e⟩ := Option.map_eq_some_iff.1 hc
  unfold LocSteps at steps
  cases hv : l.cover with
  | false =>
    rw [hv, ite_eq_right Bool.false_ne_true] at h1 e steps
    obtain ⟨_, rfl⟩ := Prod.mk.inj e
    obtain ⟨ha, u⟩ := base_named laws h1 steps (by rw [tags_isEmpty]; exact flag) own
    exact under_plain ha u
  | true =>
    rw [hv, ite_eq_left (rfl : true = true)] at h1 e steps
    obtain ⟨_, rfl⟩ := Prod.mk.inj e
    obtain ⟨T, s1, s2, t, eq, first, rest⟩ := steps
    obtain ⟨ha, u⟩ := base_named laws h1 rest
      (by rw [Bool.and_assoc, ← empty_append, ← eq, tags_isEmpty]; exact flag) own
    rw [eq, List.append_assoc]
    exact under_cover ha first u

theorem loc_named (laws : StateLaws σ) {l : HeaderLoc} {projected : Bool} {ty at_ : σ.Ty} {w : Owned} {q : Path}
    (flag : (projected && q.isEmpty) = false) (names : l.names σ projected w ty at_ q = true) {row : RowRegion}
    {root : String} {c : ChangedPlace} (hc : l.changed row = some (root, c)) {r : Tagged}
    (own : OwnNames σ l row at_ r) :
    Under (FromEach σ (TagNames σ c) c projected ty) (tagsTo (some w) q ++ r) :=
  loc_named_of_steps laws flag (names_steps laws names) hc own

/-- A row applied to a selected entry names the write at its actual
slot, even when only the prefix above that slot is stored. -/
theorem selected_loc_named (laws : StateLaws σ) {l : HeaderLoc} {projected : Bool} {ty view el : σ.Ty}
    {w : Owned} {q : Path} (h : l.namesEntry σ projected w ty el q = true)
    (viewed : σ.entryElement view = some el) (elem : σ.element view = some el)
    (proj : projected = true → (σ.element ty).isSome = true)
    {row : RowRegion} {root : String} {c : ChangedPlace} (hc : l.changed row = some (root, c))
    {r : Tagged} (own : OwnNames σ l row el r) :
    Under (FromEach σ (TagNames σ c) c projected ty) (tagsTo (some w) q ++ r) := by
  have steps := namesEntry_loc laws h viewed elem proj
  have mode : l.mode.isSome = true := (Bool.and_eq_true_iff.mp h).1
  refine loc_named_of_steps laws ?_ ?_ hc own
  · obtain ⟨_, _, _, _, _, rfl, _⟩ := namesEntry_steps laws h
    simp
  · rw [ite_eq_left mode]
    exact steps

/-- So are the slot sequences of the windows whose measures the entry lists,
below one place. -/
theorem loc_rooms (laws : StateLaws σ) {l : HeaderLoc} {projected : Bool} {ty at_ : σ.Ty} {w : Owned} {q : Path}
    (flag : (projected && q.isEmpty) = false) (names : l.names σ projected w ty at_ q = true) {row : RowRegion}
    {root : String} {c : ChangedPlace} (hc : l.changed row = some (root, c)) {r : Tagged} (mode : l.mode.isSome = false)
    {c0 : ChangedPlace} (h0 : row.changed [] = some c0) (own : TagRooms σ c0 false at_ r) :
    FromEach σ (TagRooms σ c) c projected ty (tagsTo (some w) q ++ r) ∨
      Under (FromEach σ (TagNames σ c) c projected ty) (tagsTo (some w) q ++ r) := by
  unfold HeaderLoc.changed at hc
  dsimp only at hc
  obtain ⟨c1, h1, e⟩ := Option.map_eq_some_iff.1 hc
  have steps := names_steps laws names
  unfold LocSteps at steps
  rw [mode, ite_eq_right Bool.false_ne_true] at steps
  rw [mode] at h1
  have base : ∀ {B : SPath} {pj : Bool} {ty' : σ.Ty} {s : Tagged},
      ReferentPlace.changed { root := l.root, path := B, elements := false } row = some c1 →
      TagSteps σ pj ty' (B ++ []) s at_ → (pj && s.isEmpty) = false →
      c1.above = none ∧ TagRooms σ c1 pj ty' (s ++ r) := by
    intro B pj ty' s hc steps flag
    rw [List.append_nil] at steps
    have hc : row.changed B = some c1 := hc
    refine ⟨changed_above hc, ?_⟩
    obtain rfl := Option.some.inj (hc.symm.trans (changed_at h0 B))
    exact TagRooms.after steps flag own
  cases hv : l.cover with
  | false =>
    rw [hv, ite_eq_right Bool.false_ne_true] at h1 e steps
    obtain ⟨_, rfl⟩ := Prod.mk.inj e
    obtain ⟨ha, u⟩ := base h1 steps (by rw [tags_isEmpty]; exact flag)
    obtain ⟨p, m, above⟩ := c1
    obtain rfl : above = none := ha
    rcases TagRooms.taken (d := { path := p, word := m })
      (c := { path := SPath.anyOffsets p, word := m }) (takes_same (anyOffsets_twice _) rfl) u with
      n | ⟨a, b, eq, n⟩
    · exact .inl n
    · exact .inr ⟨a, b, eq, n⟩
  | true =>
    rw [hv, ite_eq_left (rfl : true = true)] at h1 e steps
    obtain ⟨_, rfl⟩ := Prod.mk.inj e
    obtain ⟨T, s1, s2, t, eq, first, rest⟩ := steps
    obtain ⟨ha, u⟩ := base h1 rest (by rw [Bool.and_assoc, ← empty_append, ← eq, tags_isEmpty]; exact flag)
    obtain ⟨p, m, above⟩ := c1
    obtain rfl : above = none := ha
    rw [eq, List.append_assoc]
    have word : m ≠ none := by
      rintro rfl
      generalize s2 ++ r = path at u
      cases u with
      | room hw => cases hw
    have e : ChangedPlace.belowAny l.storage { path := SPath.anyOffsets p, word := m } =
        { path := SPath.anyOffsets p, word := m, above := some l.storage } := ite_eq_right (by
      cases m with
      | none => exact absurd rfl word
      | some m => simp [ChangedPlace.whole])
    show FromEach σ (TagRooms σ (ChangedPlace.belowAny l.storage { path := SPath.anyOffsets p, word := m }))
        (ChangedPlace.belowAny l.storage { path := SPath.anyOffsets p, word := m }) projected ty (s1 ++ (s2 ++ r)) ∨
      Under (FromEach σ (TagNames σ (ChangedPlace.belowAny l.storage { path := SPath.anyOffsets p, word := m }))
        (ChangedPlace.belowAny l.storage { path := SPath.anyOffsets p, word := m }) projected ty) (s1 ++ (s2 ++ r))
    rw [e]
    rcases TagRooms.taken (d := { path := p, word := m })
      (c := { path := SPath.anyOffsets p, word := m, above := some l.storage })
      (takes_same (anyOffsets_twice _) rfl) u with n | ⟨a, b, eq', n⟩
    · refine .inl ?_
      show ∃ T s1' t r', TagSteps σ projected ty (l.storage ++ T) s1' t ∧ TagRooms σ _ (projected && s1'.isEmpty) t r' ∧
        s1 ++ (s2 ++ r) = s1' ++ r'
      exact ⟨T, s1, t, _, first, n, rfl⟩
    · refine .inr ⟨s1 ++ a, b, by rw [eq', List.append_assoc], ?_⟩
      show ∃ T s1' t r', TagSteps σ projected ty (l.storage ++ T) s1' t ∧ TagNames σ _ (projected && s1'.isEmpty) t r' ∧
        s1 ++ a = s1' ++ r'
      exact ⟨T, s1, t, a, first, n, rfl⟩

/-! ## The path of a version that a place has -/

/-- The elements a range capture holds lie apart. -/
def ApartIn (parent : Option Held) : Prop := ∀ b es ks, parent = some (.range b es ks) → placesApart es = true

theorem versionPath_append {src : RangeSource} {base : Option Place} {parent : Option Held} {p : Place} {q : Path}
    (apart : ApartIn parent) (h : src.versionPath base parent p = some q) (t : Path) :
    src.versionPath base parent ⟨p.root, p.path ++ t⟩ = some (q ++ t) := by
  have lands := (versionPath_lands h).append t
  cases hp : src.projection with
  | none =>
    rw [hp] at lands
    obtain ⟨b, rfl, e⟩ := lands
    rw [e]
    exact versionPath_plain hp b parent _
  | some c =>
    rw [hp] at lands
    obtain ⟨b, es, ks, i, e, tail, rfl, he, eq, place⟩ := lands
    have cov : e.covers ⟨e.root, e.path ++ tail⟩ = true := covers_append e tail
    have found : es.find? (fun q => q.covers ⟨e.root, e.path ++ tail⟩) = some e := by
      cases hf : es.find? (fun q => q.covers ⟨e.root, e.path ++ tail⟩) with
      | none => exact absurd cov (List.find?_eq_none.1 hf e (List.mem_of_getElem? he))
      | some f =>
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (List.mem_of_find?_eq_some hf)
        have same := placesApart_index (apart b es ks rfl) hj he (by simpa using List.find?_some hf) cov
        rw [same, he] at hj
        exact hj.symm
    rw [place, eq]
    unfold RangeSource.versionPath
    rw [hp]
    simp [found, idxOf_nodup (placesApart_nodup (apart b es ks rfl)) he]

/-- A path of a range formal's version starts with an element. -/
theorem versionPath_flag {src : RangeSource} {base : Option Place} {parent : Option Held} {p : Place} {q : Path}
    (h : src.versionPath base parent p = some q) : (src.projection.isSome && q.isEmpty) = false := by
  have lands := versionPath_lands h
  cases hp : src.projection with
  | none => rfl
  | some c =>
    rw [hp] at lands
    obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := lands
    rfl

/-! ## A path below a reference -/

theorem mapM_to {α β : Type} {g : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM g = some r →
    ∀ {i : Nat} {a : α}, l[i]? = some a → ∃ b, r[i]? = some b ∧ g a = some b
  | [], _, _, _, _, h => by simp at h
  | x :: l, r, h, i, a, ha => by
    obtain ⟨c, r', rfl, hc, hl⟩ := DomainAtom.mapM_cons_some h
    cases i with
    | zero =>
      have e : x = a := by simpa using ha
      exact ⟨c, rfl, e ▸ hc⟩
    | succ i =>
      obtain ⟨b, hb, hg⟩ := mapM_to hl (i := i) (a := a) (by simpa using ha)
      exact ⟨b, by simpa using hb, hg⟩

/-- The walk along a path takes its steps. -/
theorem walkPath_tags {idx : String → Option Int} : ∀ (P : SPath) (w : Owned) (ty : σ.Ty) {q : Path} {t : σ.Ty},
    walkPath σ idx w ty P = some (q, t) → TagSteps σ false ty P (tagsTo (some w) q) t
  | [], w, ty, q, t, h => by
    rw [walkPath] at h
    cases h
    exact .here _ _
  | .field f :: rest, w, ty, q, t, h => by
    rw [walkPath] at h
    cases hf : σ.field ty f with
    | none =>
      rw [hf] at h
      cases h
    | some r =>
      obtain ⟨i, el⟩ := r
      rw [hf] at h
      dsimp only at h
      cases ha : w.at? [i] with
      | some w' =>
        rw [ha] at h
        obtain ⟨⟨q', t'⟩, hw, e⟩ := Option.map_eq_some_iff.1 h
        cases e
        rw [tagsTo_cons, Option.bind_some, Option.bind_some, ha]
        exact .field hf (walkPath_tags rest w' el hw)
      | none =>
        rw [ha] at h
        dsimp only at h
        split at h
        · next hc =>
          cases h
          obtain rfl : rest = [] := List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 hc).1
          exact .field hf (.here _ _)
        · cases h
  | .payload vn f :: rest, w, ty, q, t, h => by
    rw [walkPath] at h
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
        · next tag =>
          obtain ⟨some_, same⟩ := Bool.and_eq_true_iff.1 tag
          obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 some_
          have same : indexIn vn vs = some n := (beq_iff_eq.1 same).trans hn
          cases ha : w.at? [i] with
          | some w' =>
            rw [ha] at h
            obtain ⟨⟨q', t'⟩, hw, e⟩ := Option.map_eq_some_iff.1 h
            cases e
            rw [tagsTo_cons, Option.bind_some, Option.bind_some, ha, hn]
            exact .payload hv hf same (walkPath_tags rest w' el hw)
          | none =>
            rw [ha] at h
            dsimp only at h
            split at h
            · next hc =>
              cases h
              obtain rfl : rest = [] := List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 hc).1
              rw [tagsTo_cons, Option.bind_some, hn]
              exact .payload hv hf same (.here _ _)
            · cases h
        · cases h
  | .index x :: rest, w, ty, q, t, h => by
    rw [walkPath] at h
    cases he : σ.element ty with
    | none =>
      rw [he] at h
      cases h
    | some el =>
      cases hx : idx x with
      | none =>
        rw [he, hx] at h
        cases h
      | some z =>
        rw [he, hx] at h
        dsimp only at h
        cases hk : σ.slot ty w z with
        | none =>
          rw [hk] at h
          cases h
        | some k =>
          rw [hk] at h
          dsimp only at h
          cases ha : w.at? (σ.toRelSetting.slotPath ty k) with
          | some w' =>
            rw [ha] at h
            obtain ⟨⟨q', t'⟩, hw, e⟩ := Option.map_eq_some_iff.1 h
            cases e
            have slot : ((some w).bind fun a => a.at? (σ.slotsPath ty)).bind (fun a => a.at? [k]) = some w' := by
              rw [← bind_at_append]
              exact ha
            show TagSteps σ false ty _ (tagsTo (some w) (σ.slotsPath ty ++ [k] ++ q')) t'
            rw [List.append_assoc, List.singleton_append, tagsTo_append, tagsTo_cons, slot]
            exact .index (StateSetting.wild_of_element he) (tagsTo_numbers _ _) (walkPath_tags rest w' el hw)
          | none =>
            rw [ha] at h
            dsimp only at h
            split at h
            · next hc =>
              cases h
              obtain rfl : rest = [] := List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 hc).1
              show TagSteps σ false ty _ (tagsTo (some w) (σ.slotsPath ty ++ [k])) t
              rw [tagsTo_append, tagsTo_cons]
              exact .index (StateSetting.wild_of_element he) (tagsTo_numbers _ _) (.here _ _)
            · cases h

/-- The steps a path below a reference takes: from the place the reference
holds, or from the element of its run the path begins with. -/
theorem address_steps {src : RangeSource} {idx : String → Option Int} {base : Option Place} {parent cap : Option Held}
    {refTy : Option σ.Ty} {w : Owned} {path : SPath} {p : Place} {q : Path}
    (h : src.address σ idx base parent cap refTy (some w) path = some (p, q)) :
    (∃ p0 ks el q0 tail t, cap = some (.ref p0 ks) ∧ refTy.bind σ.referent = some el ∧
      src.versionPath base parent p0 = some q0 ∧ q = q0 ++ tail ∧
        TagSteps σ false el path (tagsTo (w.at? q0) tail) t) ∨
    ∃ b es ks e arr el, ∃ i : Nat, ∃ x rest q0 tail t, cap = some (.range b es ks) ∧ es[i]? = some e ∧ path = .index x :: rest ∧
      refTy.bind σ.referent = some arr ∧ σ.element arr = some el ∧ src.versionPath base parent e = some q0 ∧
        q = q0 ++ tail ∧ TagSteps σ false el rest (tagsTo (w.at? q0) tail) t := by
  have element : src.elementAddress σ idx base parent cap refTy (some w) path = some (p, q) →
      ∃ b es ks e arr el, ∃ i : Nat, ∃ x rest q0 tail t, cap = some (.range b es ks) ∧ es[i]? = some e ∧ path = .index x :: rest ∧
        refTy.bind σ.referent = some arr ∧ σ.element arr = some el ∧ src.versionPath base parent e = some q0 ∧
          q = q0 ++ tail ∧ TagSteps σ false el rest (tagsTo (w.at? q0) tail) t := by
    clear h
    intro h
    cases path with
    | nil => simp [RangeSource.elementAddress] at h
    | cons s rest =>
      cases s with
      | field _ => simp [RangeSource.elementAddress] at h
      | payload _ _ => simp [RangeSource.elementAddress] at h
      | index x =>
        cases hz : idx x with
        | none => simp [RangeSource.elementAddress, hz] at h
        | some z =>
          by_cases h0 : 0 ≤ z
          · cases cap with
            | none => simp [RangeSource.elementAddress, hz, guard] at h
            | some c =>
              cases c with
              | owned _ => simp [RangeSource.elementAddress, hz, guard, derefStep] at h
              | ref _ _ => simp [RangeSource.elementAddress, hz, guard, derefStep] at h
              | range b es ks =>
                cases hi : es[z.toNat]? with
                | none => simp [RangeSource.elementAddress, hz, h0, guard, derefStep, hi] at h
                | some e =>
                  cases hr : src.versionPath base parent e with
                  | none => simp [RangeSource.elementAddress, hz, h0, guard, derefStep, hi, hr] at h
                  | some q0 =>
                    cases ht : refTy.bind σ.referent with
                    | none => simp [RangeSource.elementAddress, hz, h0, guard, derefStep, hi, ht] at h
                    | some arr =>
                      cases he : σ.element arr with
                      | none => simp [RangeSource.elementAddress, hz, h0, guard, derefStep, hi, ht, he] at h
                      | some el =>
                        cases rest with
                        | nil =>
                          cases hg : (w.setAt q0 none).isSome with
                          | false =>
                            simp [RangeSource.elementAddress, hz, h0, guard, derefStep, hi, hr, ht, he, hg,
                              option_failure] at h
                          | true =>
                            have h' : some (e, q0) = some (p, q) := by
                              simpa [RangeSource.elementAddress, hz, h0, guard, derefStep, hi, hr, ht, he, hg] using h
                            cases h'
                            exact ⟨b, es, ks, p, arr, el, z.toNat, x, [], q, [], el, rfl, hi, rfl, rfl, he, hr,
                              (List.append_nil _).symm, .here _ _⟩
                        | cons s' rest =>
                          cases hc : w.at? q0 with
                          | none =>
                            simp [RangeSource.elementAddress, hz, h0, guard, derefStep, hi, hr, ht, he, hc] at h
                          | some child =>
                            cases hw : walkPath σ idx child el (s' :: rest) with
                            | none =>
                              simp [RangeSource.elementAddress, hz, h0, guard, derefStep, hi, hr, ht, he, hc, hw] at h
                            | some r =>
                              obtain ⟨tail, t⟩ := r
                              have h' : some ((⟨e.root, e.path ++ tail⟩ : Place), q0 ++ tail) = some (p, q) := by
                                simpa [RangeSource.elementAddress, hz, h0, guard, derefStep, hi, hr, ht, he, hc, hw]
                                  using h
                              cases h'
                              exact ⟨b, es, ks, e, arr, el, z.toNat, x, s' :: rest, q0, tail, t, rfl, hi, rfl, rfl, he, hr,
                                rfl, by rw [hc]; exact walkPath_tags _ _ _ hw⟩
          · simp [RangeSource.elementAddress, hz, h0, guard, option_failure] at h
  unfold RangeSource.address at h
  split at h
  · next p1 ks =>
    refine .inl ?_
    unfold RangeSource.placeAddress at h
    obtain ⟨q1, hq, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨el, hel, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨w', hv, h⟩ := Option.bind_eq_some_iff.1 h
    cases hv
    split at h
    · next hn =>
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      obtain rfl : path = [] := List.isEmpty_iff.1 hn
      exact ⟨p, ks, el, q, [], el, rfl, hel, hq, (List.append_nil _).symm, .here _ _⟩
    · obtain ⟨child, hc, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨tail, t⟩, hw, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      exact ⟨p1, ks, el, q1, tail, t, rfl, hel, hq, rfl, by rw [hc]; exact walkPath_tags _ _ _ hw⟩
  · exact .inr (element h)

/-! ## The locations of a reference -/

/-- The change for a particular location is in the list for the source,
independently of which places its capture holds. -/
theorem location_changed {src : RangeSource} {row : RowRegion} {cs : List ChangedPlace} {l : HeaderLoc}
    (changes : src.changes row = some cs) (hl : l ∈ src.locs) :
    ∃ root c, c ∈ cs ∧ l.changed row = some (root, c) := by
  have some_ : src.locs.isEmpty = false := by
    apply Bool.eq_false_iff.mpr
    intro empty
    rw [List.isEmpty_iff.mp empty] at hl
    cases hl
  unfold RangeSource.changes at changes
  rw [some_, ite_eq_right Bool.false_ne_true] at changes
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hl
  obtain ⟨c, hc, eq⟩ := mapM_to changes hi
  split at eq
  · obtain ⟨⟨root, c'⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 eq
    exact ⟨root, c', List.mem_of_getElem? hc, h1⟩
  · cases eq

/-- A place a reference holds is one a location of the reference names, whose
changed place is among the reference's. -/
theorem within_loc {src : RangeSource} {base : Option Place} {parent : Option Held} {refTy : Option σ.Ty}
    {ty at_ : σ.Ty} {w : Owned} {row : RowRegion} {cs : List ChangedPlace} {p : Place} {ks : List Place}
    (within : src.within σ base parent (some (.ref p ks)) refTy (some ty) (some w) = true)
    (some_ : src.locs.isEmpty = false) (changes : src.changes row = some cs)
    (kind : refTy.bind σ.referent = some at_) {q : Path} (path : src.versionPath base parent p = some q) :
    w.unmapped q = true ∧ ∃ l : HeaderLoc, ∃ root c, c ∈ cs ∧ l.mode.isSome = false ∧ l.changed row = some (root, c) ∧
      l.names σ src.projection.isSome w ty at_ q = true := by
  rw [RangeSource.within, some_, Bool.false_or, Option.any_some] at within
  have one := List.all_eq_true.mp within p List.mem_cons_self
  change ((src.locs.any fun l => l.mode.isSome == false &&
    src.placed σ l base parent (some ty) (some w) (refTy.bind σ.referent) p) &&
    (src.versionPath base parent p).all fun q => (some w).all (·.unmapped q)) = true at one
  rw [kind, path] at one
  obtain ⟨found, plain⟩ := Bool.and_eq_true_iff.mp one
  obtain ⟨l, hl, good⟩ := List.any_eq_true.mp found
  obtain ⟨mode, placed⟩ := Bool.and_eq_true_iff.mp good
  unfold RangeSource.placed at placed
  rw [path] at placed
  obtain ⟨root, c, hc, changed⟩ := location_changed changes hl
  exact ⟨plain, l, root, c, hc, beq_iff_eq.1 mode, changed, placed⟩

/-- Both ordinary and selected elements give the steps to the precise
slot. No old stored-key membership is required for a selected entry. -/
theorem within_element (laws : StateLaws σ) {src : RangeSource} {base : Option Place} {parent : Option Held}
    {b : RunBase} {es ks : List Place} {refTy : Option σ.Ty} {ty : σ.Ty} {w : Owned}
    (within : src.within σ base parent (some (.range b es ks)) refTy (some ty) (some w) = true)
    (some_ : src.locs.isEmpty = false)
    {p : Place} (mem : p ∈ es) :
    ∃ el, ∃ l ∈ src.locs, ∃ q, (refTy.bind σ.referent).bind σ.element = some el ∧
      src.versionPath base parent p = some q ∧ l.mode.isSome = true ∧
      LocSteps σ l (if l.mode.isSome then [.index "*"] else []) src.projection.isSome ty (tagsTo (some w) q) el := by
  rw [RangeSource.within, some_, Bool.false_or, Option.any_some] at within
  have one := List.all_eq_true.mp within p mem
  change (((src.locs.any fun l => l.mode.isSome == true &&
    src.placed σ l base parent (some ty) (some w) ((refTy.bind σ.referent).bind σ.element) p) &&
    (src.versionPath base parent p).all fun q => (some w).all (·.unmapped q)) ||
    src.entryWithin σ base parent (refTy.bind σ.referent) (some ty) (some w) p) = true at one
  obtain ⟨q, path⟩ : ∃ q, src.versionPath base parent p = some q := by
    cases h : src.versionPath base parent p with
    | some q => exact ⟨q, rfl⟩
    | none =>
      rcases Bool.or_eq_true_iff.mp one with ordinary | entry
      · obtain ⟨_, _, good⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp ordinary).1
        have placed := (Bool.and_eq_true_iff.mp good).2
        unfold RangeSource.placed at placed
        rw [h] at placed
        cases placed
      · unfold RangeSource.entryWithin at entry
        rw [h] at entry
        cases entry
  rcases Bool.or_eq_true_iff.mp one with plain | selected
  · obtain ⟨l, hl, good⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp plain).1
    obtain ⟨mode, placed⟩ := Bool.and_eq_true_iff.mp good
    unfold RangeSource.placed at placed
    rw [path] at placed
    cases he : (refTy.bind σ.referent).bind σ.element with
    | none => rw [he] at placed; cases placed
    | some el =>
      rw [he] at placed
      exact ⟨el, l, hl, q, rfl, path, beq_iff_eq.mp mode, names_steps laws placed⟩
  · unfold RangeSource.entryWithin at selected
    rw [path] at selected
    cases hv : refTy.bind σ.referent with
    | none => rw [hv] at selected; cases selected
    | some view =>
      rw [hv, Option.bind_some] at selected
      rw [Option.bind_some]
      cases he : σ.element view with
      | none => rw [he] at selected; cases selected
      | some el =>
        rw [he] at selected
        obtain ⟨checks, found⟩ := Bool.and_eq_true_iff.mp selected
        obtain ⟨matchTy, projected⟩ := Bool.and_eq_true_iff.mp checks
        obtain ⟨u, hu, same⟩ := any_some matchTy
        have viewed := hu.trans (congrArg some (laws.same_ty _ _ same).symm)
        obtain ⟨l, hl, names⟩ := List.any_eq_true.mp found
        have mode : l.mode.isSome = true := (Bool.and_eq_true_iff.mp names).1
        refine ⟨el, l, hl, q, rfl, path, mode, ?_⟩
        rw [ite_eq_left mode]
        exact namesEntry_loc laws names viewed he fun h => by simpa [h] using projected

theorem within_run (laws : StateLaws σ) {src : RangeSource} {base : Option Place} {parent : Option Held}
    {b : RunBase} {es ks : List Place} {refTy : Option σ.Ty} {ty : σ.Ty} {w : Owned}
    {row : RowRegion} {cs : List ChangedPlace}
    (within : src.within σ base parent (some (.range b es ks)) refTy (some ty) (some w) = true)
    (some_ : src.locs.isEmpty = false) (changes : src.changes row = some cs)
    {p : Place} (mem : p ∈ es) {q : Path} (path : src.versionPath base parent p = some q) :
    ∃ el, ∃ l : HeaderLoc, ∃ root c, (refTy.bind σ.referent).bind σ.element = some el ∧ c ∈ cs ∧
      l.mode.isSome = true ∧ l.changed row = some (root, c) ∧
      LocSteps σ l (if l.mode.isSome then [.index "*"] else []) src.projection.isSome ty (tagsTo (some w) q) el := by
  obtain ⟨el, l, hl, r, elem, addr, mode, steps⟩ := within_element laws within some_ mem
  obtain rfl := Option.some.inj (addr.symm.trans path)
  obtain ⟨root, c, hc, changed⟩ := location_changed changes hl
  exact ⟨el, l, root, c, elem, hc, mode, changed, steps⟩

theorem changed_path (p : SPath) : ({ path := p } : RowRegion).changed [] = some { path := p } := by
  simp [RowRegion.changed]

/-- The part of a root's version that a path below a reference leads to is at
or below a place the path's changes name. A range formal's root, written along
its own elements, is of the type its reference refers to. -/
theorem address_named (laws : StateLaws σ) {src : RangeSource} {idx : String → Option Int} {base : Option Place}
    {parent cap : Option Held} {refTy : Option σ.Ty} {ty : σ.Ty} {w : Owned} {path : SPath} {p : Place} {q : Path}
    (h : src.address σ idx base parent cap refTy (some w) path = some (p, q)) (apart : ApartIn parent)
    (own : src.locs.isEmpty = true → src.projection = some src.ref → parent = cap ∧ refTy.bind σ.referent = some ty)
    (within : src.within σ base parent cap refTy (some ty) (some w) = true) {cs : List ChangedPlace}
    (changes : src.changes { path := path } = some cs) :
    namedAt σ cs src.projection.isSome ty (tagsTo (some w) q) := by
  cases some_ : src.locs.isEmpty with
  | true =>
    unfold RangeSource.changes at changes
    rw [some_, ite_eq_left (rfl : true = true)] at changes
    split at changes
    · next hp =>
      have hp := beq_iff_eq.1 hp
      obtain ⟨rfl, hty⟩ := own some_ hp
      rw [changed_path] at changes
      cases changes
      rcases address_steps h with ⟨p0, ks, el, q0, tail, t, rfl, _, hq, _⟩ |
        ⟨b, es, ks, e, arr, el, i, x, rest, q0, tail, t, rfl, hi, rfl, harr, hel, hq, rfl, steps⟩
      · simp [RangeSource.versionPath, hp] at hq
      · rw [hty] at harr
        cases harr
        rw [versionPath_projected hp base (apart b es ks rfl) hi] at hq
        cases hq
        have whole : TagSteps σ src.projection.isSome ty (.index x :: rest) (tagsTo (some w) ([i] ++ tail)) t := by
          rw [hp, List.singleton_append, tagsTo_cons]
          exact .index (b := []) (StateSetting.wild_of_element hel) rfl steps
        obtain ⟨a, b', eq, n⟩ := TagSteps.named (c := { path := .index x :: rest }) rfl whole
        exact ⟨_, List.mem_singleton.2 rfl, a, b', eq, n⟩
    · cases changes
  | false =>
    rcases address_steps h with ⟨p0, ks, el, q0, tail, t, rfl, hel, hq, rfl, steps⟩ |
      ⟨b, es, ks, e, arr, el, i, x, rest, q0, tail, t, rfl, hi, rfl, harr, hel, hq, rfl, steps⟩
    · obtain ⟨_, l, root, c, hc, mode, changed, names⟩ := within_loc within some_ changes
        hel hq
      obtain ⟨a, b, eq, n⟩ := loc_named laws (versionPath_flag hq) names changed (r := tagsTo (w.at? q0) tail)
        (fun c0 h0 => .inl ⟨mode, by
          rw [changed_path] at h0
          cases h0
          exact TagSteps.named (c := { path := path }) rfl steps⟩)
      refine ⟨c, hc, a, b, ?_, n⟩
      rw [tagsTo_append]
      exact eq
    · obtain ⟨u, l, root, c, hu, hc, mode, changed, names⟩ := within_run laws within some_ changes
        (List.mem_of_getElem? hi) hq
      rw [harr, Option.bind_some, hel] at hu
      cases hu
      obtain ⟨a, b, eq, n⟩ := loc_named_of_steps laws (versionPath_flag hq) names changed (r := tagsTo (w.at? q0) tail)
        (fun c0 h0 => .inr ⟨mode, arr, (none, 0), hel, by
          rw [changed_path] at h0
          cases h0
          exact TagSteps.named (c := { path := .index x :: rest }) rfl
            (.index (b := []) (StateSetting.wild_of_element hel) rfl steps)⟩)
      refine ⟨c, hc, a, b, ?_, n⟩
      rw [tagsTo_append]
      exact eq

/-! ## The parts an entry selects -/

theorem places_part {row : RowRegion} {idx : String → Option Int} {ty : σ.Ty} {h : Held} {w : Option Owned}
    {ps : List Place} (places : row.places σ idx ty h w = some ps) {p : Place} (hp : p ∈ ps) :
    ∃ part ∈ row.parts σ idx ty w (match h with | .range .. => true | _ => false),
      part.support = false ∧ placeOf h part.path = some p := by
  unfold RowRegion.places at places
  dsimp only at places
  obtain ⟨_, _, places⟩ := Option.bind_eq_some_iff.1 places
  obtain ⟨part, mem, eq⟩ := Extend.mapM_mem _ places p hp
  obtain ⟨mem, sup⟩ := List.mem_filter.1 mem
  exact ⟨part, mem, by simpa using sup, by rw [← physical_placeOf]; exact eq⟩

theorem contents_slots {src : RangeSource} {base : Option Place} {parent : Option Held} {b : RunBase}
    {es ks : List Place} {w sel : Owned} (h : src.contents base parent (some (.range b es ks)) (some w) = some sel) :
    ∃ xs : List (Option Owned), sel = .agg false 0 (Parts.ofList xs) ∧
      ∀ (i : Nat) e, es[i]? = some e → ∃ r, src.versionPath base parent e = some r ∧ xs[i]? = some (w.at? r) := by
  unfold RangeSource.contents at h
  have len : derefStep (.range b es ks) .len = some (.inr es.length) := rfl
  simp only [Option.bind_eq_bind, Option.bind_some, len] at h
  obtain ⟨paths, hp, e⟩ := Option.bind_eq_some_iff.1 h
  refine ⟨paths.map fun p => w.at? p, (Option.some.inj e).symm, fun i e he => ?_⟩
  have hi : i < es.length := (List.getElem?_eq_some_iff.1 he).1
  obtain ⟨r, hr, hg⟩ := mapM_to hp (i := i) (a := i) (List.getElem?_range hi)
  refine ⟨r, ?_, by rw [List.getElem?_map, hr]; rfl⟩
  simp only [derefStep, he, Option.map_some] at hg
  exact hg

/-- A part an entry of a call's row selects of what a reference holds is at or
below a place the entry's changes name, where no value above it is a map. -/
theorem row_named (laws : StateLaws σ) {src : RangeSource} {row : RowRegion} {cs : List ChangedPlace}
    {base : Option Place} {parent : Option Held} {h : Held} {refTy : Option σ.Ty} {ty arr : σ.Ty} {w sel : Owned}
    (apart : ApartIn parent) (within : src.within σ base parent (some h) refTy (some ty) (some w) = true)
    (some_ : src.locs.isEmpty = false) (changes : src.changes row = some cs)
    (href : refTy.bind σ.referent = some arr) (hsel : src.selected base parent h w = some sel)
    {idx : String → Option Int} {ps : List Place} (places : row.places σ idx arr h (some sel) = some ps) {p : Place}
    (hp : p ∈ ps) {q : Path} (hq : src.versionPath base parent p = some q) (plain : w.unmapped q = true) :
    namedAt σ cs src.projection.isSome ty (tagsTo (some w) q) := by
  obtain ⟨part, mem, sup, place⟩ := places_part places hp
  -- What the entry names of the selected content, the part is at or below.
  have own : ∀ {pj : Bool} {c0 : ChangedPlace}, row.changed [] = some c0 →
      part ∈ row.parts σ idx arr (some sel) pj →
      (∀ q s k, sel.at? q = some (.keyed s) → q ++ [k] <+: part.path → k ∈ s.keys ∨ q ++ [k] = part.path) →
      Under (TagNames σ c0 pj arr) (tagsTo (some sel) part.path) := by
    intro pj c0 h0 mem keys
    obtain ⟨pp, hpp, le⟩ := changedPlaceCoversRow σ idx arr sel pj [] row c0 laws h0 part mem sup keys
    rw [partsIn_here (changed_above h0)] at hpp
    obtain ⟨u, hu⟩ := le
    refine ⟨_, tagsTo ((some sel).bind fun a => a.at? pp) u, ?_, partsFrom_tags hpp⟩
    rw [← hu, tagsTo_append]
  have noMap := unmapped_iff.1 plain
  cases h with
  | owned _ => cases place
  | ref p0 ks =>
    obtain ⟨q0, hq0, hw⟩ := Option.bind_eq_some_iff.1 (show (src.versionPath base parent p0).bind w.at? = some sel from hsel)
    have e : (⟨p0.root, p0.path ++ part.path⟩ : Place) = p := Option.some.inj place
    rw [← e, versionPath_append apart hq0] at hq
    obtain rfl := Option.some.inj hq
    obtain ⟨_, l, root, c, hc, mode, changed, names⟩ := within_loc within some_ changes
      href hq0
    obtain ⟨a, b, eq, n⟩ := loc_named laws (versionPath_flag hq0) names changed (r := tagsTo (some sel) part.path)
      (fun c0 h0 => .inl ⟨mode, own h0 mem fun x s k hx le => by
        obtain ⟨u, hu⟩ := le
        refine absurd ?_ (noMap (q0 ++ x) (k :: u) (by rw [← hu]; simp) (List.cons_ne_nil _ _) s)
        rw [rel_at?_append, hw]
        exact hx⟩)
    refine ⟨c, hc, a, b, ?_, n⟩
    rw [tagsTo_append, Option.bind_some, hw]
    exact eq
  | range b es ks =>
    obtain ⟨xs, rfl, slots⟩ := contents_slots hsel
    cases hx : part.path with
    | nil =>
      rw [hx] at place
      cases place
    | cons i rest =>
      rw [hx] at place
      obtain ⟨e, he, e'⟩ := Option.map_eq_some_iff.1
        (show es[i]?.map (fun p => (⟨p.root, p.path ++ rest⟩ : Place)) = some p from place)
      obtain ⟨q0, hq0, hxs⟩ := slots i e he
      rw [← e', versionPath_append apart hq0] at hq
      obtain rfl := Option.some.inj hq
      have slot : ((Parts.ofList xs).get? i).join = w.at? q0 := by
        rw [get?_ofList, hxs]
        rfl
      obtain ⟨el, l, root, c, hel, hc, mode, changed, names⟩ := within_run laws within some_ changes
        (List.mem_of_getElem? he) hq0
      rw [href, Option.bind_some] at hel
      obtain ⟨a, b', eq, n⟩ := loc_named_of_steps laws (versionPath_flag hq0) names changed (r := tagsTo (w.at? q0) rest)
        (fun c0 h0 => .inr ⟨mode, arr, (some 0, i), hel, by
          have u := own h0 mem fun x s k held le => by
            rw [hx] at le
            cases x with
            | nil => simp [Owned.at?] at held
            | cons j x =>
              obtain ⟨rfl, u, hu⟩ := List.cons_prefix_cons.1 le
              refine absurd ?_ (noMap (q0 ++ x) (k :: u) (by rw [← hu]; simp) (List.cons_ne_nil _ _) s)
              rw [at_cons, at_part, slot] at held
              rw [rel_at?_append]
              exact held
          rw [hx, tagsTo_agg, slot] at u
          exact u⟩)
      refine ⟨c, hc, a, b', ?_, n⟩
      rw [tagsTo_append]
      exact eq

end HeaderPlaces
end StateProof
end Kernel
