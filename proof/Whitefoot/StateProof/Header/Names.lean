module

public import Whitefoot.StateListed
public import Whitefoot.StateProof.Header.Differs
public import Whitefoot.StateProof.Header.Places

/-!
# The places a header's list names, by the tags along their paths (STATE-5, #2128)

A changed place names parts of a content by the steps of its path, and a
payload step names one only where the content holds the step's variant. So
which paths it names is told by the steps and the tags along the path
(`tagsTo`), whatever content has them: `namedAt` and `roomsAt` are the parts
and the slot sequences the places of a list name, as sets of such paths.

- `partsIn_named`, `named_partsIn`, `roomsIn_named`, `named_roomsIn`: they are
  the parts and the sequences of a content that the places give.
- `takesIn_named`, `takesIn_rooms`: a place that takes another in names what
  it names.
- `TagSteps.compare`: two ways to a place pass the same values.
- `slot_no_part`, `room_no_part`: no listed place is exactly a part of a slot
  sequence.
- `room_no_value`: the slot sequence of a window whose measure is listed is no
  value a path of the type leads to.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace HeaderPlaces

variable {σ : StateSetting}

/-- Steps, each with the tag of the value it steps into. -/
abbrev Tagged := List (Option Nat × Nat)

/-- The steps lead along a symbolic path from a value of one type to a part of
another. -/
inductive TagSteps (σ : StateSetting) : Bool → σ.Ty → SPath → Tagged → σ.Ty → Prop where
  | here (projected : Bool) (ty : σ.Ty) : TagSteps σ projected ty [] [] ty
  | field {projected : Bool} {ty el t : σ.Ty} {f : String} {g : Option Nat} {i : Nat} {rest : SPath} {s : Tagged} :
      σ.field ty f = some (i, el) → TagSteps σ false el rest s t →
        TagSteps σ projected ty (.field f :: rest) ((g, i) :: s) t
  | payload {projected : Bool} {ty el t : σ.Ty} {vn f : String} {vs : List String} {n i : Nat} {rest : SPath}
      {s : Tagged} :
      σ.variants ty = some vs → σ.payloadField ty vn f = some (i, el) → indexIn vn vs = some n →
        TagSteps σ false el rest s t → TagSteps σ projected ty (.payload vn f :: rest) ((some n, i) :: s) t
  | index {projected : Bool} {ty el t : σ.Ty} {x : String} {b : Tagged} {e : Option Nat × Nat} {rest : SPath}
      {s : Tagged} :
      σ.wildElement ty = some el → b.map Prod.snd = slotsBelow σ projected ty → TagSteps σ false el rest s t →
        TagSteps σ projected ty (.index x :: rest) (b ++ e :: s) t

theorem TagSteps.empty {projected : Bool} {ty t : σ.Ty} {P : SPath} {s : Tagged} (h : TagSteps σ projected ty P s t) :
    s.isEmpty = P.isEmpty := by
  cases h with
  | here => rfl
  | field => rfl
  | payload => rfl
  | index => simp

theorem empty_append {α : Type} (a b : List α) : (a ++ b).isEmpty = (a.isEmpty && b.isEmpty) := by
  cases a <;> rfl

theorem TagSteps.append {projected : Bool} {ty t u : σ.Ty} {P Q : SPath} {s r : Tagged}
    (h1 : TagSteps σ projected ty P s t) (h2 : TagSteps σ (projected && s.isEmpty) t Q r u) :
    TagSteps σ projected ty (P ++ Q) (s ++ r) u := by
  induction h1 with
  | here projected ty =>
    rw [List.isEmpty_nil, Bool.and_true] at h2
    exact h2
  | field hf _ ih =>
    rw [List.isEmpty_cons, Bool.and_false] at h2
    exact .field hf (ih (by rw [Bool.false_and]; exact h2))
  | payload hv hf hn _ ih =>
    rw [List.isEmpty_cons, Bool.and_false] at h2
    exact .payload hv hf hn (ih (by rw [Bool.false_and]; exact h2))
  | index he hb _ ih =>
    rw [empty_append, List.isEmpty_cons, Bool.and_false, Bool.and_false] at h2
    rw [List.append_assoc]
    exact .index he hb (ih (by rw [Bool.false_and]; exact h2))

theorem TagSteps.split : ∀ (P : SPath) {Q : SPath} {projected : Bool} {ty u : σ.Ty} {s : Tagged},
    TagSteps σ projected ty (P ++ Q) s u → ∃ s1 s2 t, s = s1 ++ s2 ∧ TagSteps σ projected ty P s1 t ∧
      TagSteps σ (projected && s1.isEmpty) t Q s2 u
  | [], _, projected, ty, _, s, h => ⟨[], s, ty, rfl, .here _ _, by simpa using h⟩
  | p :: P, Q, projected, ty, u, s, h => by
    cases h with
    | field hf rest =>
      obtain ⟨s1, s2, t, rfl, h1, h2⟩ := TagSteps.split P rest
      exact ⟨(_, _) :: s1, s2, t, rfl, .field hf h1, by simpa using h2⟩
    | payload hv hf hn rest =>
      obtain ⟨s1, s2, t, rfl, h1, h2⟩ := TagSteps.split P rest
      exact ⟨(_, _) :: s1, s2, t, rfl, .payload hv hf hn h1, by simpa using h2⟩
    | index he hb rest =>
      obtain ⟨s1, s2, t, rfl, h1, h2⟩ := TagSteps.split P rest
      exact ⟨_ ++ _ :: s1, s2, t, by rw [List.append_assoc]; rfl, .index he hb h1, by simpa [empty_append] using h2⟩

/-- A subscript names every slot, whichever it is. -/
theorem TagSteps.wide {projected : Bool} {ty t : σ.Ty} {P : SPath} {s : Tagged} (h : TagSteps σ projected ty P s t) :
    ∀ {Q : SPath}, P.anyOffsets = Q.anyOffsets → TagSteps σ projected ty Q s t := by
  induction h with
  | here =>
    intro Q e
    cases Q with
    | nil => exact .here _ _
    | cons => simp [SPath.anyOffsets] at e
  | field hf _ ih =>
    intro Q e
    cases Q with
    | nil => simp [SPath.anyOffsets] at e
    | cons q Q =>
      obtain ⟨e1, e2⟩ := List.cons.inj (show _ :: _ = _ :: _ from e)
      cases q <;> cases e1
      exact .field hf (ih e2)
  | payload hv hf hn _ ih =>
    intro Q e
    cases Q with
    | nil => simp [SPath.anyOffsets] at e
    | cons q Q =>
      obtain ⟨e1, e2⟩ := List.cons.inj (show _ :: _ = _ :: _ from e)
      cases q <;> cases e1
      exact .payload hv hf hn (ih e2)
  | index he hb _ ih =>
    intro Q e
    cases Q with
    | nil => simp [SPath.anyOffsets] at e
    | cons q Q =>
      obtain ⟨e1, e2⟩ := List.cons.inj (show _ :: _ = _ :: _ from e)
      cases q <;> cases e1
      exact .index he hb (ih e2)

/-- The start of a path leads to where the path passes. -/
theorem TagSteps.start {projected : Bool} {ty t : σ.Ty} {P Q : SPath} {s : Tagged} (h : TagSteps σ projected ty Q s t)
    (le : P.anyOffsets.isPrefixOf Q.anyOffsets = true) : ∃ T s1 s2 u, s = s1 ++ s2 ∧ Q = Q.take P.length ++ T ∧
      TagSteps σ projected ty P s1 u ∧ TagSteps σ (projected && s1.isEmpty) u T s2 t := by
  obtain ⟨r, hr⟩ := List.isPrefixOf_iff_prefix.1 le
  rw [← List.take_append_drop P.length Q] at h
  obtain ⟨s1, s2, u, e, h1, h2⟩ := TagSteps.split _ h
  refine ⟨Q.drop P.length, s1, s2, u, e, (List.take_append_drop _ _).symm, h1.wide ?_, h2⟩
  have len : P.anyOffsets.length = P.length := by simp [SPath.anyOffsets]
  have : SPath.anyOffsets (Q.take P.length) = Q.anyOffsets.take P.length := by simp [SPath.anyOffsets, List.map_take]
  rw [this, ← hr, ← len, List.take_left]

/-! ## The tags along the paths of a content -/

theorem tagsTo_numbers : ∀ (p : Path) (o : Option Owned), (tagsTo o p).map Prod.snd = p
  | [], _ => rfl
  | i :: p, o => congrArg (i :: ·) (tagsTo_numbers p (o.bind fun w => w.at? [i]))

theorem wildParts_tags {extra : List Nat} : ∀ (P : SPath) (projected : Bool) (o : Option Owned) (ty : σ.Ty) (x : Path × σ.Ty),
    x ∈ wildParts σ projected o ty P extra → TagSteps σ projected ty P (tagsTo o x.1) x.2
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
      exact .field hf (wildParts_tags rest false _ el y hy)
  | .payload vn f :: rest, projected, o, ty, x, h => by
    obtain ⟨vs, i, el, hv, hf, hc, y, hy, rfl⟩ := payload_mem h
    obtain ⟨some_, same⟩ := Bool.and_eq_true_iff.1 hc
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 some_
    have same : indexIn vn vs = some n := (beq_iff_eq.1 same).trans hn
    show TagSteps σ projected ty _ ((o.bind Owned.tag?, i) :: tagsTo _ y.1) y.2
    rw [hn]
    exact .payload hv hf same (wildParts_tags rest false _ el y hy)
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
        show TagSteps σ projected ty _ (tagsTo o (slotsBelow σ projected ty ++ k :: y.1)) y.2
        rw [tagsTo_append, tagsTo_cons, hs, Option.bind_some, Option.bind_some]
        exact .index he (tagsTo_numbers _ _) (wildParts_tags rest false _ el y hy)

/-- `Reaches` of a content that may be absent. -/
def ReachesIn (o : Option Owned) (p : Path) : Prop :=
  ∀ q i, q ++ [i] <+: p → ∃ hp t ps, (o.bind fun w => w.at? q) = some (.agg hp t ps) ∧ i < ps.length

theorem ReachesIn.below {o : Option Owned} {x p : Path} (h : ReachesIn o (x ++ p)) :
    ReachesIn (o.bind fun w => w.at? x) p := by
  intro q i pre
  obtain ⟨hp, t, ps, h1, h2⟩ := h (x ++ q) i (by
    rw [List.append_assoc]
    exact (List.prefix_append_right_inj x).2 pre)
  exact ⟨hp, t, ps, by rw [← bind_at_append]; exact h1, h2⟩

/-- Every next index on this path is listed, including explicit sparse keys. -/
def ListedIn (o : Option Owned) (p : Path) (extra : List Nat := []) : Prop :=
  ∀ q i, q ++ [i] <+: p → ∃ w, (o.bind fun a => a.at? q) = some w ∧ i ∈ w.wildNumbers extra

theorem ListedIn.above {extra : List Nat} {o : Option Owned} {p q : Path} (h : ListedIn o p extra) (pre : q <+: p) :
    ListedIn o q extra := fun x i hx => h x i (hx.trans pre)

theorem ListedIn.value {extra : List Nat} {o : Owned} {x y : Path} (h : ListedIn (some o) (x ++ y) extra) (hy : y ≠ [] ∨ x = []) :
    ∃ w, o.at? x = some w := by
  cases y with
  | nil =>
    rw [hy.resolve_left (fun ne => ne rfl)]
    exact ⟨o, by simp [Owned.at?]⟩
  | cons i y =>
    obtain ⟨w, hw, _⟩ := h x i ⟨y, by rw [List.append_assoc]; rfl⟩
    exact ⟨w, hw⟩

theorem listed_of_reaches {extra : List Nat} {o : Owned} {p : Path} (r : Reaches o p) : ListedIn (some o) p extra := by
  intro q i pre
  obtain ⟨_, _, _, at_, lt⟩ := r q i pre
  refine ⟨_, at_, ?_⟩
  cases extra <;> exact List.mem_range.2 lt

theorem ListedIn.below {extra : List Nat} {o : Option Owned} {x p : Path} (h : ListedIn o (x ++ p) extra) :
    ListedIn (o.bind fun w => w.at? x) p extra := by
  intro q i pre
  obtain ⟨w, hw, mem⟩ := h (x ++ q) i (by
    rw [List.append_assoc]
    exact (List.prefix_append_right_inj x).2 pre)
  exact ⟨w, by rw [← bind_at_append]; exact hw, mem⟩

theorem tags_listed {extra : List Nat} {projected : Bool} {ty t : σ.Ty} {P : SPath} {s : Tagged} (h : TagSteps σ projected ty P s t) :
    ∀ (o : Option Owned) (p : Path), s = tagsTo o p → ListedIn o p extra → (p, t) ∈ wildParts σ projected o ty P extra := by
  induction h with
  | here =>
    intro o p e _
    cases p with
    | nil => simp [wildParts]
    | cons => simp [tagsTo] at e
  | field hf _ ih =>
    intro o p e reach
    cases p with
    | nil => simp [tagsTo] at e
    | cons j p =>
      rw [tagsTo_cons] at e
      obtain ⟨e1, e2⟩ := List.cons.inj e
      obtain rfl := (Prod.mk.inj e1).2
      rw [wildParts, hf]
      exact List.mem_map.2 ⟨(p, _), ih _ p e2 (ListedIn.below (x := [_]) reach), rfl⟩
  | @payload projected ty el t vn f vs n i rest s hv hf hn _ ih =>
    intro o p e reach
    cases p with
    | nil => simp [tagsTo] at e
    | cons j p =>
      rw [tagsTo_cons] at e
      obtain ⟨e1, e2⟩ := List.cons.inj e
      obtain ⟨tag, rfl⟩ := Prod.mk.inj e1
      rw [wildParts_payload hv hf (by rw [← tag, hn]; simp)]
      exact List.mem_map.2 ⟨(p, t), ih _ p e2 (ListedIn.below (x := [i]) reach), rfl⟩
  | @index projected ty el t x b e rest s he hb _ ih =>
    intro o p eq reach
    have shape : p = slotsBelow σ projected ty ++ e.2 :: s.map Prod.snd := by
      have := congrArg (List.map Prod.snd) eq
      rw [tagsTo_numbers, List.map_append, hb] at this
      exact this.symm
    generalize s.map Prod.snd = p' at shape
    subst shape
    rw [tagsTo_append, tagsTo_cons] at eq
    have len : b.length = (tagsTo o (slotsBelow σ projected ty)).length := by
      have h1 := congrArg List.length hb
      have h2 := congrArg List.length (tagsTo_numbers (slotsBelow σ projected ty) o)
      rw [List.length_map] at h1 h2
      rw [h1, h2]
    obtain ⟨_, e2⟩ := List.append_inj eq len
    obtain ⟨_, e3⟩ := List.cons.inj e2
    obtain ⟨_, slots, below⟩ := reach (slotsBelow σ projected ty) e.2
      ⟨p', by rw [List.append_assoc]; rfl⟩
    have rest := reach.below
    rw [slots] at e3 rest
    rw [Option.bind_some] at e3
    rw [wildParts, he, slots]
    refine List.mem_flatMap.2 ⟨e.2, below, List.mem_map.2 ⟨(p', t), ih _ p' e3 ?_, rfl⟩⟩
    exact ListedIn.below (x := [e.2]) rest

/-- A content has the part that steps with its tags lead to, where the values
above it are sequences with the parts the path goes on to. -/
theorem tags_wildParts {projected : Bool} {ty t : σ.Ty} {P : SPath} {s : Tagged} (h : TagSteps σ projected ty P s t) :
    ∀ (o : Option Owned) (p : Path), s = tagsTo o p → ReachesIn o p → (p, t) ∈ wildParts σ projected o ty P := by
  intro o p eq reach
  refine tags_listed h o p eq ?_
  intro q i pre
  obtain ⟨hp, tg, ps, at_, lt⟩ := reach q i pre
  exact ⟨_, at_, List.mem_range.2 lt⟩

/-! ## What a place names -/

/-- The parts a changed place's own path names (`ChangedPlace.partsFrom`). -/
inductive TagNames (σ : StateSetting) (c : ChangedPlace) (projected : Bool) (ty : σ.Ty) : Tagged → Prop where
  | part {s : Tagged} {t : σ.Ty} : c.word = none → (∀ x, c.path.getLast? ≠ some (.index x)) →
      TagSteps σ projected ty c.path s t → TagNames σ c projected ty s
  | slots {s b : Tagged} {t : σ.Ty} {x : String} : c.word = none → c.path.getLast? = some (.index x) →
      TagSteps σ projected ty c.path.dropLast s t → (σ.wildElement t).isSome = true →
        b.map Prod.snd = slotsBelow σ (projected && s.isEmpty) t → TagNames σ c projected ty (s ++ b)
  | word {s b : Tagged} {t : σ.Ty} {m : String} {w : Owned} : c.word = some m → (projected && s.isEmpty) = false →
      TagSteps σ projected ty c.path s t → σ.measurePath t w m = some (b.map Prod.snd) →
        TagNames σ c projected ty (s ++ b)

/-- The slot sequences of the windows it names a measure of
(`ChangedPlace.roomsFrom`). -/
inductive TagRooms (σ : StateSetting) (c : ChangedPlace) (projected : Bool) (ty : σ.Ty) : Tagged → Prop where
  | room {s b : Tagged} {t : σ.Ty} {m : String} {w : Owned} {q : Path} : c.word = some m →
      (projected && s.isEmpty) = false → TagSteps σ projected ty c.path s t → (σ.element t).isSome = true →
        σ.measurePath t w m = some q → b.map Prod.snd = σ.slotsPath t → TagRooms σ c projected ty (s ++ b)

/-- What a changed place names from the root, `F` being what its own path
names: that, or below a known prefix, what its path names from any value at or
below the prefix (`ChangedPlace.fromEach`). -/
def FromEach (σ : StateSetting) (F : Bool → σ.Ty → Tagged → Prop) (c : ChangedPlace) (projected : Bool) (ty : σ.Ty)
    (s : Tagged) : Prop :=
  match c.above with
  | none => F projected ty s
  | some R => ∃ T s1 t r, TagSteps σ projected ty (R ++ T) s1 t ∧ F (projected && s1.isEmpty) t r ∧ s = s1 ++ r

/-- The places at or below a part one of the listed places names. -/
def namedAt (σ : StateSetting) (cs : List ChangedPlace) (projected : Bool) (ty : σ.Ty) : PlaceSet :=
  fun s => ∃ c ∈ cs, ∃ s1 s2, s = s1 ++ s2 ∧ FromEach σ (TagNames σ c) c projected ty s1

/-- The slot sequences of the windows whose measures are listed. -/
def roomsAt (σ : StateSetting) (cs : List ChangedPlace) (projected : Bool) (ty : σ.Ty) : PlaceSet :=
  fun s => ∃ c ∈ cs, FromEach σ (TagRooms σ c) c projected ty s

theorem named_closed (cs : List ChangedPlace) (projected : Bool) (ty : σ.Ty) (r s : Tagged)
    (h : namedAt σ cs projected ty r) : namedAt σ cs projected ty (r ++ s) := by
  obtain ⟨c, hc, s1, s2, rfl, h⟩ := h
  exact ⟨c, hc, s1, s2 ++ s, List.append_assoc _ _ _, h⟩

/-! ### The parts a content gives are named -/

theorem tailValues_tags {extra : List Nat} : ∀ (n : Nat) (projected : Bool) (o : Owned) (ty : σ.Ty) (y : Path × Owned × σ.Ty),
    y ∈ tailValues σ n projected o ty extra →
      o.at? y.1 = some y.2.1 ∧ ∃ T, TagSteps σ projected ty T (tagsTo (some o) y.1) y.2.2
  | 0, projected, o, ty, y, h => by
    rw [tailValues, List.mem_singleton] at h
    subst h
    exact ⟨by simp [Owned.at?], [], .here projected ty⟩
  | n + 1, projected, o, ty, y, h => by
    rw [tailValues] at h
    rcases List.mem_cons.1 h with h | h
    · subst h
      exact ⟨by simp [Owned.at?], [], .here projected ty⟩
    · obtain ⟨s, _, h⟩ := List.mem_flatMap.1 h
      obtain ⟨x, hx, w, hw, z, hz, rfl⟩ := mem_underParts.1 h
      obtain ⟨at_, T, hT⟩ := tailValues_tags n false w x.2 z hz
      have first := wildParts_tags [s] projected _ ty x hx
      refine ⟨by rw [rel_at?_append, hw]; exact at_, [s] ++ T, ?_⟩
      show TagSteps σ projected ty ([s] ++ T) (tagsTo (some o) (x.1 ++ z.1)) z.2.2
      rw [tagsTo_append, Option.bind_some, hw]
      refine first.append ?_
      rw [first.empty, List.isEmpty_cons, Bool.and_false]
      exact hT

theorem tags_isEmpty (o : Option Owned) (p : Path) : (tagsTo o p).isEmpty = p.isEmpty := by cases p <;> rfl

theorem valuesBelow_tags {extra : List Nat} {projected : Bool} {o : Owned} {ty : σ.Ty} {R : SPath} {y : Path × Owned × σ.Ty}
    (h : y ∈ valuesBelow σ projected o ty R extra) :
    o.at? y.1 = some y.2.1 ∧ ∃ T, TagSteps σ projected ty (R ++ T) (tagsTo (some o) y.1) y.2.2 := by
  unfold valuesBelow at h
  obtain ⟨x, hx, w, hw, z, hz, rfl⟩ := mem_underParts.1 h
  obtain ⟨at_, T, hT⟩ := tailValues_tags _ _ _ _ z hz
  refine ⟨by rw [rel_at?_append, hw]; exact at_, T, ?_⟩
  show TagSteps σ projected ty (R ++ T) (tagsTo (some o) (x.1 ++ z.1)) z.2.2
  rw [tagsTo_append, Option.bind_some, hw]
  refine (wildParts_tags R projected _ ty x hx).append ?_
  rw [tags_isEmpty]
  exact hT

theorem partsFrom_tags {extra : List Nat} {projected : Bool} {o : Owned} {ty : σ.Ty} {c : ChangedPlace} {p : Path}
    (h : p ∈ c.partsFrom σ projected o ty extra) : TagNames σ c projected ty (tagsTo (some o) p) := by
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
      have steps := wildParts_tags _ _ _ _ x hx
      rw [tagsTo_append]
      exact .word (w := w) hw (by rw [steps.empty]; exact hr) steps (by rw [tagsTo_numbers]; exact hm)
  | none =>
    by_cases hl : ∃ x, c.path.getLast? = some (.index x)
    · obtain ⟨x, hl⟩ := hl
      rw [partsFrom_slots hw hl] at h
      obtain ⟨y, hy, hp⟩ := List.mem_filterMap.1 h
      obtain ⟨el, he, rfl⟩ := Option.map_eq_some_iff.1 hp
      have steps := wildParts_tags _ _ _ _ y hy
      rw [tagsTo_append]
      exact .slots hw hl steps (by rw [he]; rfl) (by rw [tagsTo_numbers, steps.empty])
    · have hl : ∀ x, c.path.getLast? ≠ some (.index x) := fun x hx => hl ⟨x, hx⟩
      rw [partsFrom_path hw hl] at h
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
      exact .part hw hl (wildParts_tags _ _ _ _ y hy)

theorem mem_roomsFrom {extra : List Nat} {projected : Bool} {o : Owned} {ty : σ.Ty} {c : ChangedPlace} {p : Path} :
    p ∈ c.roomsFrom σ projected o ty extra ↔ ∃ m, c.word = some m ∧ (projected && c.path.isEmpty) = false ∧
      ∃ x ∈ wildParts σ projected (some o) ty c.path extra, (σ.element x.2).isSome = true ∧
        ∃ w q, o.at? x.1 = some w ∧ σ.measurePath x.2 w m = some q ∧ p = x.1 ++ σ.slotsPath x.2 := by
  unfold ChangedPlace.roomsFrom
  cases c.word with
  | none => simp
  | some m =>
    cases hr : (projected && c.path.isEmpty) with
    | true => simp
    | false =>
      dsimp only
      constructor
      · intro h
        obtain ⟨x, hx, h⟩ := List.mem_filterMap.1 h
        by_cases he : (σ.element x.2).isSome = true
        · rw [ite_eq_left he] at h
          obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
          obtain ⟨w, h1, h2⟩ := Option.bind_eq_some_iff.1 hq
          exact ⟨m, rfl, rfl, x, hx, he, w, q, h1, h2, rfl⟩
        · rw [ite_eq_right he] at h
          cases h
      · rintro ⟨m', eq, _, x, hx, he, w, q, h1, h2, rfl⟩
        cases eq
        refine List.mem_filterMap.2 ⟨x, hx, ?_⟩
        rw [ite_eq_left he, h1, Option.bind_some, h2]
        rfl

theorem roomsFrom_tags {extra : List Nat} {projected : Bool} {o : Owned} {ty : σ.Ty} {c : ChangedPlace} {p : Path}
    (h : p ∈ c.roomsFrom σ projected o ty extra) : TagRooms σ c projected ty (tagsTo (some o) p) := by
  obtain ⟨m, hw, hr, x, hx, he, w, q, _, hm, rfl⟩ := mem_roomsFrom.1 h
  have steps := wildParts_tags _ _ _ _ x hx
  rw [tagsTo_append]
  exact .room hw (by rw [steps.empty]; exact hr) steps he hm (tagsTo_numbers _ _)

theorem fromEach_tags {extra : List Nat} {f : Bool → Owned → σ.Ty → List Path} {F : Bool → σ.Ty → Tagged → Prop} {c : ChangedPlace}
    (one : ∀ {projected : Bool} {o : Owned} {ty : σ.Ty} {p : Path}, p ∈ f projected o ty →
      F projected ty (tagsTo (some o) p)) {projected : Bool} {o : Owned} {ty : σ.Ty} {p : Path}
    (h : p ∈ c.fromEach σ f projected o ty extra) : FromEach σ F c projected ty (tagsTo (some o) p) := by
  unfold ChangedPlace.fromEach at h
  unfold FromEach
  cases ha : c.above with
  | none =>
    rw [ha] at h
    exact one h
  | some R =>
    rw [ha] at h
    obtain ⟨y, hy, h⟩ := List.mem_flatMap.1 h
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h
    obtain ⟨at_, T, hT⟩ := valuesBelow_tags hy
    refine ⟨T, _, y.2.2, tagsTo (some y.2.1) r, hT, ?_, ?_⟩
    · rw [tags_isEmpty]
      exact one hr
    · rw [tagsTo_append, Option.bind_some, at_]

theorem partsIn_named {extra : List Nat} {cs : List ChangedPlace} {c : ChangedPlace} (hc : c ∈ cs) {projected : Bool} {o : Owned}
    {ty : σ.Ty} {p : Path} (h : p ∈ c.partsIn σ projected o ty extra) : namedAt σ cs projected ty (tagsTo (some o) p) :=
  ⟨c, hc, _, [], (List.append_nil _).symm, fromEach_tags (σ := σ) (c := c)
    (f := fun pj w t => c.partsFrom σ pj w t extra) (F := TagNames σ c) partsFrom_tags h⟩

theorem roomsIn_named {extra : List Nat} {cs : List ChangedPlace} {c : ChangedPlace} (hc : c ∈ cs) {projected : Bool} {o : Owned}
    {ty : σ.Ty} {p : Path} (h : p ∈ c.roomsIn σ projected o ty extra) : roomsAt σ cs projected ty (tagsTo (some o) p) :=
  ⟨c, hc, fromEach_tags (σ := σ) (c := c)
    (f := fun pj w t => c.roomsFrom σ pj w t extra) (F := TagRooms σ c) roomsFrom_tags h⟩

/-! ### And what is named, a content gives where it has it -/

/-- A value stored in another keeps its slots beside their descriptor. -/
theorem TagSteps.slots_apart (laws : StateLaws σ) {projected : Bool} {ty t : σ.Ty} {P : SPath} {s : Tagged}
    (h : TagSteps σ projected ty P s t) (he : (σ.wildElement t).isSome = true) : s = [] ∨ σ.slotsPath t ≠ [] := by
  induction h with
  | here => exact .inl rfl
  | field hf rest ih =>
    refine .inr ?_
    cases rest with
    | here => exact laws.wild_part_slots _ _ (.inl ⟨_, _, hf⟩) he
    | _ => exact (ih he).resolve_left (by simp)
  | payload hv hf hn rest ih =>
    refine .inr ?_
    cases rest with
    | here => exact laws.wild_part_slots _ _ (.inr (.inl ⟨_, _, _, hf⟩)) he
    | _ => exact (ih he).resolve_left (by simp)
  | index hel hb rest ih =>
    refine .inr ?_
    cases rest with
    | here => exact laws.wild_part_slots _ _ (.inr (.inr hel)) he
    | _ => exact (ih he).resolve_left (by simp)

theorem tags_split {o : Option Owned} {p : Path} {s b : Tagged} (h : tagsTo o p = s ++ b) :
    ∃ x y, p = x ++ y ∧ s = tagsTo o x ∧ b = tagsTo (o.bind fun w => w.at? x) y := by
  have shape := tagsTo_numbers p o
  rw [h, List.map_append] at shape
  subst shape
  rw [tagsTo_append] at h
  have len : s.length = (tagsTo o (s.map Prod.snd)).length := by
    have := congrArg List.length (tagsTo_numbers (s.map Prod.snd) o)
    rw [List.length_map, List.length_map] at this
    exact this.symm
  obtain ⟨h1, h2⟩ := List.append_inj h.symm len
  exact ⟨_, _, rfl, h1, h2⟩

/-- What a place's own path names, but the whole of the value it starts from,
has a value above it. -/
theorem TagNames.partsFrom {extra : List Nat} (laws : StateLaws σ) {c : ChangedPlace} {projected : Bool} {ty : σ.Ty} {o : Owned}
    {p : Path} (h : TagNames σ c projected ty (tagsTo (some o) p)) (reach : ListedIn (some o) p extra) :
    p ∈ c.partsFrom σ projected o ty extra := by
  generalize e : tagsTo (some o) p = s at h
  cases h with
  | part hw hl steps =>
    rw [partsFrom_path hw hl]
    exact List.mem_map.2 ⟨(p, _), tags_listed steps (some o) p e.symm reach, rfl⟩
  | @slots s b t x hw hl steps he hb =>
    obtain ⟨p1, p2, rfl, rfl, rfl⟩ := tags_split e
    rw [tagsTo_numbers] at hb
    rw [partsFrom_slots hw hl]
    obtain ⟨el, hel⟩ := Option.isSome_iff_exists.1 he
    refine List.mem_filterMap.2 ⟨(p1, t), tags_listed steps (some o) p1 rfl (reach.above (List.prefix_append _ _)), ?_⟩
    show (σ.wildElement t).map (fun _ => p1 ++ slotsBelow σ (projected && c.path.dropLast.isEmpty) t) = some (p1 ++ p2)
    rw [hel, hb, steps.empty]
    rfl
  | @word s b t m w hw hr steps hm =>
    obtain ⟨p1, p2, rfl, rfl, rfl⟩ := tags_split e
    rw [tagsTo_numbers] at hm
    rw [partsFrom_word hw (by rw [← steps.empty]; exact hr)]
    obtain ⟨u, hu⟩ := ListedIn.value reach (.inl fun h0 => laws.measure_inside t w m (by rw [hm, h0]))
    refine List.mem_flatMap.2
      ⟨(p1, t), tags_listed steps (some o) p1 rfl (reach.above (List.prefix_append _ _)), ?_⟩
    have hm' : σ.measurePath t u m = some p2 := (laws.measure_path t m u w).trans hm
    simp [hu, hm']

theorem TagRooms.roomsFrom {extra : List Nat} (laws : StateLaws σ) {c : ChangedPlace} {projected : Bool} {ty : σ.Ty} {o : Owned}
    {p : Path} (h : TagRooms σ c projected ty (tagsTo (some o) p)) (reach : ListedIn (some o) p extra) :
    p ∈ c.roomsFrom σ projected o ty extra := by
  generalize e : tagsTo (some o) p = s at h
  cases h with
  | @room s b t m w q hw hr steps he hm hb =>
    obtain ⟨p1, p2, rfl, rfl, rfl⟩ := tags_split e
    rw [tagsTo_numbers] at hb
    subst hb
    obtain ⟨u, hu⟩ := ListedIn.value reach ((steps.slots_apart laws (StateSetting.wild_some he)).symm.imp id fun h0 => by
      cases p1 with
      | nil => rfl
      | cons => simp [tagsTo] at h0)
    exact mem_roomsFrom.2 ⟨m, hw, by rw [← steps.empty]; exact hr, (p1, t),
      tags_listed steps (some o) p1 rfl (reach.above (List.prefix_append _ _)), he, u, q, hu,
      (laws.measure_path t m u w).trans hm, rfl⟩

/-- A place that is not all of each value below a prefix names, from a value
stored in another, a part of it. -/
theorem TagNames.proper (laws : StateLaws σ) {c : ChangedPlace} (hc : c.everyValue = false) {R T : SPath}
    (ha : c.above = some R) {projected : Bool} {ty t : σ.Ty} {s r : Tagged}
    (steps : TagSteps σ projected ty T s t) (h : TagNames σ c (projected && s.isEmpty) t r) : s = [] ∨ r ≠ [] := by
  cases h with
  | part hw hl own =>
    refine .inr fun e => ?_
    have h0 := own.empty
    rw [e] at h0
    simp [ChangedPlace.everyValue, ha, hw, ← h0] at hc
  | @slots s' b t' x hw hl own he hb =>
    by_cases h0 : s' = []
    · subst h0
      cases hs : s with
      | nil => exact .inl rfl
      | cons e s'' =>
        refine .inr fun h1 => ?_
        rw [List.nil_append] at h1
        subst h1
        rw [hs, List.isEmpty_cons, Bool.and_false, Bool.false_and] at hb
        rcases (steps.append own).slots_apart laws he with h2 | h2
        · simp [hs] at h2
        · exact h2 hb.symm
    · exact .inr fun h1 => h0 (List.append_eq_nil_iff.1 h1).1
  | @word s' b t' m w hw hr own hm =>
    exact .inr fun h1 => laws.measure_inside t' w m (by rw [hm, (List.append_eq_nil_iff.1 h1).2]; rfl)

theorem TagRooms.proper (laws : StateLaws σ) {c : ChangedPlace} {T : SPath} {projected : Bool} {ty t : σ.Ty}
    {s r : Tagged} (steps : TagSteps σ projected ty T s t) (h : TagRooms σ c (projected && s.isEmpty) t r) :
    s = [] ∨ r ≠ [] := by
  cases h with
  | @room s' b t' m w q hw hr own he hm hb =>
    rcases (steps.append own).slots_apart laws (StateSetting.wild_some he) with h | h
    · exact .inl (List.append_eq_nil_iff.1 h).1
    · refine .inr fun h1 => h ?_
      rw [← hb, (List.append_eq_nil_iff.1 h1).2]
      rfl

theorem fromEach_found {extra : List Nat} (laws : StateLaws σ) {f : Bool → Owned → σ.Ty → List Path} {F : Bool → σ.Ty → Tagged → Prop}
    {c : ChangedPlace}
    (one : ∀ {projected : Bool} {o : Owned} {ty : σ.Ty} {p : Path}, F projected ty (tagsTo (some o) p) → ListedIn (some o) p extra →
      p ∈ f projected o ty)
    (proper : ∀ {R T : SPath} {projected : Bool} {ty t : σ.Ty} {s r : Tagged}, c.above = some R →
      TagSteps σ projected ty T s t → F (projected && s.isEmpty) t r → s = [] ∨ r ≠ [])
    {projected : Bool} {o : Owned} {ty : σ.Ty} {p : Path} (h : FromEach σ F c projected ty (tagsTo (some o) p))
    (reach : ListedIn (some o) p extra) : p ∈ c.fromEach σ f projected o ty extra := by
  unfold FromEach at h
  unfold ChangedPlace.fromEach
  cases ha : c.above with
  | none =>
    rw [ha] at h
    exact one h reach
  | some R =>
    rw [ha] at h
    obtain ⟨T, s1, t, r, steps, own, e⟩ := h
    have part := proper ha steps own
    obtain ⟨p1, p2, rfl, rfl, rfl⟩ := tags_split e
    rw [tags_isEmpty] at own
    obtain ⟨w, hw⟩ := ListedIn.value reach (part.symm.imp (fun h h0 => h (by rw [h0]; rfl)) fun h => by
      cases p1 with
      | nil => rfl
      | cons => simp [tagsTo] at h)
    have listed := below_listed laws
      (tags_listed steps (some o) p1 rfl (reach.above (List.prefix_append _ _))) hw
    refine List.mem_flatMap.2 ⟨_, listed, List.mem_map.2 ⟨p2, one ?_ (by simpa only [Option.bind_some, hw] using ListedIn.below (x := p1) reach), rfl⟩⟩
    rw [Option.bind_some, hw] at own
    exact own

theorem named_partsIn {extra : List Nat} (laws : StateLaws σ) {c : ChangedPlace} (hc : c.everyValue = false) {projected : Bool} {o : Owned}
    {ty : σ.Ty} {p : Path} (h : FromEach σ (TagNames σ c) c projected ty (tagsTo (some o) p)) (reach : ListedIn (some o) p extra) :
    p ∈ c.partsIn σ projected o ty extra :=
  fromEach_found laws (fun h r => h.partsFrom laws r) (fun ha steps h => h.proper laws hc ha steps) h reach

theorem named_roomsIn {extra : List Nat} (laws : StateLaws σ) {c : ChangedPlace} {projected : Bool} {o : Owned}
    {ty : σ.Ty} {p : Path} (h : FromEach σ (TagRooms σ c) c projected ty (tagsTo (some o) p)) (reach : ListedIn (some o) p extra) :
    p ∈ c.roomsIn σ projected o ty extra :=
  fromEach_found laws (fun h r => h.roomsFrom laws r) (fun _ steps h => h.proper laws steps) h reach

/-! ## A place that takes in another names what it names -/

theorem TagSteps.whole {projected : Bool} {ty t : σ.Ty} {P : SPath} {s : Tagged} (h : TagSteps σ projected ty P s t)
    (e : P = []) : s = [] ∧ t = ty := by
  subst e
  cases h
  exact ⟨rfl, rfl⟩

/-- A path of steps that ends at a subscript passes the sequence it is in. -/
theorem TagSteps.last {projected : Bool} {ty t : σ.Ty} {P : SPath} {x : String} {s : Tagged}
    (h : TagSteps σ projected ty P s t) (hl : P.getLast? = some (.index x)) :
    ∃ s1 b e u, s = s1 ++ b ++ [e] ∧ TagSteps σ projected ty P.dropLast s1 u ∧ (σ.wildElement u).isSome = true ∧
      b.map Prod.snd = slotsBelow σ (projected && s1.isEmpty) u := by
  rw [last_split P _ hl] at h
  obtain ⟨s1, s2, u, rfl, h1, h2⟩ := TagSteps.split _ h
  cases h2 with
  | index he hb rest =>
    cases rest
    exact ⟨s1, _, _, u, (List.append_assoc _ _ _).symm, h1, by rw [he]; rfl, hb⟩

/-- Every place at or below where a path leads is at or below a part the path
names as a changed place. -/
theorem TagSteps.named {projected : Bool} {ty t : σ.Ty} {c : ChangedPlace} {s : Tagged} (hw : c.word = none)
    (h : TagSteps σ projected ty c.path s t) : ∃ s1 s2, s = s1 ++ s2 ∧ TagNames σ c projected ty s1 := by
  by_cases hl : ∃ x, c.path.getLast? = some (.index x)
  · obtain ⟨x, hl⟩ := hl
    obtain ⟨s1, b, e, u, rfl, h1, he, hb⟩ := h.last hl
    exact ⟨s1 ++ b, [e], rfl, .slots hw hl h1 he hb⟩
  · exact ⟨s, [], (List.append_nil _).symm, .part hw (fun x hx => hl ⟨x, hx⟩) h⟩

theorem anyOffsets_last {P Q : SPath} (e : P.anyOffsets = Q.anyOffsets) :
    (∃ x, P.getLast? = some (.index x)) → ∃ x, Q.getLast? = some (.index x) := by
  rintro ⟨x, hx⟩
  have h : P.anyOffsets.getLast? = some (.index "*") := by
    unfold SPath.anyOffsets
    rw [List.getLast?_map, hx]
    rfl
  rw [e] at h
  unfold SPath.anyOffsets at h
  rw [List.getLast?_map] at h
  obtain ⟨y, hy, hq⟩ := Option.map_eq_some_iff.1 h
  cases y with
  | index y => exact ⟨y, hy⟩
  | _ => cases hq

theorem anyOffsets_dropLast {P Q : SPath} (e : P.anyOffsets = Q.anyOffsets) :
    SPath.anyOffsets P.dropLast = SPath.anyOffsets Q.dropLast := by
  have one : ∀ P : SPath, SPath.anyOffsets P.dropLast = P.anyOffsets.dropLast := fun P => by
    simp [SPath.anyOffsets, List.map_dropLast]
  rw [one, one, e]

/-- The parts of a place's own path are at or below those of the same path, or
of one that starts it. -/
theorem TagNames.taken {c d : ChangedPlace} {projected : Bool} {ty : σ.Ty} {s : Tagged}
    (own : c.ownTakesIn d = true) (h : TagNames σ d projected ty s) :
    ∃ s1 s2, s = s1 ++ s2 ∧ TagNames σ c projected ty s1 := by
  unfold ChangedPlace.ownTakesIn at own
  cases hc : c.word with
  | some m =>
    rw [hc] at own
    obtain ⟨path, word⟩ := Bool.and_eq_true_iff.1 own
    have path := beq_iff_eq.1 path
    have word : some m = d.word := beq_iff_eq.1 word
    cases h with
    | part hw => rw [hw] at word; cases word
    | slots hw => rw [hw] at word; cases word
    | word hw hr steps hm =>
      rw [hw] at word
      cases word
      exact ⟨_, [], (List.append_nil _).symm, .word hc hr (steps.wide path.symm) hm⟩
  | none =>
    rw [hc] at own
    have own : c.path.anyOffsets.isPrefixOf d.path.anyOffsets = true := own
    have further : ∀ {s : Tagged} {t : σ.Ty} (b : Tagged), TagSteps σ projected ty d.path s t →
        ∃ s1 s2, s ++ b = s1 ++ s2 ∧ TagNames σ c projected ty s1 := by
      intro s t b steps
      obtain ⟨_, a1, a2, _, rfl, _, h1, _⟩ := steps.start own
      obtain ⟨b1, b2, rfl, h2⟩ := h1.named hc
      exact ⟨b1, b2 ++ a2 ++ b, by simp, h2⟩
    cases h with
    | part hw hl steps => simpa using further [] steps
    | word hw hr steps hm => exact further _ steps
    | @slots s b t x hw hl steps he hb =>
      obtain ⟨r, hr⟩ := List.isPrefixOf_iff_prefix.1 own
      by_cases h0 : r = []
      · subst h0
        rw [List.append_nil] at hr
        obtain ⟨y, hy⟩ := anyOffsets_last hr.symm ⟨x, hl⟩
        exact ⟨_, [], (List.append_nil _).symm, .slots hc hy (steps.wide (anyOffsets_dropLast hr.symm)) he hb⟩
      · have short : c.path.anyOffsets.isPrefixOf (SPath.anyOffsets d.path.dropLast) = true := by
          refine List.isPrefixOf_iff_prefix.2 ⟨r.dropLast, ?_⟩
          rw [← List.dropLast_append_of_ne_nil h0, hr]
          simp [SPath.anyOffsets, List.map_dropLast]
        obtain ⟨_, a1, a2, _, rfl, _, h1, _⟩ := steps.start short
        obtain ⟨b1, b2, rfl, h2⟩ := h1.named hc
        exact ⟨b1, b2 ++ a2 ++ b, by simp, h2⟩

/-- A step past a place's own path leads to where the path does. -/
theorem TagNames.further {c : ChangedPlace} {projected : Bool} {ty t : σ.Ty} {P : SPath} {s : Tagged}
    (hw : c.word = none) (le : c.path.anyOffsets.isPrefixOf P.anyOffsets = true) (h : TagSteps σ projected ty P s t) :
    ∃ s1 s2, s = s1 ++ s2 ∧ TagNames σ c projected ty s1 := by
  obtain ⟨_, a1, a2, _, rfl, _, h1, _⟩ := h.start le
  obtain ⟨b1, b2, rfl, h2⟩ := h1.named hw
  exact ⟨b1, b2 ++ a2, by simp, h2⟩

theorem TagRooms.taken {c d : ChangedPlace} {projected : Bool} {ty : σ.Ty} {s : Tagged}
    (own : c.ownTakesIn d = true) (h : TagRooms σ d projected ty s) :
    TagRooms σ c projected ty s ∨ ∃ s1 s2, s = s1 ++ s2 ∧ TagNames σ c projected ty s1 := by
  unfold ChangedPlace.ownTakesIn at own
  cases h with
  | @room s b t m w q hw hr steps he hm hb =>
    cases hc : c.word with
    | some m' =>
      rw [hc] at own
      obtain ⟨path, word⟩ := Bool.and_eq_true_iff.1 own
      have path := beq_iff_eq.1 path
      have word : some m' = d.word := beq_iff_eq.1 word
      rw [hw] at word
      cases word
      exact .inl (.room hc hr (steps.wide path.symm) he hm hb)
    | none =>
      rw [hc] at own
      obtain ⟨b1, b2, rfl, h2⟩ := TagNames.further hc own steps
      exact .inr ⟨b1, b2 ++ b, by simp, h2⟩

/-- A path that a prefix's subscripts match starts with the prefix. -/
theorem TagSteps.from_ {projected : Bool} {ty t : σ.Ty} {R Q : SPath} {s : Tagged} (h : TagSteps σ projected ty Q s t)
    (le : R.anyOffsets.isPrefixOf Q.anyOffsets = true) : ∃ T, TagSteps σ projected ty (R ++ T) s t := by
  obtain ⟨r, hr⟩ := List.isPrefixOf_iff_prefix.1 le
  refine ⟨Q.drop R.length, h.wide ?_⟩
  have len : R.anyOffsets.length = R.length := by simp [SPath.anyOffsets]
  have one : ∀ a b : SPath, (a ++ b).anyOffsets = a.anyOffsets ++ b.anyOffsets := fun a b => by
    simp [SPath.anyOffsets]
  have two : SPath.anyOffsets (Q.drop R.length) = Q.anyOffsets.drop R.length := by simp [SPath.anyOffsets, List.map_drop]
  rw [one, two, ← hr, ← len, List.drop_left]

theorem last_drop {l : SPath} {k : Nat} {y : SStep} (h : (l.drop k).getLast? = some y) : l.getLast? = some y := by
  have e : l.getLast? = (l.take k ++ l.drop k).getLast? := by rw [List.take_append_drop]
  rw [e, List.getLast?_append, h]
  rfl

/-- What a path names goes on from a value its start leads to. -/
theorem TagNames.shift {d : ChangedPlace} {k : Nat} (hd : d.path.drop k ≠ [] ∨ d.word ≠ none) {projected : Bool}
    {ty : σ.Ty} {s : Tagged} (h : TagNames σ d projected ty s) : ∃ s1 r t, s = s1 ++ r ∧
      TagSteps σ projected ty (d.path.take k) s1 t ∧
      TagNames σ { d with path := d.path.drop k } (projected && s1.isEmpty) t r := by
  cases h with
  | part hw hl steps =>
    rw [← List.take_append_drop k d.path] at steps
    obtain ⟨s1, s2, u, rfl, h1, h2⟩ := TagSteps.split _ steps
    exact ⟨s1, s2, u, rfl, h1, .part hw (fun x hx => hl x (last_drop hx)) h2⟩
  | @slots s b t x hw hl steps he hb =>
    have ne := hd.resolve_right (· hw)
    have hl' : (d.path.drop k).getLast? = some (.index x) := by
      have e := List.getLast?_eq_some_getLast ne
      rw [e, ← last_drop e, hl]
    have path : d.path.dropLast = d.path.take k ++ (d.path.drop k).dropLast := by
      rw [← List.dropLast_append_of_ne_nil ne, List.take_append_drop]
    rw [path] at steps
    obtain ⟨s1, s2, u, rfl, h1, h2⟩ := TagSteps.split _ steps
    exact ⟨s1, s2 ++ b, u, List.append_assoc _ _ _, h1,
      .slots hw hl' h2 he (by rw [hb, empty_append, Bool.and_assoc])⟩
  | @word s b t m w hw hr steps hm =>
    rw [← List.take_append_drop k d.path] at steps
    obtain ⟨s1, s2, u, rfl, h1, h2⟩ := TagSteps.split _ steps
    exact ⟨s1, s2 ++ b, u, List.append_assoc _ _ _, h1,
      .word hw (by rw [Bool.and_assoc, ← empty_append]; exact hr) h2 hm⟩

theorem TagRooms.shift {d : ChangedPlace} (k : Nat) {projected : Bool}
    {ty : σ.Ty} {s : Tagged} (h : TagRooms σ d projected ty s) : ∃ s1 r t, s = s1 ++ r ∧
      TagSteps σ projected ty (d.path.take k) s1 t ∧
      TagRooms σ { d with path := d.path.drop k } (projected && s1.isEmpty) t r := by
  cases h with
  | @room s b t m w q hw hr steps he hm hb =>
    rw [← List.take_append_drop k d.path] at steps
    obtain ⟨s1, s2, u, rfl, h1, h2⟩ := TagSteps.split _ steps
    exact ⟨s1, s2 ++ b, u, List.append_assoc _ _ _, h1,
      .room hw (by rw [Bool.and_assoc, ← empty_append]; exact hr) h2 he hm hb⟩

theorem prefix_steps {R R' T : SPath} (h : R.anyOffsets.isPrefixOf R'.anyOffsets = true) :
    R.anyOffsets.isPrefixOf (SPath.anyOffsets (R' ++ T)) = true := by
  refine List.isPrefixOf_iff_prefix.2 ((List.isPrefixOf_iff_prefix.1 h).trans ⟨SPath.anyOffsets T, ?_⟩)
  simp [SPath.anyOffsets]

/-- A listed place names, at or above it, what a place it takes in names. -/
theorem takesIn_named {c d : ChangedPlace} (hc : c.everyValue = false) (h : c.takesIn d = true) {projected : Bool}
    {ty : σ.Ty} {s : Tagged} (n : FromEach σ (TagNames σ d) d projected ty s) :
    ∃ s1 s2, s = s1 ++ s2 ∧ FromEach σ (TagNames σ c) c projected ty s1 := by
  unfold ChangedPlace.takesIn at h
  unfold FromEach at n ⊢
  cases ha : c.above with
  | none =>
    cases hb : d.above with
    | none =>
      rw [ha, hb] at h
      rw [hb] at n
      exact n.taken h
    | some R =>
      rw [ha, hb] at h
      rw [hb] at n
      obtain ⟨word, le⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨T, s1, t, r, steps, _, rfl⟩ := n
      obtain ⟨b1, b2, rfl, h2⟩ := TagNames.further (Option.isNone_iff_eq_none.1 word) (prefix_steps le) steps
      exact ⟨b1, b2 ++ r, List.append_assoc _ _ _, h2⟩
  | some R =>
    cases hb : d.above with
    | none =>
      rw [ha, hb] at h
      rw [hb] at n
      obtain ⟨k, _, h⟩ := List.any_eq_true.1 h
      obtain ⟨le, own⟩ := Bool.and_eq_true_iff.1 h
      have rest : d.path.drop k ≠ [] ∨ d.word ≠ none := by
        refine Classical.byContradiction fun no => ?_
        obtain ⟨path, word⟩ := not_or.1 no
        have path := Classical.not_not.1 path
        have word := Classical.not_not.1 word
        unfold ChangedPlace.ownTakesIn at own
        cases hw : c.word with
        | some m =>
          rw [hw] at own
          have own := (Bool.and_eq_true_iff.1 own).2
          have own : some m = d.word := beq_iff_eq.1 own
          rw [word] at own
          cases own
        | none =>
          rw [hw] at own
          have own : c.path.anyOffsets.isPrefixOf (SPath.anyOffsets (d.path.drop k)) = true := own
          rw [path] at own
          have own := List.prefix_nil.1 (List.isPrefixOf_iff_prefix.1 own)
          have own : c.path = [] := List.map_eq_nil_iff.1 own
          simp [ChangedPlace.everyValue, ha, hw, own] at hc
      obtain ⟨s1, r, t, rfl, h1, h2⟩ := TagNames.shift rest n
      obtain ⟨T, h1⟩ := h1.from_ le
      change c.ownTakesIn { d with path := d.path.drop k } = true at own
      obtain ⟨r1, r2, rfl, h3⟩ := h2.taken own
      exact ⟨s1 ++ r1, r2, (List.append_assoc _ _ _).symm, T, s1, t, r1, h1, h3, rfl⟩
    | some R' =>
      rw [ha, hb] at h
      rw [hb] at n
      obtain ⟨le, own⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨T, s1, t, r, steps, n, rfl⟩ := n
      obtain ⟨T', h1⟩ := steps.from_ (prefix_steps (T := T) le)
      obtain ⟨r1, r2, rfl, h3⟩ := n.taken own
      exact ⟨s1 ++ r1, r2, (List.append_assoc _ _ _).symm, T', s1, t, r1, h1, h3, rfl⟩

theorem takesIn_rooms {c d : ChangedPlace} (h : c.takesIn d = true) {projected : Bool}
    {ty : σ.Ty} {s : Tagged} (n : FromEach σ (TagRooms σ d) d projected ty s) :
    FromEach σ (TagRooms σ c) c projected ty s ∨
      ∃ s1 s2, s = s1 ++ s2 ∧ FromEach σ (TagNames σ c) c projected ty s1 := by
  unfold ChangedPlace.takesIn at h
  unfold FromEach at n ⊢
  cases ha : c.above with
  | none =>
    cases hb : d.above with
    | none =>
      rw [ha, hb] at h
      rw [hb] at n
      exact n.taken h
    | some R =>
      rw [ha, hb] at h
      rw [hb] at n
      obtain ⟨word, le⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨T, s1, t, r, steps, _, rfl⟩ := n
      obtain ⟨b1, b2, rfl, h2⟩ := TagNames.further (Option.isNone_iff_eq_none.1 word) (prefix_steps le) steps
      exact .inr ⟨b1, b2 ++ r, List.append_assoc _ _ _, h2⟩
  | some R =>
    have goOn : ∀ {T : SPath} {s1 r : Tagged} {t : σ.Ty}, TagSteps σ projected ty (R ++ T) s1 t →
        (TagRooms σ c (projected && s1.isEmpty) t r ∨
          ∃ r1 r2, r = r1 ++ r2 ∧ TagNames σ c (projected && s1.isEmpty) t r1) →
        (∃ T s2 t r', TagSteps σ projected ty (R ++ T) s2 t ∧ TagRooms σ c (projected && s2.isEmpty) t r' ∧
          s1 ++ r = s2 ++ r') ∨ ∃ a b, s1 ++ r = a ++ b ∧ ∃ T s2 t r', TagSteps σ projected ty (R ++ T) s2 t ∧
            TagNames σ c (projected && s2.isEmpty) t r' ∧ a = s2 ++ r' := by
      intro T s1 r t steps own
      rcases own with own | ⟨r1, r2, rfl, own⟩
      · exact .inl ⟨T, s1, t, r, steps, own, rfl⟩
      · exact .inr ⟨s1 ++ r1, r2, (List.append_assoc _ _ _).symm, T, s1, t, r1, steps, own, rfl⟩
    cases hb : d.above with
    | none =>
      rw [ha, hb] at h
      rw [hb] at n
      obtain ⟨k, _, h⟩ := List.any_eq_true.1 h
      obtain ⟨le, own⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨s1, r, t, rfl, h1, h2⟩ := TagRooms.shift k n
      obtain ⟨T, h1⟩ := h1.from_ le
      change c.ownTakesIn { d with path := d.path.drop k } = true at own
      exact goOn h1 (h2.taken own)
    | some R' =>
      rw [ha, hb] at h
      rw [hb] at n
      obtain ⟨le, own⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨T, s1, t, r, steps, n, rfl⟩ := n
      obtain ⟨T', h1⟩ := steps.from_ (prefix_steps (T := T) le)
      exact goOn h1 (n.taken own)

/-- What some places name, a list that has them names. -/
theorem listed_named {listed places : List ChangedPlace} (hc : listed.any ChangedPlace.everyValue = false)
    (h : placesListed listed places = true) {projected : Bool} {ty : σ.Ty} {s : Tagged}
    (n : namedAt σ places projected ty s) : namedAt σ listed projected ty s := by
  obtain ⟨d, hd, s1, s2, rfl, n⟩ := n
  obtain ⟨c, hc', took⟩ := List.any_eq_true.1 (List.all_eq_true.1 h d hd)
  obtain ⟨a, b, rfl, included⟩ := takesIn_named (Bool.eq_false_iff.2 (List.any_eq_false.1 hc c hc')) took n
  exact ⟨c, hc', a, b ++ s2, List.append_assoc _ _ _, included⟩

theorem listed_rooms {listed places : List ChangedPlace} (h : placesListed listed places = true) {projected : Bool}
    {ty : σ.Ty} {s : Tagged} (n : roomsAt σ places projected ty s) :
    roomsAt σ listed projected ty s ∨ namedAt σ listed projected ty s := by
  obtain ⟨d, hd, n⟩ := n
  obtain ⟨c, hc, took⟩ := List.any_eq_true.1 (List.all_eq_true.1 h d hd)
  rcases takesIn_rooms took n with room | ⟨a, b, rfl, included⟩
  · exact .inl ⟨c, hc, room⟩
  · exact .inr ⟨c, hc, a, b, rfl, included⟩

/-! ## No place is exactly a part of a slot sequence -/

/-- A type with elements has no field and no payload field. -/
theorem no_field (laws : StateLaws σ) {ty e : σ.Ty} {f : String} {i : Nat} (he : (σ.wildElement ty).isSome = true)
    (hf : σ.field ty f = some (i, e)) : False := by
  obtain ⟨el, he⟩ := Option.isSome_iff_exists.1 he
  rcases StateSetting.wild_cases he with he | entry
  · have h := laws.layout_apart (.agg false 0 .nil) ty (.field f) (.field f) (.slot 0)
    simp [layoutApart, ObservationStep.part, hf, he] at h
  · rw [(laws.entry_alone _ _ entry).2.1 f] at hf
    cases hf

theorem payload_part {ty el : σ.Ty} {vn f : String} {vs : List String} {n i : Nat} (hv : σ.variants ty = some vs)
    (hf : σ.payloadField ty vn f = some (i, el)) (hn : indexIn vn vs = some n) :
    ObservationStep.part σ (.agg false n .nil) ty (.payload vn f) = some ([i], el) := by
  simp [ObservationStep.part, hv, hf, hn, Owned.tag?]

theorem no_payload (laws : StateLaws σ) {ty e : σ.Ty} {vn f : String} {vs : List String} {n i : Nat}
    (he : (σ.wildElement ty).isSome = true) (hv : σ.variants ty = some vs) (hf : σ.payloadField ty vn f = some (i, e))
    (hn : indexIn vn vs = some n) : False := by
  obtain ⟨el, he⟩ := Option.isSome_iff_exists.1 he
  rcases StateSetting.wild_cases he with he | entry
  · have h := laws.layout_apart (.agg false n .nil) ty (.payload vn f) (.payload vn f) (.slot 0)
    unfold layoutApart at h
    rw [payload_part hv hf hn] at h
    simp [he] at h
  · rw [(laws.entry_alone _ _ entry).2.2 vn f] at hf
    cases hf

/-- Two ways to a place of a content pass the same values: one goes on from
where the other ends. -/
theorem TagSteps.compare (laws : StateLaws σ) {projected : Bool} {ty t : σ.Ty} {P : SPath} {s : Tagged}
    (h : TagSteps σ projected ty P s t) : ∀ {P' : SPath} {s' : Tagged} {t' : σ.Ty}, TagSteps σ projected ty P' s' t' →
      ∀ {r r' : Tagged}, s ++ r = s' ++ r' →
        (∃ d Q, s' = s ++ d ∧ TagSteps σ (projected && s.isEmpty) t Q d t') ∨
          ∃ d Q, s = s' ++ d ∧ TagSteps σ (projected && s'.isEmpty) t' Q d t := by
  have onward : ∀ {projected : Bool} {el t t' : σ.Ty} {s s' : Tagged} (h : Tagged), h ≠ [] →
      ((∃ d Q, s' = s ++ d ∧ TagSteps σ (false && s.isEmpty) t Q d t') ∨
        ∃ d Q, s = s' ++ d ∧ TagSteps σ (false && s'.isEmpty) t' Q d t) →
      (∃ d Q, h ++ s' = h ++ s ++ d ∧ TagSteps σ (projected && (h ++ s).isEmpty) t Q d t') ∨
        ∃ d Q, h ++ s = h ++ s' ++ d ∧ TagSteps σ (projected && (h ++ s').isEmpty) t' Q d t := by
    intro projected _ t t' s s' h ne both
    have e : ∀ x : Tagged, (projected && (h ++ x).isEmpty) = false := fun x => by
      cases h with
      | nil => exact absurd rfl ne
      | cons => simp
    rcases both with ⟨d, Q, rfl, one⟩ | ⟨d, Q, rfl, one⟩
    · exact .inl ⟨d, Q, (List.append_assoc _ _ _).symm, by rw [e]; exact one⟩
    · exact .inr ⟨d, Q, (List.append_assoc _ _ _).symm, by rw [e]; exact one⟩
  induction h with
  | here projected ty =>
    intro P' s' t' h' r r' _
    exact .inl ⟨s', P', rfl, by rw [List.isEmpty_nil, Bool.and_true]; exact h'⟩
  | @field projected ty el t f g i rest s hf steps ih =>
    intro P' s' t' h' r r' eq
    cases h' with
    | here => exact .inr ⟨_, .field f :: rest, rfl, by rw [List.isEmpty_nil, Bool.and_true]; exact .field hf steps⟩
    | @field _ _ el' _ f' g' i' rest' s' hf' steps' =>
      obtain ⟨e1, e2⟩ := List.cons.inj eq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
      have same := laws.parts_distinct ty (.agg false 0 .nil) (.field f) (.field f') [i] el el'
        (by simp [ObservationStep.part, hf]) (by simp [ObservationStep.part, hf'])
      cases same
      rw [hf] at hf'
      cases hf'
      exact onward (el := el) [(g, i)] (List.cons_ne_nil _ _) (ih steps' e2)
    | @payload _ _ el' _ vn f' vs n i' rest' s' hv hf' hn steps' =>
      obtain ⟨e1, e2⟩ := List.cons.inj eq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
      have same := laws.parts_distinct ty (.agg false n .nil) (.field f) (.payload vn f') [i] el el'
        (by simp [ObservationStep.part, hf]) (payload_part hv hf' hn)
      cases same
    | index he => exact (no_field laws (by rw [he]; rfl) hf).elim
  | @payload projected ty el t vn f vs n i rest s hv hf hn steps ih =>
    intro P' s' t' h' r r' eq
    cases h' with
    | here => exact .inr ⟨_, .payload vn f :: rest, rfl, by rw [List.isEmpty_nil, Bool.and_true]; exact .payload hv hf hn steps⟩
    | @field _ _ el' _ f' g' i' rest' s' hf' steps' =>
      obtain ⟨e1, e2⟩ := List.cons.inj eq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
      have same := laws.parts_distinct ty (.agg false n .nil) (.field f') (.payload vn f) [i] el' el
        (by simp [ObservationStep.part, hf']) (payload_part hv hf hn)
      cases same
    | @payload _ _ el' _ vn' f' vs' n' i' rest' s' hv' hf' hn' steps' =>
      obtain ⟨e1, e2⟩ := List.cons.inj eq
      obtain ⟨e3, rfl⟩ := Prod.mk.inj e1
      cases e3
      have same := laws.parts_distinct ty (.agg false n .nil) (.payload vn f) (.payload vn' f') [i] el el'
        (payload_part hv hf hn) (payload_part hv' hf' hn')
      cases same
      rw [hf] at hf'
      cases hf'
      exact onward (el := el) [(some n, i)] (List.cons_ne_nil _ _) (ih steps' e2)
    | index he => exact (no_payload laws (by rw [he]; rfl) hv hf hn).elim
  | @index projected ty el t x b e rest s he hb steps ih =>
    intro P' s' t' h' r r' eq
    cases h' with
    | here => exact .inr ⟨_, .index x :: rest, rfl, by rw [List.isEmpty_nil, Bool.and_true]; exact .index he hb steps⟩
    | field hf' => exact (no_field laws (by rw [he]; rfl) hf').elim
    | payload hv hf hn => exact (no_payload laws (by rw [he]; rfl) hv hf hn).elim
    | @index _ _ el' _ x' b' e' rest' s' he' hb' steps' =>
      rw [he] at he'
      cases he'
      have len : b.length = b'.length := by
        have := congrArg List.length (hb.trans hb'.symm)
        simpa using this
      rw [List.append_assoc, List.append_assoc] at eq
      obtain ⟨rfl, e2⟩ := List.append_inj eq len
      obtain ⟨rfl, e3⟩ := List.cons.inj e2
      have := onward (projected := projected) (el := el) (b ++ [e]) (by simp) (ih steps' e3)
      simpa using this

/-- Where an own path names a part, or the slot sequence a measure's window
has, the value it is of. -/
theorem fromEach_site {F : Bool → σ.Ty → Tagged → Prop} {c : ChangedPlace} {projected : Bool} {ty : σ.Ty} {s : Tagged}
    (h : FromEach σ F c projected ty s) : ∃ T s1 t r, TagSteps σ projected ty T s1 t ∧
      F (projected && s1.isEmpty) t r ∧ s = s1 ++ r ∧ (c.above = none → s1 = []) := by
  unfold FromEach at h
  cases ha : c.above with
  | none =>
    rw [ha] at h
    exact ⟨[], [], ty, s, .here _ _, by simpa using h, rfl, fun _ => rfl⟩
  | some R =>
    rw [ha] at h
    obtain ⟨T, s1, t, r, steps, h, e⟩ := h
    exact ⟨R ++ T, s1, t, r, steps, h, e, fun h => nomatch h⟩

/-- A step from a type with elements passes the slot sequence and one slot. -/
theorem TagSteps.passes (laws : StateLaws σ) {projected : Bool} {ty t : σ.Ty} {P : SPath} {s : Tagged}
    (h : TagSteps σ projected ty P s t) (he : (σ.wildElement ty).isSome = true) :
    (s = [] ∧ t = ty) ∨ ∃ b e s' el Q, s = b ++ e :: s' ∧ b.map Prod.snd = slotsBelow σ projected ty ∧
      σ.wildElement ty = some el ∧ TagSteps σ false el Q s' t := by
  cases h with
  | here => exact .inl ⟨rfl, rfl⟩
  | field hf => exact (no_field laws he hf).elim
  | payload hv hf hn => exact (no_payload laws he hv hf hn).elim
  | index hel hb rest => exact .inr ⟨_, _, _, _, _, rfl, hb, hel, rest⟩

/-- No listed place is exactly a part of a slot sequence: a place names all of
a sequence or goes on below a slot. The value the slots are of is at `w`, and its
slots are at `w ++ b`. -/
theorem slot_no_part (laws : StateLaws σ) {d : ChangedPlace} (hd : d.everyValue = false) {projected : Bool}
    {ty tw : σ.Ty} {T : SPath} {w b : Tagged} {e : Option Nat × Nat} (hT : TagSteps σ projected ty T w tw)
    (he : (σ.wildElement tw).isSome = true) (hb : b.map Prod.snd = slotsBelow σ (projected && w.isEmpty) tw)
    (part : FromEach σ (TagNames σ d) d projected ty (w ++ b ++ [e])) : False := by
  have len : b.length = (slotsBelow σ (projected && w.isEmpty) tw).length := by rw [← hb, List.length_map]
  -- A value at or above `w ++ b ++ [e]`: the window, its element there, or one above the window.
  have site : ∀ {P : SPath} {v rem : Tagged} {tv : σ.Ty}, TagSteps σ projected ty P v tv →
      w ++ (b ++ [e]) = v ++ rem → (v = w ∧ tv = tw ∧ rem = b ++ [e]) ∨
        (rem = [] ∧ v ≠ [] ∧ σ.wildElement tw = some tv) ∨
        ∃ d Q, d ≠ [] ∧ TagSteps σ (projected && v.isEmpty) tv Q d tw ∧ rem = d ++ (b ++ [e]) := by
    intro P v rem tv steps eq
    rcases hT.compare laws steps eq with ⟨d, Q, rfl, h⟩ | ⟨d, Q, rfl, h⟩
    · rw [List.append_assoc] at eq
      have eq := List.append_cancel_left eq
      rcases h.passes laws he with ⟨rfl, rfl⟩ | ⟨b', e', s', el, Q', rfl, hb', hel, rest⟩
      · exact .inl ⟨List.append_nil _, rfl, eq.symm⟩
      · have len' : b'.length = (slotsBelow σ (projected && w.isEmpty) tw).length := by
          have := congrArg List.length hb'
          rw [List.length_map] at this
          exact this
        have all := congrArg List.length eq
        simp only [List.length_append, List.length_cons, List.length_nil] at all
        have h1 : s' = [] := List.length_eq_zero_iff.1 (by omega)
        have h2 : rem = [] := List.length_eq_zero_iff.1 (by omega)
        have nil : Q' = [] := List.isEmpty_iff.1 (rest.empty.symm.trans (List.isEmpty_iff.2 h1))
        exact .inr (.inl ⟨h2, by simp, (rest.whole nil).2.symm ▸ hel⟩)
    · rw [List.append_assoc] at eq
      have eq := List.append_cancel_left eq
      by_cases h0 : d = []
      · subst h0
        have hQ : Q = [] := List.isEmpty_iff.1 h.empty.symm
        obtain ⟨_, rfl⟩ := h.whole hQ
        exact .inl ⟨(List.append_nil _).symm, rfl, eq.symm⟩
      · exact .inr (.inr ⟨d, Q, h0, h, eq.symm⟩)
  have child : ∀ {el : σ.Ty}, σ.wildElement tw = some el → (σ.wildElement el).isSome = true → σ.slotsPath el ≠ [] :=
    fun hel => laws.wild_part_slots _ _ (.inr (.inr hel))
  obtain ⟨T', s1, t, r, steps, own, eq, root⟩ := fromEach_site part
  rw [List.append_assoc] at eq
  cases own with
  | @part _ t2 hw hl own =>
    -- The last step is a field's, from a value that has no elements.
    have ne : d.path ≠ [] := by
      intro h0
      obtain ⟨rfl, _⟩ := own.whole h0
      cases ha : d.above with
      | none =>
        rw [root ha] at eq
        simp at eq
      | some => simp [ChangedPlace.everyValue, ha, hw, h0] at hd
    obtain ⟨x, hx⟩ : ∃ x, d.path.getLast? = some x := ⟨_, List.getLast?_eq_some_getLast ne⟩
    rw [last_split d.path _ hx] at own
    obtain ⟨a1, a2, u, rfl, h1, h2⟩ := TagSteps.split _ own
    obtain ⟨g, rfl, far⟩ : ∃ g, a2 = [g] ∧ ((σ.wildElement u).isSome = true → False) := by
      cases h2 with
      | field hf rest =>
        cases rest
        exact ⟨_, rfl, fun he => no_field laws he hf⟩
      | payload hv hf hn rest =>
        cases rest
        exact ⟨_, rfl, fun he => no_payload laws he hv hf hn⟩
      | index => exact absurd hx (hl _)
    rcases site (steps.append h1) (eq.trans (List.append_assoc _ _ _).symm) with
      ⟨_, rfl, _⟩ | ⟨h, _⟩ | ⟨d', _, h0, _, h⟩
    · exact far he
    · cases h
    · have all := congrArg List.length h
      have := List.length_pos_iff.2 h0
      simp only [List.length_append, List.length_cons, List.length_nil] at all
      omega
  | @slots r b2 t2 x hw hl own he2 hb2 =>
    have hb2 : b2.map Prod.snd = slotsBelow σ (projected && (s1 ++ r).isEmpty) t2 := by
      rw [hb2, empty_append, Bool.and_assoc]
    have len2 := congrArg List.length hb2
    rw [List.length_map] at len2
    rcases site (steps.append own) (eq.trans (List.append_assoc _ _ _).symm) with
      ⟨h, rfl, rfl⟩ | ⟨rfl, h, hel⟩ | ⟨d', _, h0, onward, rfl⟩
    · rw [h] at len2
      simp only [List.length_append, List.length_cons, List.length_nil] at len2
      omega
    · have no : (projected && (s1 ++ r).isEmpty) = false := by
        rw [List.isEmpty_eq_false_iff.2 h, Bool.and_false]
      rw [no] at hb2
      exact child hel he2 hb2.symm
    · rcases onward.passes laws he2 with ⟨h, _⟩ | ⟨b', e', s', _, _, rfl, hb', _⟩
      · exact h0 h
      · have len' := congrArg List.length hb'
        rw [List.length_map] at len'
        simp only [List.length_append, List.length_cons, List.length_nil] at len2
        omega
  | @word r b2 t2 m u hw hr own hm =>
    have hr : (projected && (s1 ++ r).isEmpty) = false := by
      rw [empty_append, ← Bool.and_assoc]
      exact hr
    have among : ∀ a, b2.map Prod.snd ∈ layoutPaths σ t2 a (.lookup 0 (some m)) := fun a =>
      List.mem_append_left _ (by
        show _ ∈ (σ.measurePath t2 a m).toList
        rw [laws.measure_path t2 m a u, hm]
        exact List.mem_cons_self)
    have over : ∀ {p : Path}, p <+: b2.map Prod.snd → pathsApart p (b2.map Prod.snd) = true → False := by
      intro p h1 h2
      have h1 := List.isPrefixOf_iff_prefix.2 h1
      simp [pathsApart, h1] at h2
    have beside : (σ.wildElement t2).isSome = true → σ.slotsPath t2 <+: b2.map Prod.snd → False := fun he h => by
      obtain ⟨el, he⟩ := Option.isSome_iff_exists.1 he
      exact over h (laws.wild_slots_beside t2 el u (some m) 0 he _ (among u))
    rcases site (steps.append own) (eq.trans (List.append_assoc _ _ _).symm) with
      ⟨h, rfl, rfl⟩ | ⟨rfl, _, _⟩ | ⟨d', _, h0, onward, rfl⟩
    · exact beside he ⟨[e.2], by rw [List.map_append, hb, ← h, hr]; rfl⟩
    · exact laws.measure_inside t2 u m hm
    · rw [hr] at onward
      cases onward with
      | here => exact h0 rfl
      | @field _ _ _ _ f g i _ s' hf _ =>
        have h := laws.layout_apart u t2 (.field f) (.field f) (.lookup 0 (some m))
        simp only [layoutApart, ObservationStep.part, hf, Option.map_some, Bool.and_eq_true] at h
        exact over ⟨(s' ++ (b ++ [e])).map Prod.snd, by simp⟩ (List.all_eq_true.1 h.1.2 _ (among u))
      | @payload _ _ _ _ vn f _ n i _ s' hv hf hn _ =>
        have h := laws.layout_apart (.agg false n .nil) t2 (.payload vn f) (.payload vn f) (.lookup 0 (some m))
        unfold layoutApart at h
        rw [payload_part hv hf hn] at h
        simp only [Bool.and_eq_true] at h
        exact over ⟨(s' ++ (b ++ [e])).map Prod.snd, by simp⟩ (List.all_eq_true.1 h.1.2 _ (among _))
      | @index _ _ _ _ _ b' e' _ s' hel hb' _ =>
        refine beside (by rw [hel]; rfl) ⟨(e' :: s' ++ (b ++ [e])).map Prod.snd, ?_⟩
        rw [show σ.slotsPath t2 = b'.map Prod.snd from hb'.symm]
        simp

/-- The window whose measure a listed place is, and its slots. -/
theorem room_window (laws : StateLaws σ) {c : ChangedPlace} {projected : Bool} {ty : σ.Ty} {s : Tagged}
    (room : FromEach σ (TagRooms σ c) c projected ty s) : ∃ T w tw b, TagSteps σ projected ty T w tw ∧
      (projected && w.isEmpty) = false ∧ (σ.element tw).isSome = true ∧ b.map Prod.snd = σ.slotsPath tw ∧
        b ≠ [] ∧ s = w ++ b := by
  obtain ⟨T, s1, t, r, steps, own, rfl, _⟩ := fromEach_site room
  cases own with
  | @room s b t' m w q hw hr own he hm hb =>
    refine ⟨_, _, t', b, steps.append own, by rw [empty_append, ← Bool.and_assoc]; exact hr, he, hb, fun h1 => ?_,
      (List.append_assoc _ _ _).symm⟩
    rw [h1] at hb
    obtain ⟨el, he⟩ := Option.isSome_iff_exists.1 he
    have apart := laws.slots_beside t' el w (some m) 0 he q (List.mem_append_left _ (by
      show _ ∈ (σ.measurePath t' w m).toList
      rw [hm]
      exact List.mem_cons_self))
    rw [← hb] at apart
    simp [pathsApart] at apart

/-- So none is where a window's measure is listed. -/
theorem room_no_part (laws : StateLaws σ) {c d : ChangedPlace} (hd : d.everyValue = false) {projected : Bool}
    {ty : σ.Ty} {s : Tagged} {e : Option Nat × Nat} (room : FromEach σ (TagRooms σ c) c projected ty s)
    (part : FromEach σ (TagNames σ d) d projected ty (s ++ [e])) : False := by
  obtain ⟨T, w, tw, b, hT, flag, he, hb, _, rfl⟩ := room_window laws room
  exact slot_no_part laws hd hT (StateSetting.wild_some he) (by rw [flag]; exact hb) part

/-- The slot sequence of a window whose measure is listed is no value a path
of the type leads to. -/
theorem room_no_value (laws : StateLaws σ) {c : ChangedPlace} {projected : Bool} {ty t : σ.Ty} {P : SPath} {s : Tagged}
    (room : FromEach σ (TagRooms σ c) c projected ty s) (steps : TagSteps σ projected ty P s t) : False := by
  obtain ⟨T, w, tw, b, hT, flag, he, hb, ne, rfl⟩ := room_window laws room
  have pos := List.length_pos_iff.2 ne
  rcases hT.compare laws steps (r := b) (r' := []) (List.append_nil _).symm with ⟨d, Q, e, h⟩ | ⟨d, Q, e, _⟩
  · obtain rfl := List.append_cancel_left e
    rcases h.passes laws (StateSetting.wild_some he) with ⟨h0, _⟩ | ⟨b', e', s', _, _, h1, hb', _⟩
    · exact ne h0
    · rw [flag] at hb'
      have len' := congrArg List.length (hb'.trans hb.symm)
      have all := congrArg List.length h1
      simp only [List.length_map, List.length_append, List.length_cons] at len' all
      omega
  · have all := congrArg List.length e
    simp only [List.length_append] at all
    omega

end HeaderPlaces
end StateProof
end Kernel
