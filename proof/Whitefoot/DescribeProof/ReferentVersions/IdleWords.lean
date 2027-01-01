module

public import Whitefoot.DescribeProof.ReferentVersions.CutTransfers
public import Whitefoot.DescribeProof.ReferentVersions.Headers
public import Whitefoot.DescribeProof.MeasureCuts
public import Whitefoot.DescribeProof.Returns.ObservationRoute

/-! # A listed measure that nothing above it is written with (#2263)

A row may name only a window's length or capacity. No write of the activation
is typed there, and no entry of the parameter covers the window, so the word
stays what it was at the function's entry. A header that lists the word
replaces it with the same word, and the slots it could lengthen are as many in
both versions.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.HeaderPlaces StateProof.PlacesAgree StateProof.CallWrites RegionReads

variable {σ : StateSetting}

/-- The fields and payloads of a path that leads to a window, with the row steps
that select the word of one of its measures. -/
inductive MeasureRoute (σ : StateSetting) (m : String) : σ.Ty → SPath → List RowStep → Nat → σ.Ty → Prop
  | here {t i} : (∀ a path, σ.measurePath t a m = some path → path = [i]) → WordsBesideSlots σ t →
      MeasureRoute σ m t [] [] i t
  | field {ty el t f k P lead i} : σ.field ty f = some (k, el) → MeasureRoute σ m el P lead i t →
      MeasureRoute σ m ty (.field f :: P) (.field k :: lead) i t
  | payload {ty el t vn f vs v k P lead i} : σ.variants ty = some vs → indexIn vn vs = some v →
      σ.payloadField ty vn f = some (k, el) → MeasureRoute σ m el P lead i t →
      MeasureRoute σ m ty (.payload vn f :: P) (.payload v k :: lead) i t

namespace MeasureRoute

variable {m : String} {ty t u : σ.Ty} {P : SPath} {lead : List RowStep} {i : Nat}

theorem static (route : MeasureRoute σ m ty P lead i t) : ∀ x, SStep.index x ∉ P := by
  induction route with
  | here => simp
  | field _ _ ih => simpa using ih
  | payload _ _ _ _ ih => simpa using ih

/-- The path leads to one type by one list of positions. -/
theorem steps (route : MeasureRoute σ m ty P lead i t) : ∀ {projected : Bool} {s : Tagged} {u : σ.Ty},
    TagSteps σ projected ty P s u → u = t ∧ s.map Prod.snd = lead.map RowStep.part := by
  induction route with
  | here =>
    intro _ s u h
    cases h
    exact ⟨rfl, rfl⟩
  | @field ty el t f k P lead i atField _ ih =>
    intro _ s u h
    cases h with
    | field hf rest =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (atField.symm.trans hf))
      obtain ⟨eq, nums⟩ := ih rest
      exact ⟨eq, congrArg (k :: ·) nums⟩
  | @payload ty el t vn f vs v k P lead i _ _ atField _ ih =>
    intro _ s u h
    cases h with
    | payload _ hf _ rest =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (atField.symm.trans hf))
      obtain ⟨eq, nums⟩ := ih rest
      exact ⟨eq, congrArg (k :: ·) nums⟩

theorem word (route : MeasureRoute σ m ty P lead i t) :
    (∀ a path, σ.measurePath t a m = some path → path = [i]) ∧ WordsBesideSlots σ t := by
  induction route with
  | here one beside => exact ⟨one, beside⟩
  | field _ _ ih | payload _ _ _ _ ih => exact ih

theorem beside (route : MeasureRoute σ m ty P lead i t) {a : Owned} (named : σ.measurePath t a m = some [i]) :
    i ≠ Layout.slots := by
  obtain ⟨j, rest, eq, ne, _⟩ := route.word.2 a (.measure m) [i]
    (List.mem_append_left _ (by
      show [i] ∈ (σ.measurePath t a m).toList
      rw [named]
      exact List.mem_singleton_self _))
  cases eq
  exact ne

private theorem held_above {store : Store} {p : Place} {q : Path} (there : (ownedAt store (p.below q)).isSome = true) :
    (ownedAt store p).isSome = true := by
  have same : ownedAt store (p.below q) = (ownedAt store p).bind fun w => w.at? q := ownedAt_suffix store p q
  rw [same] at there
  cases held : ownedAt store p with
  | some => rfl
  | none =>
    rw [held] at there
    cases there

/-- Where a store holds a value at the end of the positions, and the tags on the
way are those of the path, every step of the row is an active one. -/
theorem active (route : MeasureRoute σ m ty P lead i t) : ∀ {projected : Bool} {s : Tagged} {store : Store} {p : Place},
    TagSteps σ projected ty P s t → s = tagsTo (ownedAt store p) (lead.map RowStep.part) →
    (ownedAt store (p.below (lead.map RowStep.part))).isSome = true → ActiveSteps store p lead := by
  induction route with
  | here => exact fun _ _ _ => .stop
  | @field ty el t f k P lead i atField _ ih =>
    intro _ s store p h eq there
    cases h with
    | field hf rest =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (atField.symm.trans hf))
      rw [List.map_cons, RowStep.part] at eq there
      rw [tagsTo_cons] at eq
      rw [← List.singleton_append, ← below_twice] at there
      have tail := (List.cons.inj eq).2
      rw [show ((ownedAt store p).bind fun a => a.at? [k]) = ownedAt store (p.below [k]) from
        (ownedAt_suffix store p [k]).symm] at tail
      refine .field ?_ (ih rest tail there)
      exact held_above (held_above there)
  | @payload ty el t vn f vs v k P lead i variants_ index atField _ ih =>
    intro _ s store p h eq there
    cases h with
    | payload hv hf hn rest =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (atField.symm.trans hf))
      cases Option.some.inj (variants_.symm.trans hv)
      cases Option.some.inj (index.symm.trans hn)
      rw [List.map_cons, RowStep.part] at eq there
      rw [tagsTo_cons] at eq
      rw [← List.singleton_append, ← below_twice] at there
      obtain ⟨head, tail⟩ := List.cons.inj eq
      rw [show ((ownedAt store p).bind fun a => a.at? [k]) = ownedAt store (p.below [k]) from
        (ownedAt_suffix store p [k]).symm] at tail
      exact .payload (Prod.mk.inj head).1.symm (ih rest tail there)

end MeasureRoute

/-- The entry of the row for a listed measure, where no other write entry of the
parameter is at or above its window. -/
structure Isolated (σ : StateSetting) (row : List RowEntry) (d : FormalReads) (ty : σ.Ty) (c : ChangedPlace)
    (m : String) (e : RowEntry) (lead : List RowStep) (i : Nat) (t : σ.Ty) : Prop where
  mem : e ∈ row
  cat : e.cat = .writes
  param : e.path.param = d.parameter
  above : c.above = none
  word : c.word = some m
  steps : e.path.steps = lead ++ [.measure i]
  route : MeasureRoute σ m ty c.path lead i t
  alone : ∀ f ∈ row, f.cat = .writes → f.path.param = d.parameter → f.path.below <+: e.path.below →
    f.path.below = e.path.below

/-- What the two versions hold at the window: one word, and equally many slots. -/
structure IdleAt (σ : StateSetting) (m : String) (o x : Owned) (q : Path) (i : Nat) (t : σ.Ty) : Prop where
  same : ∀ w, σ.measurePath t w m = some [i] → o.at? (q ++ [i]) = x.at? (q ++ [i])
  slots : (σ.element t).isSome = true → ∀ hp g ps hp' g' qs, o.at? (q ++ σ.slotsPath t) = some (.agg hp g ps) →
    x.at? (q ++ σ.slotsPath t) = some (.agg hp' g' qs) → ps.length = qs.length

/-- A listed measure without effect. Nothing is asked where the first version
holds another variant on the way, since the place then names no part of it. -/
def IdleWord (σ : StateSetting) (row : List RowEntry) (d : FormalReads) (ty : σ.Ty) (c : ChangedPlace) (o x : Owned) :
    Prop :=
  ∃ m e lead i t, Isolated σ row d ty c m e lead i t ∧
    (TagSteps σ false ty c.path (tagsTo (some o) (lead.map RowStep.part)) t →
      IdleAt σ m o x (lead.map RowStep.part) i t)

section Isolated

variable {row : List RowEntry} {d : FormalReads} {ty t : σ.Ty} {c : ChangedPlace} {m : String} {e : RowEntry}
  {lead : List RowStep} {i : Nat} {o x : Owned} {s : Tagged}

theorem Isolated.below (I : Isolated σ row d ty c m e lead i t) : e.path.below = lead.map RowStep.part ++ [i] := by
  simp [RowPath.below, I.steps, RowStep.part]

theorem Isolated.names (I : Isolated σ row d ty c m e lead i t)
    (named : FromEach σ (TagNames σ c) c false ty s) : ∃ s0 b, s = s0 ++ b ∧ TagSteps σ false ty c.path s0 t ∧
      s0.map Prod.snd = lead.map RowStep.part ∧ b.map Prod.snd = [i] ∧ ∃ w, σ.measurePath t w m = some [i] := by
  unfold FromEach at named
  rw [I.above] at named
  dsimp only at named
  cases named with
  | part none_ => rw [I.word] at none_; cases none_
  | slots none_ => rw [I.word] at none_; cases none_
  | @word s0 b u m' w word _ steps path =>
    cases Option.some.inj (I.word.symm.trans word)
    obtain ⟨rfl, nums⟩ := I.route.steps steps
    have one := I.route.word.1 _ _ path
    exact ⟨s0, b, rfl, steps, nums, one, w, by rw [path, one]⟩

theorem Isolated.rooms (I : Isolated σ row d ty c m e lead i t)
    (named : FromEach σ (TagRooms σ c) c false ty s) : ∃ s0 b, s = s0 ++ b ∧ TagSteps σ false ty c.path s0 t ∧
      s0.map Prod.snd = lead.map RowStep.part ∧ (σ.element t).isSome = true ∧
      b.map Prod.snd = σ.slotsPath t := by
  unfold FromEach at named
  rw [I.above] at named
  dsimp only at named
  cases named with
  | @room s0 b u m' w q word _ steps element _ slots =>
    obtain ⟨rfl, nums⟩ := I.route.steps steps
    exact ⟨s0, b, rfl, steps, nums, element, slots⟩

/-- The first steps to a path are the steps to its first positions. -/
theorem tags_front {w : Option Owned} {p : Path} {s1 s2 : Tagged} (eq : tagsTo w p = s1 ++ s2) :
    s1.map Prod.snd <+: p ∧ tagsTo w (s1.map Prod.snd) = s1 := by
  have nums := congrArg (List.map Prod.snd) eq
  rw [tagsTo_numbers, List.map_append] at nums
  refine ⟨⟨_, nums.symm⟩, ?_⟩
  have split := tagsTo_append (s1.map Prod.snd) w (s2.map Prod.snd)
  rw [← nums, eq] at split
  have len : s1.length = (tagsTo w (s1.map Prod.snd)).length := by
    have a := congrArg List.length (tagsTo_numbers (s1.map Prod.snd) w)
    simpa using a.symm
  exact (List.append_inj split len).1.symm

/-- Below a listed idle word the versions agree. -/
theorem Isolated.word_same (I : Isolated σ row d ty c m e lead i t)
    (idle : TagSteps σ false ty c.path (tagsTo (some o) (lead.map RowStep.part)) t →
      IdleAt σ m o x (lead.map RowStep.part) i t)
    {p : Path} {s1 s2 : Tagged} (eq : tagsTo (some o) p = s1 ++ s2)
    (named : FromEach σ (TagNames σ c) c false ty s1) :
    e.path.below <+: p ∧ o.at? e.path.below = x.at? e.path.below := by
  obtain ⟨s0, b, rfl, steps, front, last, w, path⟩ := I.names named
  rw [List.append_assoc] at eq
  have start := (tags_front eq).2
  rw [front] at start
  rw [← List.append_assoc] at eq
  have pre := (tags_front eq).1
  rw [List.map_append, front, last] at pre
  rw [I.below]
  exact ⟨pre, (idle (by rw [start]; exact steps)).same w path⟩

/-- At the slots of its window the versions hold equally many. -/
theorem Isolated.room_same (I : Isolated σ row d ty c m e lead i t)
    (idle : TagSteps σ false ty c.path (tagsTo (some o) (lead.map RowStep.part)) t →
      IdleAt σ m o x (lead.map RowStep.part) i t)
    {p : Path} (named : FromEach σ (TagRooms σ c) c false ty (tagsTo (some o) p)) :
    ∀ hp g ps hp' g' qs, o.at? p = some (.agg hp g ps) → x.at? p = some (.agg hp' g' qs) →
      ps.length = qs.length := by
  obtain ⟨s0, b, eq, steps, front, element, slots⟩ := I.rooms named
  have start := (tags_front eq).2
  rw [front] at start
  have nums := congrArg (List.map Prod.snd) eq
  rw [tagsTo_numbers, List.map_append, front, slots] at nums
  rw [nums]
  exact (idle (by rw [start]; exact steps)).slots element

end Isolated

/-- Where the slot sequences of both sources are equally long, their overlay has
the shape of the first. -/
theorem room_shape {N R : PlaceSet} {o x m : Owned} {p : Path} (closed : ∀ r s, N r → N (r ++ s))
    (laid : DiffersAt N R o m) (mix : Mix o x m)
    (lens : ∀ hp g ps hp' g' qs, o.at? p = some (.agg hp g ps) → x.at? p = some (.agg hp' g' qs) →
      ps.length = qs.length)
    (off : ¬ N (tagsTo (some o) p)) :
    shapeAt (some o) p = shapeAt (some m) p := by
  have no : ¬ placesBelow N (tagsTo (some o) p) [] := by simpa [placesBelow] using off
  have here := laid.at_ closed p
  unfold SlotDiffers at here
  rcases here.resolve_left no with ⟨a, b⟩ | ⟨u, v, a, b, sub⟩
  · rw [shapeAt_some, shapeAt_some, a, b]
  cases sub with
  | named here => exact absurd here no
  | same => rw [shapeAt_some, shapeAt_some, a, b]
  | keyed _ _ _ => rw [shapeAt_some, shapeAt_some, a, b] <;> rfl
  | @parts _ _ hp g ps qs growth _ _ =>
    have len : ps.length = qs.length := by
      rcases growth with h | _
      · exact h
      have made := mix.at p
      rw [a, b] at made
      rcases made with e | e | ⟨u, v, w, hu, hv, hw, h⟩
      · cases e
        rfl
      · exact lens _ _ _ _ _ _ a e.symm
      · cases hu
        cases hw
        cases h with
        | left => rfl
        | right => exact lens _ _ _ _ _ _ a hv
        | parts _ _ _ head =>
          rcases head with h | h
          · cases h with
            | agg _ _ _ _ _ h => exact h
          · cases h with
            | agg _ _ _ _ _ h => exact (lens _ _ _ _ _ _ a hv).trans h
    rw [shapeAt_some, shapeAt_some, a, b]
    simp [Owned.shape, len]

end Kernel.ReferentVersions
