module

public import Whitefoot.DescribeProof.LedAlike
public import Whitefoot.StateProof.Header.NamedPlaces

/-!
# The tags on the way to a place (part L8, #2272)

The version of a parameter's referent may differ from the store in what the contract
does not name. A run formed below the parameter asks that the two agree in the tags
above each element (`tagsAlike`). Two values of one type in which one path leads to one
place do:

- a value with a field has the tag 0, and so has a value with elements and the storage of
  its slots (`StateLaws.plain_tags`);
- a payload step reaches its part only in the variant it names.
-/

@[expose] public section


namespace Kernel

namespace LedAlike

open StateProof StateProof.Writes StateProof.NamedPlaces

variable {σ : StateSetting}

/-- The tags above a place are those above a part on the way and those from it on. -/
theorem tags_append {a b : Option Owned} {p q : Path} (above : TagsKept a b p)
    (below : TagsKept (a.bind fun x => x.at? p) (b.bind fun x => x.at? p) q) : TagsKept a b (p ++ q) := by
  intro r i s eq
  rcases List.append_eq_append_iff.1 eq with ⟨m, rfl, rfl⟩ | ⟨m, rfl, eq'⟩
  · have same := below m i s rfl
    rw [← HeaderPlaces.bind_at_append, ← HeaderPlaces.bind_at_append] at same
    exact same
  · cases m with
    | nil =>
      have same := below [] i s eq'.symm
      rw [← HeaderPlaces.bind_at_append, ← HeaderPlaces.bind_at_append, List.append_nil, List.append_nil] at same
      exact same
    | cons j m =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq'
      exact above r i m rfl

/-- The tags above a part one step below two values are the values' own. -/
theorem tags_one {x y : Owned} {i : Nat} (same : y.tag? = x.tag?) : TagsKept (some x) (some y) [i] := by
  intro r j s eq
  cases r with
  | nil =>
    show (y.at? []).bind Owned.tag? = (x.at? []).bind Owned.tag?
    simpa [Owned.at?] using same
  | cons k r =>
    have more := (List.cons.inj eq).2
    cases r <;> cases more

/-- The tags above a slot agree in any two values of a type with elements. -/
theorem slot_tags (laws : StateLaws σ) {ty el : σ.Ty} {x y : Owned} (typedX : σ.typed x ty = true)
    (typedY : σ.typed y ty = true) (element : σ.element ty = some el) (k : Nat) :
    TagsKept (some x) (some y) (σ.toRelSetting.slotPath ty k) := by
  intro r i s eq
  exact ((laws.plain_tags ty el y typedY).2 element k r i s eq).trans
    ((laws.plain_tags ty el x typedX).2 element k r i s eq).symm

private theorem payload_step {vn f : String} {ty ex ey : σ.Ty} {x y : Owned} {px py : Path}
    (partX : ObservationStep.part σ x ty (.payload vn f) = some (px, ex))
    (partY : ObservationStep.part σ y ty (.payload vn f) = some (py, ey)) :
    px = py ∧ ex = ey ∧ TagsKept (some x) (some y) px := by
  simp only [ObservationStep.part] at partX partY
  cases vs : σ.variants ty with
  | none => rw [vs] at partX; cases partX
  | some names =>
    cases found : σ.payloadField ty vn f with
    | none => rw [vs, found] at partX; cases partX
    | some e =>
      obtain ⟨i, t⟩ := e
      rw [vs, found] at partX partY
      dsimp only at partX partY
      split at partX
      · rename_i holdsX
        split at partY
        · rename_i holdsY
          cases partX
          cases partY
          exact ⟨rfl, rfl, tags_one ((eq_of_beq (Bool.and_eq_true_iff.1 holdsY).2).symm.trans
            (eq_of_beq (Bool.and_eq_true_iff.1 holdsX).2))⟩
        · cases partY
      · cases partX

/-- Payload steps check the tag in both walks even when only the
destination is known to hold a value of its type in the store. -/
theorem payload_tags {idx : String → Option Int} : ∀ {path : SPath} {x y : Owned} {ty tx ty' : σ.Ty}
    {q : Path}, path.all SStep.isPayload = true → walkPath σ idx x ty path = some (q, tx) →
      walkPath σ idx y ty path = some (q, ty') → TagsKept (some x) (some y) q
  | [], _, _, _, _, _, _, _, walkX, _ => by
    simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at walkX
    rw [← walkX.1]
    intro r i s eq
    cases r <;> cases eq
  | s :: path, x, y, ty, tx, ty', q, steps, walkX, walkY => by
    simp only [List.all_cons, Bool.and_eq_true] at steps
    obtain ⟨head, tail⟩ := steps
    cases s with
    | field | index => cases head
    | payload vn f =>
      obtain ⟨o, px, ex, stepX, partX, restX⟩ := walk_uncons walkX
      obtain ⟨o', py, ey, stepY, partY, restY⟩ := walk_uncons walkY
      change some (ObservationStep.payload vn f) = some o at stepX
      change some (ObservationStep.payload vn f) = some o' at stepY
      cases Option.some.inj stepX
      cases Option.some.inj stepY
      obtain ⟨rfl, rfl, first⟩ := payload_step partX partY
      rcases restX with ⟨c, r, here, nextX, rfl⟩ | ⟨_, eq, _⟩
      · rcases restY with ⟨d, r', there, nextY, same⟩ | ⟨_, same, _⟩
        · cases List.append_cancel_left same
          refine tags_append first ?_
          rw [Option.bind_some, Option.bind_some, here, there]
          exact payload_tags tail nextX nextY
        · rw [same]
          exact first
      · rw [eq]
        exact first

/-- One step that goes on to one place in two values of a type takes one part of both,
under the same tags. -/
theorem step_tags (laws : StateLaws σ) {o : ObservationStep} {ty ex ey : σ.Ty} {x y : Owned} {px py rx ry : Path}
    (typedX : σ.typed x ty = true) (typedY : σ.typed y ty = true) (partX : o.part σ x ty = some (px, ex))
    (partY : o.part σ y ty = some (py, ey)) (one : px ++ rx = py ++ ry) :
    px = py ∧ ex = ey ∧ TagsKept (some x) (some y) px := by
  cases o with
  | field f =>
    cases partX.symm.trans partY
    simp only [ObservationStep.part] at partX
    obtain ⟨⟨i, t⟩, found, is_⟩ := Option.map_eq_some_iff.1 partX
    cases is_
    exact ⟨rfl, rfl, tags_one (((laws.plain_tags ty t y typedY).1 ⟨f, i, found⟩).trans
      ((laws.plain_tags ty t x typedX).1 ⟨f, i, found⟩).symm)⟩
  | payload vn f => exact payload_step partX partY
  | index z =>
    simp only [ObservationStep.part] at partX partY
    cases element : σ.element ty with
    | none => rw [element] at partX; cases partX
    | some el =>
      rw [element] at partX partY
      cases slotX : σ.slot ty x z with
      | none => rw [slotX] at partX; cases partX
      | some k =>
        cases slotY : σ.slot ty y z with
        | none => rw [slotY] at partY; cases partY
        | some j =>
          rw [slotX] at partX
          rw [slotY] at partY
          cases partX
          cases partY
          unfold RelSetting.slotPath at one
          rw [List.append_assoc, List.append_assoc] at one
          cases (List.cons.inj (List.append_cancel_left one)).1
          exact ⟨rfl, rfl, slot_tags laws typedX typedY element k⟩
  | every => cases partX
  | group _ => cases partX
  | measure _ => cases partX
  | missing => cases partX

/-- A path that leads to one place in two values of a type goes through the same tags. -/
theorem walk_tags (laws : StateLaws σ) {idx : String → Option Int} : ∀ {path : SPath} {x y : Owned} {ty tx ty' : σ.Ty}
    {q : Path}, σ.typed x ty = true → σ.typed y ty = true → walkPath σ idx x ty path = some (q, tx) →
      walkPath σ idx y ty path = some (q, ty') → TagsKept (some x) (some y) q
  | [], _, _, _, _, _, _, _, _, walkX, _ => by
    simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at walkX
    rw [← walkX.1]
    intro r i s eq
    cases r <;> cases eq
  | s :: path, x, y, ty, tx, ty', q, typedX, typedY, walkX, walkY => by
    obtain ⟨o, px, ex, stepX, partX, restX⟩ := walk_uncons walkX
    obtain ⟨o', py, ey, stepY, partY, restY⟩ := walk_uncons walkY
    cases stepX.symm.trans stepY
    have splitX : ∃ rx, q = px ++ rx := by
      rcases restX with ⟨_, r, _, _, eq⟩ | ⟨_, eq, _⟩
      · exact ⟨r, eq⟩
      · exact ⟨[], by rw [eq, List.append_nil]⟩
    have splitY : ∃ ry, q = py ++ ry := by
      rcases restY with ⟨_, r, _, _, eq⟩ | ⟨_, eq, _⟩
      · exact ⟨r, eq⟩
      · exact ⟨[], by rw [eq, List.append_nil]⟩
    obtain ⟨rx, eqX⟩ := splitX
    obtain ⟨ry, eqY⟩ := splitY
    obtain ⟨rfl, rfl, first⟩ := step_tags laws typedX typedY partX partY (eqX.symm.trans eqY)
    obtain ⟨c, hereX⟩ := Option.isSome_iff_exists.1 (laws.part_present ty ex x o px typedX partX)
    obtain ⟨d, hereY⟩ := Option.isSome_iff_exists.1 (laws.part_present ty ex y o px typedY partY)
    have fitsX : σ.typed c ex = true := ObligationProblem.part_typed laws typedX partX hereX
    have fitsY : σ.typed d ex = true := ObligationProblem.part_typed laws typedY partY hereY
    rcases restX with ⟨c', r, here, tailX, rfl⟩ | ⟨_, eq, _⟩
    · cases hereX.symm.trans here
      rcases restY with ⟨d', r', here', tailY, same⟩ | ⟨_, same, _⟩
      · cases hereY.symm.trans here'
        cases List.append_cancel_left same
        refine tags_append first ?_
        rw [Option.bind_some, Option.bind_some, hereX, hereY]
        exact walk_tags laws fitsX fitsY tailX tailY
      · rw [same]
        exact first
    · rw [eq]
      exact first

/-- The store can supply either the enclosing type or the type of
the selected part when the walk itself checks all intervening tags. -/
theorem selected_tags (laws : StateLaws σ) {idx : String → Option Int} {path : SPath}
    {x y u : Owned} {ty t : σ.Ty} {q : Path}
    (stored : σ.typed x ty = true ∨ (path.all SStep.isPayload = true ∧ σ.typed u t = true))
    (version : σ.typed y ty = true) (walkX : walkPath σ idx x ty path = some (q, t))
    (walkY : walkPath σ idx y ty path = some (q, t)) (part : x.at? q = some u) :
    σ.typed u t = true ∧ TagsKept (some x) (some y) q := by
  rcases stored with typed | ⟨steps, typed⟩
  · obtain ⟨_, here, good⟩ := walk_present laws typed walkX
    cases Option.some.inj (part.symm.trans here)
    exact ⟨good, walk_tags laws typed version walkX walkY⟩
  · exact ⟨typed, payload_tags steps walkX walkY⟩

end LedAlike

end Kernel
