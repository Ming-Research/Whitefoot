module

public import Whitefoot.StateProof.Header.Written
public import Whitefoot.StateProof.RowPlaces

/-!
# The physical places of an effect on a single referent

An observation of a present part already gives a writable slot.
An absent part, such as the next slot of a window, needs a separate
check. Support observations supply layout data and are never written.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof

variable {σ : StateSetting} {idx : String → Option Int} {ty : σ.Ty} {row : RowRegion} {a : Owned}

/-- Fields, payloads and indices preserve typing. A group also does so for
terminal parts. The mark of a failed group is support and must still be checked. -/
def DirectObservation (support : Bool) : ObservationPath → Prop
  | [] => True
  | .field _ :: rest | .payload _ _ :: rest | .index _ :: rest => DirectObservation support rest
  | .group sel _ :: rest => support = false ∧ (∀ lo hi, sel ≠ .interval lo hi) ∧ DirectObservation support rest
  | _ => False

private theorem slot_typed (laws : StateLaws σ) {b : Owned} {el : σ.Ty}
    (typed : typedHeld σ (.owned b) ty = true) (element : σ.element ty = some el) (k : Nat) :
    ∀ value, b.at? (σ.toRelSetting.slotPath ty k) = some value → typedHeld σ (.owned value) el = true := by
  intro value present
  have valid := laws.slots_typed ty el b value k (Bool.and_eq_true_iff.mp typed).2 element present
  exact Bool.and_eq_true_iff.mpr ⟨inTypeRange_of_typed laws valid, valid⟩

private theorem direct_typed (laws : StateLaws σ) (idx : String → Option Int) :
    ∀ (o : ObservationPath) (base : Path) (ty : σ.Ty) (w : Option Owned),
      ∀ x : ObservedPart, DirectObservation x.support o → (∀ b, w = some b → typedHeld σ (.owned b) ty = true) →
      x ∈ observePath σ idx o base ty w false → x.typed = true ∧ x.backed = true
  | [], base, ty, w, x, _, typed, mem => by
    rw [observe_nil, List.mem_singleton] at mem
    subst x
    cases w with
    | none => exact ⟨rfl, rfl⟩
    | some b => exact ⟨typed b rfl, rfl⟩
  | .field f :: rest, base, ty, w, x, direct, typed, mem => by
    cases field : σ.field ty f with
    | none =>
      rw [observePath] at mem
      simp only [field, List.mem_singleton] at mem
      subst x
      exact ⟨rfl, rfl⟩
    | some pair =>
      obtain ⟨k, el⟩ := pair
      rw [observe_field idx f rest base ty el k w field] at mem
      cases w with
      | none =>
        change x ∈ [absentPart base] at mem
        rw [List.mem_singleton] at mem
        subst x
        exact ⟨rfl, rfl⟩
      | some b =>
        refine direct_typed laws idx rest (base ++ [k]) el (b.at? [k]) x direct ?_ mem
        intro child present
        have walk : walkPath σ idx b ty [.field f] = some ([k], el) := by
          rw [walkPath, field]
          dsimp only
          rw [present]
          rfl
        have valid := laws.parts idx b ty [.field f] [k] el child
          (Bool.and_eq_true_iff.mp (typed b rfl)).2 walk present
        exact Bool.and_eq_true_iff.mpr ⟨inTypeRange_of_typed laws valid, valid⟩
  | .every :: _, _, _, _, _, direct, _, _ => False.elim direct
  | .payload vn f :: rest, base, ty, w, x, direct, typed, mem => by
    cases variants : σ.variants ty with
    | none =>
      rw [observePath] at mem
      simp only [variants, List.mem_singleton] at mem
      subst x
      exact ⟨rfl, rfl⟩
    | some vs =>
      cases field : σ.payloadField ty vn f with
      | none =>
        rw [observePath] at mem
        simp only [variants, field, List.mem_singleton] at mem
        subst x
        exact ⟨rfl, rfl⟩
      | some pair =>
        obtain ⟨k, el⟩ := pair
        rw [observe_payload idx vn f rest base ty el k vs w variants field, List.mem_cons] at mem
        rcases mem with rfl | mem
        · exact ⟨rfl, rfl⟩
        split at mem
        · next tag =>
          refine direct_typed laws idx rest (base ++ [k]) el (w.bind fun b => b.at? [k]) x direct ?_ mem
          intro child present
          obtain ⟨b, found, part⟩ := Option.bind_eq_some_iff.mp present
          have walk : walkPath σ idx b ty [.payload vn f] = some ([k], el) := by
            rw [found] at tag
            change (b.tag?.isSome && indexIn vn vs == b.tag?) = true at tag
            rw [walkPath, variants, field]
            dsimp only
            rw [ite_eq_left tag, part]
            rfl
          have valid := laws.parts idx b ty [.payload vn f] [k] el child
            (Bool.and_eq_true_iff.mp (typed b found)).2 walk part
          exact Bool.and_eq_true_iff.mpr ⟨inTypeRange_of_typed laws valid, valid⟩
        · cases mem
  | .index z :: rest, base, ty, w, x, direct, typed, mem => by
    cases w with
    | none =>
      rw [observe_index_none, List.mem_singleton] at mem
      subst x
      exact ⟨rfl, rfl⟩
    | some b =>
      cases element : σ.element ty with
      | none =>
        rw [observePath] at mem
        simp only [element, List.mem_singleton] at mem
        subst x
        exact ⟨rfl, rfl⟩
      | some el =>
        rw [observe_index idx z rest base ty el b element] at mem
        rcases List.mem_append.mp mem with word | slot
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp word
          exact ⟨rfl, rfl⟩
        cases found : σ.slot ty b z with
        | none =>
          rw [found, List.mem_singleton] at slot
          subst x
          exact ⟨rfl, rfl⟩
        | some k =>
          rw [found] at slot
          rcases List.mem_cons.mp slot with rfl | child
          · exact ⟨rfl, rfl⟩
          exact direct_typed laws idx rest (base ++ σ.toRelSetting.slotPath ty k) el
            (b.at? (σ.toRelSetting.slotPath ty k)) x direct (slot_typed laws (typed b rfl) element k) child
  | .missing :: _, _, _, _, _, direct, _, _ => False.elim direct
  | .measure _ :: _, _, _, _, _, direct, _, _ => False.elim direct
  | .group sel picks :: rest, base, ty, w, x, direct, typed, mem => by
    obtain ⟨terminal, plain, tail⟩ := direct
    cases w with
    | none =>
      rw [Writes.observe_group_none, List.mem_singleton] at mem
      subst x
      cases terminal
    | some b =>
      rw [Writes.observe_group idx sel picks rest base ty b plain] at mem
      rcases List.mem_append.mp mem with word | slots
      · exact (PlacesAgree.supports_words base ty b (.group idx sel) x word).2
      cases found : (σ.rowSlots ty b sel idx).bind (pickRun picks) with
      | none =>
        rw [found, Writes.slotsPart, List.mem_singleton] at slots
        subst x
        cases terminal
      | some ks =>
        rw [found, Writes.slotsPart, List.mem_cons] at slots
        rcases slots with rfl | slots
        · cases terminal
        obtain ⟨k, _, part⟩ := List.mem_flatMap.mp slots
        cases element : σ.element ty with
        | none =>
          rw [stored_none idx rest base ty (some b) false k element, List.mem_singleton] at part
          subst x
          cases terminal
        | some el =>
          rw [stored_whole idx rest base ty el b k element, List.mem_cons] at part
          rcases part with rfl | child
          · cases terminal
          exact direct_typed laws idx rest (base ++ σ.toRelSetting.slotPath ty k) el
            (b.at? (σ.toRelSetting.slotPath ty k)) x tail (slot_typed laws (typed b rfl) element k) child

/-- The checks on an observation before assigning physical places. -/
def PhysicalRow (σ : StateSetting) (row : RowRegion) (idx : String → Option Int)
    (ty : σ.Ty) (a : Owned) : Prop :=
  ∀ x ∈ row.parts σ idx ty (some a) false,
    (¬ DirectObservation x.support (row.region fun t => match t with | .name y => idx y | _ => none) →
      x.typed = true ∧ x.backed = true) ∧
    (x.support = false → a.unmapped x.path = true ∧
      (a.at? x.path = none → (a.setAt x.path none).isSome = true))

theorem takes_part {r : Path} (clear : a.unmapped r = true)
    (empty : a.at? r = none → (a.setAt r none).isSome = true) :
    StateProof.CallWrites.Takes a a r := by
  have room : r ≠ [] → (a.setAt r none).isSome = true := by
    intro ne
    cases found : a.at? r with
    | none => exact empty found
    | some => exact setAt_of_at ne found
  refine ⟨?_, room⟩
  rintro y ⟨tail, rfl⟩ ne
  refine ⟨rfl, ?_⟩
  cases tail with
  | nil => exact absurd (List.append_nil y).symm ne
  | cons i rest =>
    have notMap := unmapped_iff.mp clear y (i :: rest) rfl (List.cons_ne_nil _ _)
    obtain ⟨b, write⟩ := Option.isSome_iff_exists.mp (room (by simp))
    obtain ⟨parent, _, found, _, step⟩ := setAt_above y i rest a b none write
    rw [CallWrites.shapeAt_some, found]
    cases parent with
    | agg => rfl
    | keyed m => exact absurd found (notMap m)
    | _ => cases step

theorem PhysicalRow.places (good : PhysicalRow σ row idx ty a) (laws : StateLaws σ)
    (typed : typedHeld σ (.owned a) ty = true) (q : Place) (ks : List Place) :
    ∃ ps, row.places σ idx ty (.ref q ks) (some a) = some ps ∧
      ∀ z ∈ ps, ∃ tail, z = ⟨q.root, q.path ++ tail⟩ ∧ StateProof.CallWrites.Takes a a tail := by
  have checked : ∀ x ∈ row.parts σ idx ty (some a) false, x.typed = true ∧ x.backed = true := by
    intro x mem
    by_cases direct : DirectObservation x.support (row.region fun t => match t with | .name y => idx y | _ => none)
    · exact direct_typed laws idx _ [] ty (some a) x direct
        (fun _ eq => Option.some.inj eq ▸ typed) mem
    exact (good x mem).1 direct
  obtain ⟨ps, places, _⟩ := RowPlaces.row_placed (σ := σ) (row := row) (idx := idx)
    (ty := ty) (h := .ref q ks) (w := some a) fun x mem =>
      ⟨(checked x mem).1, (checked x mem).2, fun _ => rfl⟩
  refine ⟨ps, places, ?_⟩
  intro z hz
  obtain ⟨x, mem, terminal, atPlace⟩ := HeaderPlaces.places_part places hz
  obtain ⟨clear, empty⟩ := (good x mem).2 terminal
  change some (⟨q.root, q.path ++ x.path⟩ : Place) = some z at atPlace
  exact ⟨x.path, (Option.some.inj atPlace).symm, takes_part clear empty⟩

end Kernel.DescribeProof.Returns
