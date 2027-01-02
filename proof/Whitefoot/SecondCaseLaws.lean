module

public import Whitefoot.ChapterSettingProof.Layout
public import Whitefoot.ChapterSettingProof.TableRows
public import Whitefoot.StatePlacesProof
public import Whitefoot.StateProof.Bounds.Lin
public import Whitefoot.StateReadingProof
public import Whitefoot.WholeCaseSettings

/-!
# The second program's setting meets the laws of types and storage

`secondCaseStateSetting` has integers, truth values, `unit`, an exit status and
arrays of them, and the plain sequence a range of an array projects. `laws`
collects what `StateLaws` asks of it, so that the lemmas of the state's chapter
that take the laws of a setting speak of this program too. The setting has no
field, no payload field, no word of a layout and no row that is a function's
record, so the laws about them hold of nothing.
-/

@[expose] public section


namespace Kernel
namespace SecondCaseLaws

/-! ## Which types have elements -/

theorem element_eq (ty : MT) : secondCaseStateSetting.element ty =
    (match runOf? ty with
      | some e => some (MT.owned e)
      | none => (arrayOf? ty).map fun (e, _) => MT.owned e) := rfl

/-- A type with elements is an array's or a projection's, of an element type that
is no projection's. -/
theorem element_spec {ty el : MT} (h : secondCaseStateSetting.element ty = some el) :
    ∃ e, el = .owned e ∧ isRunTy e = false ∧
      (runOf? ty = some e ∨ (runOf? ty = none ∧ ∃ n, arrayOf? ty = some (e, n))) := by
  rw [element_eq] at h
  cases hr : runOf? ty with
  | some e =>
    rw [hr] at h
    obtain ⟨_, _, plain⟩ := runOf?_spec hr
    exact ⟨e, (Option.some.inj h).symm, plain, .inl rfl⟩
  | none =>
    rw [hr] at h
    cases ha : arrayOf? ty with
    | none =>
      rw [ha] at h
      cases h
    | some x =>
      obtain ⟨e, n⟩ := x
      rw [ha] at h
      exact ⟨e, (Option.some.inj h).symm, (arrayOf?_spec ha).1, .inr ⟨rfl, n, rfl⟩⟩

theorem run_of_not {e : Ty} (h : isRunTy e = false) : runOf? (.owned e) = none := by
  cases e <;> first
    | rfl
    | cases h

/-- A value the scalar types' judgment accepts is of a type with no elements. -/
theorem scalar_plain {w : Owned} {ty : MT} (h : mtTyped w ty = true) : runOf? ty = none ∧ arrayOf? ty = none := by
  unfold mtTyped at h
  split at h
  · exact ⟨rfl, rfl⟩
  · rw [Bool.and_eq_true] at h
    rw [(Ty.beq_iff _ _).1 h.1]
    exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, by simp [arrayOf?]⟩
  · rw [(Ty.beq_iff _ _).1 h]
    exact ⟨rfl, rfl⟩
  · cases h

theorem scalar_element {w : Owned} {ty : MT} (h : mtTyped w ty = true) : secondCaseStateSetting.element ty = none := by
  rw [element_eq, (scalar_plain h).1, (scalar_plain h).2]
  rfl

theorem scalar_typed {w : Owned} {ty : MT} (h : mtTyped w ty = true) : secondCaseTyped w ty = true := by
  unfold secondCaseTyped
  rw [(scalar_plain h).2]
  exact h

/-! ## The storage of an array -/

theorem arraySlots_spec {w : Owned} {ps : Parts} (h : w.arraySlots = some ps) : w = .arrayParts ps.length ps := by
  unfold Owned.arraySlots at h
  split at h
  · dsimp only at h
    split at h
    · rename_i words
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at words
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := words
      rfl
    · cases h
  · cases h

theorem arraySlots_of (ps : Parts) : (Owned.arrayParts ps.length ps).arraySlots = some ps := by
  simp [Owned.arrayParts, Owned.arraySlots]

/-- A value of a type with elements is an array's storage, of as many elements as
the type says. -/
theorem typed_array {w : Owned} {ty el : MT} (h : secondCaseTyped w ty = true)
    (he : secondCaseStateSetting.element ty = some el) :
    ∃ e ps, el = .owned e ∧ runOf? ty = none ∧ arrayOf? ty = some (e, ps.length) ∧
      w = .arrayParts ps.length ps ∧ partsTyped e ps.toList = true := by
  unfold secondCaseTyped at h
  split at h
  · rename_i e n ha
    obtain ⟨ps, hs, fits⟩ := (Option.any_eq_true _ _).1 h
    simp only [Bool.and_eq_true, beq_iff_eq] at fits
    obtain ⟨rfl, typed⟩ := fits
    have no := runOf?_array ha
    rw [element_eq, no, ha] at he
    exact ⟨e, ps, (Option.some.inj he).symm, no, ha, arraySlots_spec hs, typed⟩
  · rw [scalar_element h] at he
    cases he

theorem array_typed {ty : MT} {e : Ty} {n : Nat} {ps : Parts} (ha : arrayOf? ty = some (e, n)) (count : ps.length = n)
    (typed : partsTyped e ps.toList = true) : secondCaseTyped (.arrayParts n ps) ty = true := by
  subst count
  unfold secondCaseTyped
  rw [ha]
  show ((Owned.arrayParts ps.length ps).arraySlots.any fun qs => qs.length == ps.length && partsTyped e qs.toList) = true
  rw [arraySlots_of]
  show (ps.length == ps.length && partsTyped e ps.toList) = true
  rw [typed]
  simp

theorem partsTyped_get {e : Ty} : ∀ (ps : Parts) (k : Nat), partsTyped e ps.toList = true → k < ps.length →
    ∃ c, ps.get? k = some (some c) ∧ mtTyped c (.owned e) = true
  | .nil, _, _, lt => by simp [Parts.length] at lt
  | .vacant _, _, h, _ => by cases h
  | .full v r, 0, h, _ => ⟨v, rfl, (Bool.and_eq_true_iff.1 h).1⟩
  | .full v r, k + 1, h, lt => by
    have lt' : k < r.length := by
      simp only [Parts.length] at lt
      omega
    exact partsTyped_get r k (Bool.and_eq_true_iff.1 h).2 lt'

theorem partsTyped_set {e : Ty} {c : Owned} (hc : mtTyped c (.owned e) = true) : ∀ (ps ps' : Parts) (k : Nat),
    partsTyped e ps.toList = true → ps.set? k (some c) = some ps' → partsTyped e ps'.toList = true
  | .nil, _, _, _, h => by simp [Parts.set?] at h
  | .vacant _, _, _, h, _ => by cases h
  | .full v r, _, 0, h, eq => by
    simp only [Parts.set?, Option.some.injEq] at eq
    subst eq
    exact Bool.and_eq_true_iff.2 ⟨hc, (Bool.and_eq_true_iff.1 h).2⟩
  | .full v r, _, k + 1, h, eq => by
    simp only [Parts.set?] at eq
    obtain ⟨r', hr, rfl⟩ := Option.map_eq_some_iff.1 eq
    exact Bool.and_eq_true_iff.2
      ⟨(Bool.and_eq_true_iff.1 h).1, partsTyped_set hc r r' k (Bool.and_eq_true_iff.1 h).2 hr⟩

theorem array_at (n : Nat) (ps : Parts) (k : Nat) : (Owned.arrayParts n ps).at? [Layout.slots, k] =
    (ps.get? k).join := by
  simp only [Owned.arrayParts, Layout.slots, Owned.at?, Parts.get?]
  rcases ps.get? k with _ | _ | w <;> simp

theorem array_set {n k : Nat} {ps : Parts} {c w : Owned}
    (h : (Owned.arrayParts n ps).setAt [Layout.slots, k] (some c) = some w) :
    ∃ ps', ps.set? k (some c) = some ps' ∧ w = .arrayParts n ps' := by
  cases hs : ps.set? k (some c) with
  | none => simp [Owned.arrayParts, Layout.slots, Owned.setAt, Parts.get?, hs] at h
  | some ps' =>
    refine ⟨ps', rfl, ?_⟩
    simp [Owned.arrayParts, Layout.slots, Owned.setAt, Parts.get?, Parts.set?, hs] at h
    exact h.symm

theorem slotPath_array {ty : MT} (h : runOf? ty = none) (k : Nat) :
    secondCaseStateSetting.toRelSetting.slotPath ty k = [Layout.slots, k] := by
  show (if (runOf? ty).isSome then [] else [Layout.slots]) ++ [k] = _
  rw [h]
  rfl

theorem slotPath_run {ty : MT} {e : Ty} (h : runOf? ty = some e) (k : Nat) :
    secondCaseStateSetting.toRelSetting.slotPath ty k = [k] := by
  show (if (runOf? ty).isSome then [] else [Layout.slots]) ++ [k] = _
  rw [h]
  rfl

theorem slot_eq (ty : MT) (w : Owned) (z : Int) : secondCaseStateSetting.slot ty w z =
    (lengthOf? ty w).bind fun n => if 0 ≤ z ∧ z.toNat < n then some z.toNat else none := rfl

theorem slot_spec {ty : MT} {w : Owned} {z : Int} {k : Nat} (h : secondCaseStateSetting.slot ty w z = some k) :
    ∃ n, lengthOf? ty w = some n ∧ 0 ≤ z ∧ z.toNat < n ∧ k = z.toNat := by
  rw [slot_eq] at h
  obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · rename_i within
    exact ⟨n, hn, within.1, within.2, (Option.some.inj h).symm⟩
  · cases h

theorem slot_same {ty : MT} {a b : Owned} (count : a.partCount = b.partCount) (z : Int) :
    secondCaseStateSetting.slot ty a z = secondCaseStateSetting.slot ty b z := by
  rw [slot_eq, slot_eq, lengthOf?_eq count]

theorem length_array {ty : MT} {e : Ty} {n : Nat} (no : runOf? ty = none) (ha : arrayOf? ty = some (e, n)) (w : Owned) :
    lengthOf? ty w = some n := by
  simp [lengthOf?, no, ha]

theorem length_some {ty el : MT} (h : secondCaseStateSetting.element ty = some el) (w : Owned) :
    ∃ n, lengthOf? ty w = some n := by
  obtain ⟨e, _, _, run | ⟨no, n, ha⟩⟩ := element_spec h
  · exact ⟨w.partCount, by simp [lengthOf?, run]⟩
  · exact ⟨n, length_array no ha w⟩

theorem measure_len (ty : MT) (w : Owned) : secondCaseStateSetting.measure ty "len" w =
    (lengthOf? ty w).map Int.ofNat := rfl

theorem measure_spec {ty : MT} {m : String} {w : Owned} {z : Int} (h : secondCaseStateSetting.measure ty m w = some z) :
    m = "len" ∧ ∃ n, lengthOf? ty w = some n ∧ z = Int.ofNat n := by
  have h' : (if m == "len" then (lengthOf? ty w).map Int.ofNat else none) = some z := h
  split at h'
  · rename_i eq
    obtain ⟨n, hn, e⟩ := Option.map_eq_some_iff.1 h'
    exact ⟨by simpa using eq, n, hn, e.symm⟩
  · cases h'

theorem layoutPaths_nil (ty : MT) (a : Owned) (q : LayoutQuery) : layoutPaths secondCaseStateSetting ty a q = [] := rfl

/-! ## The theory step -/

theorem theory_sound (fs : List Rel) (f : RelFrame secondCaseStateSetting.toRelSetting)
    (read : ConstantsRead secondCaseStateSetting.toRelSetting f)
    (h : secondCaseStateSetting.theoryContra fs = true) :
        ¬ ∀ r ∈ fs, evalRel secondCaseStateSetting.toRelSetting f r = some true :=
  (theoryFieldsSound secondCaseStateSetting rfl rfl).1 fs f read h

theorem theory_sup : TheorySup secondCaseStateSetting := (theoryFieldsSound secondCaseStateSetting rfl rfl).2.1

theorem sup_holds (fs : List Rel) (F : Term) (c : Int) (f : RelFrame secondCaseStateSetting.toRelSetting)
    (read : ConstantsRead secondCaseStateSetting.toRelSetting f) (h : secondCaseStateSetting.theorySup fs F = some c)
    (all : ∀ r ∈ fs, evalRel secondCaseStateSetting.toRelSetting f r = some true) :
    evalRel secondCaseStateSetting.toRelSetting f (.cmp .le F (.lit 128 true c)) = some true :=
  (theoryFieldsSound secondCaseStateSetting rfl rfl).2.2 fs F c f read h all

/-! ## Types and their values -/

theorem truth_variants : secondCaseStateSetting.variants secondCaseStateSetting.truth =
    some ["False", "True"] := by decide +kernel

theorem variants_spec {ty : MT} {vs : List String} (h : secondCaseStateSetting.variants ty = some vs) :
    ty = .owned Ty.bool ∧ vs = ["False", "True"] := by
  have known := truth_variants
  cases ty with
  | owned t =>
    have h' : (if (t == Ty.bool) = true then (Inventory.of []).variantNames Ty.bool else none) = some vs := h
    split at h'
    · rename_i same
      have eq : t = Ty.bool := (Ty.beq_iff _ _).1 same
      subst eq
      exact ⟨rfl, Option.some.inj (h.symm.trans known)⟩
    · cases h'
  | _ => cases h

theorem ranges (w : Owned) (ty : MT) (lo hi : Int) (typed : secondCaseTyped w ty = true)
    (h : MT.range ty = some (lo, hi)) : ∃ b s z, w = .int b s z ∧ lo ≤ z ∧ z ≤ hi := by
  cases ty with
  | owned t =>
    cases t with
    | int b s =>
      have fits : mtTyped w (.owned (.int b s)) = true := typed
      obtain ⟨z, rfl⟩ := mtTyped_int fits
      have fits' : (b == b && s == s && (match MT.range (MT.owned (.int b s)) with
        | some (lo, hi) => decide (lo ≤ z) && decide (z ≤ hi)
        | none => false)) = true := fits
      rw [h] at fits'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at fits'
      exact ⟨b, s, z, rfl, fits'.2.1, fits'.2.2⟩
    | _ => cases h
  | _ => cases h

/-- A value of the prelude's `Bool` is a tag with no part. -/
theorem bool_value {w : Owned} (h : mtTyped w (.owned Ty.bool) = true) : ∃ t, w = .agg false t .nil ∧ t < 2 := by
  unfold mtTyped at h
  split at h
  · rename_i eq
    cases eq
  · rename_i k t eq
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨k, rfl, by omega⟩
  · rename_i eq
    cases eq
  · rename_i eq
    simp [Ty.bool, Ty.prelude] at eq
  · rename_i t eq
    cases eq
    exact absurd ((Ty.beq_iff _ _).1 h) (by simp [Ty.bool, Ty.prelude, exitStatusTy])
  · cases h

theorem variants (w : Owned) (ty : MT) (vs : List String) (typed : secondCaseTyped w ty = true)
    (h : secondCaseStateSetting.variants ty = some vs) : ∃ hp t ps, w = .agg hp t ps ∧ t < vs.length := by
  obtain ⟨rfl, rfl⟩ := variants_spec h
  obtain ⟨t, rfl, lt⟩ := bool_value typed
  exact ⟨false, t, .nil, rfl, lt⟩

theorem variants_distinct (ty : MT) (vs : List String) (h : secondCaseStateSetting.variants ty = some vs) :
    vs.Nodup := by
  obtain ⟨_, rfl⟩ := variants_spec h
  decide

theorem range_ordered (ty : MT) (lo hi : Int) (h : secondCaseStateSetting.range ty = some (lo, hi)) :
    lo ≤ hi := MT.range_ordered h

/-! ## The parts of a value -/

/-! A walk's own equations, for any setting, so that a setting whose types are
known elsewhere can use them as they are. -/

section Walks

variable {σ : StateSetting} {idx : String → Option Int} {w : Owned} {ty ty' : σ.Ty} {rest : SPath} {q : Path}

theorem walk_nil (h : walkPath σ idx w ty [] = some (q, ty')) : q = [] ∧ ty' = ty := by
  simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem walk_field {f : String} (no : σ.field ty f = none) : walkPath σ idx w ty (.field f :: rest) = none := by
  simp only [walkPath, no]

theorem walk_payload {vn f : String} (no : σ.payloadField ty vn f = none) :
    walkPath σ idx w ty (.payload vn f :: rest) = none := by
  cases h : σ.variants ty <;> simp only [walkPath, no, h]

/-- A walk by a subscript selects a slot of the type's elements, and goes on in
what the slot holds or ends there. -/
theorem walk_index {x : String} (h : walkPath σ idx w ty (.index x :: rest) = some (q, ty')) :
    ∃ el k, σ.element ty = some el ∧
      ((∃ c r, w.at? (σ.toRelSetting.slotPath ty k) = some c ∧ walkPath σ idx c el rest = some (r, ty') ∧
          q = σ.toRelSetting.slotPath ty k ++ r) ∨
        (w.at? (σ.toRelSetting.slotPath ty k) = none ∧ q = σ.toRelSetting.slotPath ty k)) := by
  rw [walkPath] at h
  split at h
  · rename_i el z he _
    split at h
    · rename_i k _
      dsimp only at h
      split at h
      · rename_i c hc
        obtain ⟨⟨r, t⟩, hw, eq⟩ := Option.map_eq_some_iff.1 h
        cases eq
        exact ⟨el, k, he, .inl ⟨c, r, hc, hw, rfl⟩⟩
      · rename_i hc
        split at h
        · cases h
          exact ⟨_, k, he, .inr ⟨hc, rfl⟩⟩
        · cases h
    · cases h
  · cases h

/-- Steps that lead from a type go nowhere or begin with one step of it. -/
theorem leads_cases {tags : Path → Option Nat} (h : TypeLeads σ tags ty q ty') :
    (q = [] ∧ ty' = ty) ∨ ∃ t r mid, q = t ++ r ∧ TypeStep σ (tags []) ty t mid ∧
      TypeLeads σ (fun p => tags (t ++ p)) mid r ty' := by
  cases h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons t r mid _ step rest => exact .inr ⟨t, r, mid, rfl, step, rest⟩

/-- Without fields, payload fields or map entries, a type step selects a slot. -/
theorem step_slot {tag : Option Nat} (noEntry : σ.entry ty = none) (noField : ∀ f, σ.field ty f = none)
    (noPayload : ∀ vn f, σ.payloadField ty vn f = none) (h : TypeStep σ tag ty q ty') :
    ∃ k, σ.element ty = some ty' ∧ q = σ.toRelSetting.slotPath ty k := by
  cases h with
  | field f i _ h => rw [noField] at h; cases h
  | payload vn f _ i _ _ h => rw [noPayload] at h; cases h
  | slot k _ h => exact ⟨k, h, rfl⟩
  | entry _ _ h => rw [noEntry] at h; cases h

end Walks

theorem walk_plain {idx : String → Option Int} {w : Owned} {ty ty' : MT} {path : SPath} {q : Path}
    (no : secondCaseStateSetting.element ty = none) (h : walkPath secondCaseStateSetting idx w ty path = some
        (q, ty')) : q = [] ∧ ty' = ty := by
  cases path with
  | nil => exact walk_nil h
  | cons s rest =>
    exfalso
    cases s with
    | field f => cases (walk_field (σ := secondCaseStateSetting) rfl).symm.trans h
    | payload vn f => cases (walk_payload (σ := secondCaseStateSetting) rfl).symm.trans h
    | index x =>
      obtain ⟨_, _, he, _⟩ := walk_index h
      cases no.symm.trans he

/-- What a slot of an array holds is one of its elements. -/
theorem slot_typed {e : Ty} {n k : Nat} {ps : Parts} {c : Owned} (typed : partsTyped e ps.toList = true)
    (h : (Owned.arrayParts n ps).at? [Layout.slots, k] = some c) : mtTyped c (.owned e) = true := by
  rw [array_at] at h
  cases hg : ps.get? k with
  | none =>
    rw [hg] at h
    cases h
  | some x =>
    obtain ⟨d, hd, fits⟩ := partsTyped_get ps k typed (StateProof.get?_lt ps k x hg)
    rw [hd] at h
    cases h
    exact fits

theorem parts (idx : String → Option Int) (w : Owned) (ty : MT) (path : SPath) (q : Path) (ty' : MT) (w' : Owned)
    (typed : secondCaseTyped w ty = true) (walk : walkPath secondCaseStateSetting idx w ty path = some (q, ty'))
    (at_ : w.at? q = some w') : secondCaseTyped w' ty' = true := by
  cases he : secondCaseStateSetting.element ty with
  | none =>
    obtain ⟨rfl, rfl⟩ := walk_plain he walk
    simp only [Owned.at?, Option.some.injEq] at at_
    subst at_
    exact typed
  | some el =>
    obtain ⟨e, ps, rfl, no, ha, rfl, elems⟩ := typed_array typed he
    cases path with
    | nil =>
      obtain ⟨rfl, rfl⟩ := walk_nil walk
      simp only [Owned.at?, Option.some.injEq] at at_
      subst at_
      exact typed
    | cons s rest =>
      cases s with
      | field f => cases (walk_field (σ := secondCaseStateSetting) rfl).symm.trans walk
      | payload vn f => cases (walk_payload (σ := secondCaseStateSetting) rfl).symm.trans walk
      | index x =>
        obtain ⟨mid, k, hm, ⟨c, r, hc, hw, rfl⟩ | ⟨hc, rfl⟩⟩ := walk_index walk
        · cases he.symm.trans hm
          rw [slotPath_array no] at hc at_
          have fits := slot_typed elems hc
          obtain ⟨rfl, rfl⟩ := walk_plain (scalar_element fits) hw
          rw [List.append_nil, hc] at at_
          cases at_
          exact scalar_typed fits
        · cases hc.symm.trans at_

theorem leads_plain {tags : Path → Option Nat} {ty ty' : MT} {q : Path} (no : secondCaseStateSetting.element ty = none)
    (h : TypeLeads secondCaseStateSetting tags ty q ty') : q = [] ∧ ty' = ty := by
  rcases leads_cases h with plain | ⟨_, _, _, _, step, _⟩
  · exact plain
  · obtain ⟨_, he, _⟩ := step_slot (σ := secondCaseStateSetting) rfl (fun _ => rfl) (fun _ _ => rfl) step
    cases no.symm.trans he

theorem part_replaced (w w' w'' : Owned) (ty ty' : MT) (q : Path) (typed : secondCaseTyped w ty = true)
    (leads : TypeLeads secondCaseStateSetting (tagsIn w) ty q ty') (held : (w.at? q).isSome = true) (typed' :
        secondCaseTyped w' ty' = true)
    (h : w.setAt q (some w') = some w'') : secondCaseTyped w'' ty = true := by
  rcases leads_cases leads with ⟨rfl, _⟩ | ⟨t, r, mid, rfl, step, rest⟩
  · cases w <;> simp [Owned.setAt] at h
  · obtain ⟨k, he, rfl⟩ := step_slot (σ := secondCaseStateSetting) rfl (fun _ => rfl) (fun _ _ => rfl) step
    obtain ⟨e, ps, rfl, no, ha, rfl, elems⟩ := typed_array typed he
    rw [slotPath_array no] at held h
    obtain ⟨c, hc⟩ : ∃ c, (Owned.arrayParts ps.length ps).at? [Layout.slots, k] = some c := by
      rw [rel_at?_append] at held
      cases hc : (Owned.arrayParts ps.length ps).at? [Layout.slots, k] with
      | none =>
        rw [hc] at held
        cases held
      | some c => exact ⟨c, rfl⟩
    have fits := slot_typed elems hc
    obtain ⟨rfl, rfl⟩ := leads_plain (scalar_element fits) rest
    rw [List.append_nil] at h
    obtain ⟨ps', hs, rfl⟩ := array_set h
    have fits' : mtTyped w' (.owned e) = true := by
      have t := typed'
      unfold secondCaseTyped at t
      rw [(scalar_plain fits).2] at t
      exact t
    exact array_typed ha (StateProof.parts_set_length k ps ps' (some w') hs).symm
        (partsTyped_set fits' ps ps' k elems hs)

theorem slots_typed (ty el : MT) (a c : Owned) (k : Nat) (typed : secondCaseTyped a ty = true)
    (he : secondCaseStateSetting.element ty = some el) (h : a.at?
        (secondCaseStateSetting.toRelSetting.slotPath ty k) = some c) : secondCaseTyped c el = true := by
  obtain ⟨e, ps, rfl, no, _, rfl, elems⟩ := typed_array typed he
  rw [slotPath_array no] at h
  exact scalar_typed (slot_typed elems h)

/-! ## The parts a step reaches -/

/-- Only a subscript reaches a part. -/
theorem part_index {ty el : MT} {a : Owned} {s : ObservationStep} {p : Path}
    (h : s.part secondCaseStateSetting a ty = some (p, el)) :
    ∃ z k, s = .index z ∧ secondCaseStateSetting.element ty = some el ∧ secondCaseStateSetting.slot ty a z =
        some k ∧ p = secondCaseStateSetting.toRelSetting.slotPath ty k := by
  cases s with
  | field f => cases h
  | payload vn f =>
    unfold ObservationStep.part at h
    dsimp only at h
    split at h
    · rename_i e
      cases e
    · cases h
  | index z =>
    unfold ObservationStep.part at h
    dsimp only at h
    split at h
    · rename_i u k he hk
      cases h
      exact ⟨z, k, rfl, he, hk, rfl⟩
    · cases h
  | every | group | measure | missing => cases h

theorem parts_apart (ty : MT) {i j : Nat} (ne : i ≠ j) :
    pathsApart (secondCaseStateSetting.toRelSetting.slotPath ty i)
        (secondCaseStateSetting.toRelSetting.slotPath ty j) = true := by
  cases h : runOf? ty with
  | none =>
    rw [slotPath_array h, slotPath_array h, pathsApart_cons]
    exact pathsApart_ne ne _ _
  | some e =>
    rw [slotPath_run h, slotPath_run h]
    exact pathsApart_ne ne _ _

theorem layout_apart (a : Owned) (ty : MT) (s t : ObservationStep) (q : LayoutQuery) :
    layoutApart secondCaseStateSetting a ty s t q = true := by
  unfold layoutApart
  cases hs : s.part secondCaseStateSetting a ty with
  | none => rfl
  | some x =>
    obtain ⟨p, el⟩ := x
    obtain ⟨z, k, rfl, he, _, rfl⟩ := part_index hs
    dsimp only
    rw [layoutPaths_nil]
    simp only [List.all_nil, Bool.or_true, Bool.and_true]
    cases ht : t.part secondCaseStateSetting a ty with
    | none => rfl
    | some y =>
      obtain ⟨p', el'⟩ := y
      obtain ⟨_, k', rfl, he', _, rfl⟩ := part_index ht
      rw [he] at he'
      cases he'
      show ((secondCaseStateSetting.toRelSetting.slotPath ty k == secondCaseStateSetting.toRelSetting.slotPath ty k' && MT.same el el) ||
        pathsApart (secondCaseStateSetting.toRelSetting.slotPath ty k)
            (secondCaseStateSetting.toRelSetting.slotPath ty k')) = true
      by_cases eq : k = k'
      · subst eq
        rw [(MT.same_iff el el).2 rfl]
        simp
      · rw [parts_apart ty eq, Bool.or_true]

theorem parts_distinct (ty : MT) (a : Owned) (s t : ObservationStep) (p : Path) (el el' : MT)
    (hs : s.part secondCaseStateSetting a ty = some (p, el)) (ht : t.part secondCaseStateSetting a ty = some
        (p, el')) : s = t := by
  obtain ⟨z, k, rfl, _, hz, hp⟩ := part_index hs
  obtain ⟨y, j, rfl, _, hy, hq⟩ := part_index ht
  have same : k = j := by
    have eq : secondCaseStateSetting.slotsPath ty ++ [k] = secondCaseStateSetting.slotsPath ty ++ [j] :=
      hp.symm.trans hq
    exact (List.cons.inj (List.append_cancel_left eq)).1
  obtain ⟨_, _, z0, _, ek⟩ := slot_spec hz
  obtain ⟨_, _, y0, _, ej⟩ := slot_spec hy
  have : z = y := by omega
  rw [this]

theorem part_present (ty el : MT) (a : Owned) (s : ObservationStep) (p : Path) (typed : secondCaseTyped a ty = true)
    (h : s.part secondCaseStateSetting a ty = some (p, el)) : (a.at? p).isSome = true := by
  obtain ⟨z, k, rfl, he, hk, rfl⟩ := part_index h
  obtain ⟨e, ps, rfl, no, ha, rfl, elems⟩ := typed_array typed he
  obtain ⟨n, hn, _, lt, rfl⟩ := slot_spec hk
  rw [length_array no ha] at hn
  cases hn
  obtain ⟨c, hc, _⟩ := partsTyped_get ps _ elems lt
  rw [slotPath_array no, array_at, hc]
  rfl

theorem part_inside (ty el : MT) (a : Owned) (s : ObservationStep) (p : Path) (typed : secondCaseTyped a ty = true)
    (h : s.part secondCaseStateSetting a ty = some (p, el)) : a.partAt p = true := by
  obtain ⟨z, k, rfl, he, _, rfl⟩ := part_index h
  obtain ⟨_, ps, _, no, _, rfl, _⟩ := typed_array typed he
  rw [slotPath_array no]
  rfl

/-- An array's storage holds no variant, and neither does the list of its elements. -/
theorem plain_tags (ty el : MT) (a : Owned) (typed : secondCaseTyped a ty = true) :
    ((∃ f i, secondCaseStateSetting.field ty f = some (i, el)) → a.tag? = some 0) ∧
    (secondCaseStateSetting.element ty = some el → ∀ (k : Nat) (r : Path) (i : Nat) (s : Path),
      secondCaseStateSetting.toRelSetting.slotPath ty k = r ++ i :: s → (a.at? r).bind Owned.tag? = some 0) := by
  refine ⟨fun ⟨_, _, field⟩ => (by cases field), fun element k r i s split_ => ?_⟩
  obtain ⟨_, ps, _, plain, _, rfl, _⟩ := typed_array typed element
  rw [slotPath_array plain] at split_
  cases r with
  | nil => rfl
  | cons x r =>
    obtain ⟨rfl, rest⟩ := List.cons.inj split_
    cases r with
    | nil => rfl
    | cons y r =>
      have none_ := (List.cons.inj rest).2
      simp at none_

theorem slot_inside (ty el : MT) (a : Owned) (z n : Int) (_ : secondCaseTyped a ty = true)
    (_ : secondCaseStateSetting.element ty = some el) (_ : secondCaseStateSetting.selectsElement ty = true)
        (h : secondCaseStateSetting.measure ty "len" a = some n)
    (z0 : 0 ≤ z) (lt : z < n) : (secondCaseStateSetting.slot ty a z).isSome = true := by
  obtain ⟨_, m, hm, rfl⟩ := measure_spec h
  have lt' : z < (m : Int) := lt
  rw [slot_eq, hm]
  show (if 0 ≤ z ∧ z.toNat < m then some z.toNat else none).isSome = true
  rw [ite_eq_left (by omega : 0 ≤ z ∧ z.toNat < m)]
  rfl

theorem slot_outside (ty el : MT) (a : Owned) (z : Int) (he : secondCaseStateSetting.element ty = some el)
    (out : ∀ n, secondCaseStateSetting.measure ty "len" a = some n → ¬ (0 ≤ z ∧ z < n)) :
    secondCaseStateSetting.slot ty a z = none ∧ secondCaseStateSetting.layoutSupport ty a (.slot z) =
        secondCaseStateSetting.layoutSupport ty a (.measure "len") := by
  refine ⟨?_, rfl⟩
  obtain ⟨n, hn⟩ := length_some he a
  have no := out (Int.ofNat n) (by simp [measure_len, hn])
  have no' : ¬ (0 ≤ z ∧ z < (n : Int)) := no
  rw [slot_eq, hn]
  show (if 0 ≤ z ∧ z.toNat < n then some z.toNat else none) = none
  exact ite_eq_right fun within => no' ⟨within.1, by omega⟩

theorem slots_aligned (ty : MT) (a b : Owned) (i z : Int) (p q : Nat) (hp : secondCaseStateSetting.slot ty a i = some p)
    (hq : secondCaseStateSetting.slot ty b z = some q) : p = q ↔ i = z := by
  obtain ⟨_, _, i0, _, rfl⟩ := slot_spec hp
  obtain ⟨_, _, z0, _, rfl⟩ := slot_spec hq
  omega

theorem part_slots (ty el : MT) (h : (∃ f i, secondCaseStateSetting.field ty f = some (i, el)) ∨
    (∃ vn f i, secondCaseStateSetting.payloadField ty vn f = some
        (i, el)) ∨ secondCaseStateSetting.element ty = some el)
    (_ : (secondCaseStateSetting.element el).isSome = true) : secondCaseStateSetting.slotsPath el ≠ [] := by
  rcases h with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | h
  · cases h
  · cases h
  · obtain ⟨e, rfl, plain, _⟩ := element_spec h
    show (if (runOf? (.owned e)).isSome then [] else [Layout.slots]) ≠ []
    rw [run_of_not plain]
    simp

/-! ## Measures -/

theorem element_len (ty el : MT) (h : secondCaseStateSetting.element ty = some el) :
    secondCaseStateSetting.hasMeasure ty "len" = true := by
  show (((runOf? ty).isSome || (arrayOf? ty).isSome) && ("len" : String) == "len") = true
  obtain ⟨e, _, _, run | ⟨_, n, ha⟩⟩ := element_spec h
  · simp [run]
  · simp [ha]

theorem measure_present (ty : MT) (m : String) (a : Owned) (typed : secondCaseTyped a ty = true)
    (has : secondCaseStateSetting.hasMeasure ty m = true) :
    ∃ z, secondCaseStateSetting.measure ty m a = some z ∧ inTypeRange secondCaseStateSetting (.owned
        (.int 64 false z)) (secondCaseStateSetting.int 64 false) = true := by
  have has' : (((runOf? ty).isSome || (arrayOf? ty).isSome) && m == "len") = true := has
  simp only [Bool.and_eq_true, beq_iff_eq] at has'
  obtain ⟨some_, rfl⟩ := has'
  obtain ⟨el, he⟩ : ∃ el, secondCaseStateSetting.element ty = some el := by
    rw [element_eq]
    cases hr : runOf? ty with
    | some e => exact ⟨_, rfl⟩
    | none =>
      rw [hr] at some_
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 some_
      rw [hx]
      exact ⟨_, rfl⟩
  obtain ⟨e, ps, _, no, ha, _, _⟩ := typed_array typed he
  refine ⟨Int.ofNat ps.length, by simp [measure_len, length_array no ha], ?_⟩
  have small := (arrayOf?_spec ha).2
  show (decide ((0 : Int) ≤ Int.ofNat ps.length) && decide (Int.ofNat ps.length ≤ (2 : Int) ^ 64 - 1)) = true
  have top : (2 : Int) ^ 64 = 18446744073709551616 := by decide +kernel
  rw [top, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · exact Int.natCast_nonneg _
  · show (ps.length : Int) ≤ _
    omega

theorem measureFacts_spec {ty : MT} {m : String} {x y : Term} {rel : Rel}
    (h : rel ∈ secondCaseStateSetting.measureFacts ty m x y) :
    ∃ e n, arrayOf? ty = some (e, n) ∧ rel = .cmp .eq y (.lit 64 false n) := by
  have h' : rel ∈ (match arrayOf? ty with
    | some (_, n) => if m == "len" then [Rel.cmp .eq y (.lit 64 false n)] else []
    | none => []) := h
  split at h'
  · rename_i e n ha
    split at h'
    · exact ⟨e, n, ha, List.mem_singleton.1 h'⟩
    · cases h'
  · cases h'

theorem measures (ty : MT) (m : String) (x y : Term) (f : RelFrame secondCaseStateSetting.toRelSetting)
    (w : Owned) (z : Int)
    (h : secondCaseStateSetting.measure ty m w = some z)
        (hy : evalVal secondCaseStateSetting.toRelSetting f y = some (.int z)) :
    ∀ rel ∈ secondCaseStateSetting.measureFacts ty m x y, evalRel secondCaseStateSetting.toRelSetting f rel =
        some true := by
  intro rel mem
  obtain ⟨e, n, ha, rfl⟩ := measureFacts_spec mem
  obtain ⟨_, k, hk, rfl⟩ := measure_spec h
  rw [length_array (runOf?_array ha) ha] at hk
  cases hk
  simp [evalRel, hy, evalVal, Cmp.eval]

theorem measure_facts_names (ty : MT) (m : String) (x y : Term) :
    ∀ rel ∈ secondCaseStateSetting.measureFacts ty m x y, ∀ z ∈ rel.names, z ∈ x.names ∨ z ∈ y.names := by
  intro rel mem z hz
  obtain ⟨_, n, _, rfl⟩ := measureFacts_spec mem
  rcases StateProof.Bounds.names_cmp.1 hz with h | h
  · exact .inr h
  · exact absurd h (StateProof.Bounds.names_lit _ _ _ _)

private theorem lit_uses (bs : List Binder) (b : Nat) (s : Bool) (z : Int) : (Term.lit b s z).readUses bs = [] := by
  simp [Term.readUses, Term.norm, Term.normAt, Term.usesIn]

theorem measure_facts_uses (ty : MT) (m : String) (x y : Term) :
    ∀ rel ∈ secondCaseStateSetting.measureFacts ty m x y, ∀ bs, ∀ u ∈ rel.readUses bs, u ∈ y.readUses bs := by
  intro rel mem bs u hu
  obtain ⟨_, n, _, rfl⟩ := measureFacts_spec mem
  simpa only [Rel.readUses, lit_uses, List.append_nil] using hu

theorem measure_facts_stable (ty : MT) (m : String) (x y : Term) (stable : y.stable = true) :
    ∀ rel ∈ secondCaseStateSetting.measureFacts ty m x y, rel.stable = true := by
  intro rel mem
  obtain ⟨_, n, _, rfl⟩ := measureFacts_spec mem
  simp [Rel.stable, Term.stable, stable]

/-! ## References and equality -/

theorem referent_spec {ty u : MT} (h : secondCaseStateSetting.referent ty = some u) : ∃ k v, ty = .ref k ∧ u =
    .owned v := by
  have h' : secondCaseReferent ty = some u := h
  unfold secondCaseReferent at h'
  split at h'
  · exact ⟨_, _, rfl, (Option.some.inj h').symm⟩
  · exact ⟨_, _, rfl, (Option.some.inj h').symm⟩
  · cases h'

theorem referent_no_value (ty u : MT) (w : Owned) (h : secondCaseStateSetting.referent ty = some u) :
    secondCaseTyped w ty = false := by
  obtain ⟨k, _, rfl, _⟩ := referent_spec h
  show mtTyped w (.ref k) = false
  cases hw : mtTyped w (.ref k) with
  | false => rfl
  | true =>
    exfalso
    unfold mtTyped at hw
    split at hw <;> first
      | (rename_i eq; cases eq; done)
      | cases hw

theorem referent_single (ty u : MT) (h : secondCaseStateSetting.referent ty = some u) :
    secondCaseStateSetting.referent u = none := by
  obtain ⟨_, _, _, rfl⟩ := referent_spec h
  rfl

theorem referent_plain (ty u : MT) (h : secondCaseStateSetting.referent ty = some u) :
    secondCaseStateSetting.range ty = none ∧ secondCaseStateSetting.variants ty = none := by
  obtain ⟨_, _, rfl, _⟩ := referent_spec h
  exact ⟨rfl, rfl⟩

theorem equal_values : EqualValues secondCaseStateSetting := by
  intro ty a b ta tb domain reads
  have node := domain [] ty rfl rfl
  unfold StateSetting.equalityNode at node
  simp only [Bool.and_eq_true] at node
  have equality : secondCaseStateSetting.isEquality ty = true := node.1.1
  obtain ⟨tag, value⟩ := reads [] [] ty a b rfl rfl (by simp [Owned.at?]) (by simp [Owned.at?])
  have kind : (∃ b s, ty = .owned (.int b s)) ∨ ty = .owned Ty.bool := by
    cases ty with
    | owned t =>
      cases t with
      | int b s => exact .inl ⟨b, s, rfl⟩
      | _ => exact .inr (congrArg MT.owned ((Ty.beq_iff _ _).1 equality))
    | _ => cases equality
  rcases kind with ⟨bits, signed, rfl⟩ | rfl
  · obtain ⟨x, rfl⟩ := mtTyped_int (w := a) ta
    obtain ⟨y, rfl⟩ := mtTyped_int (w := b) tb
    have eq : x = y := Option.some.inj (value (by cases signed <;> rfl))
    subst eq
    simp [eqValue]
  · obtain ⟨x, rfl, _⟩ := bool_value ta
    obtain ⟨y, rfl, _⟩ := bool_value tb
    have eq : x = y := Option.some.inj (tag (by decide +kernel))
    subst eq
    simp [eqValue, eqParts]

/-! ## The rows of the operation table -/

/-- Every row but the exit status's and `array_filled` is the operation table's. -/
theorem apply_table {r : String} {row : String} {targs : List String} (key : rowKeyParts r = (row, targs))
    (exit_ : row ≠ "std::process::exit_status") (filled : row ≠ "array_filled") (ws : List Owned) :
    secondCaseStateSetting.apply r ws = TableRows.tableRow r ws := by
  have same : secondCaseParams.operation row targs ws = tableOperation row targs ws := by
    unfold secondCaseParams
    dsimp only
    split
    · exact absurd rfl exit_
    · exact absurd rfl filled
    · rfl
  show (secondCaseParams.operation (rowKeyParts r).1 (rowKeyParts r).2 ws).toOption = _
  unfold TableRows.tableRow
  rw [key]
  exact congrArg Except.toOption same

theorem apply_named {r : String} {ws : List Owned} {z : Owned} (key : rowKeyParts r = (r, []) ∧
      r ≠ "std::process::exit_status" ∧ r ≠ "array_filled") (h : secondCaseStateSetting.apply r ws = some z) :
    TableRows.tableRow r ws = some z :=
  (apply_table key.1 key.2.1 key.2.2 ws).symm.trans h

theorem facts_key {r : String} {args : List Term} {res : Term} {rel : Rel} (mem : rel ∈ exactRowFacts r args res) :
    rowKeyParts r = (r, []) ∧ r ≠ "std::process::exit_status" ∧ r ≠ "array_filled" := by
  rcases TableRows.exactRowFacts_spec mem with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide +kernel

theorem row_facts (r : String) (args : List Term) (res : Term) (ws : List Owned) (z : Owned)
    (f : RelFrame secondCaseStateSetting.toRelSetting) (app : secondCaseStateSetting.apply r ws = some z)
    (vals : args.mapM (fun t => evalVal secondCaseStateSetting.toRelSetting f t) = some (ws.map Val.ofOwned))
    (hr : evalVal secondCaseStateSetting.toRelSetting f res = some (Val.ofOwned z)) :
    ∀ rel ∈ secondCaseStateSetting.rowFacts r args res, evalRel secondCaseStateSetting.toRelSetting f rel = some true :=
  fun rel mem => TableRows.exact_facts (apply_named (facts_key mem) app) vals hr rel mem

theorem row_commutes (r : String) (x y : Owned) (h : secondCaseStateSetting.commutes r = true) :
    secondCaseStateSetting.apply r [y, x] = secondCaseStateSetting.apply r [x, y] := by
  have eq : r = "*" := by
    have h' : (r == "*") = true := h
    simpa using h'
  subst eq
  have key : rowKeyParts "*" = ("*", []) := by decide +kernel
  rw [apply_table key (by decide +kernel) (by decide +kernel), apply_table key (by decide +kernel) (by decide +kernel)]
  exact TableRows.commutes x y rfl

/-- A type that has a value is of the values the program owns. -/
theorem scalar_owned {w : Owned} {ty : MT} (h : mtTyped w ty = true) : ∃ u, ty = .owned u := by
  unfold mtTyped at h
  split at h <;> first
    | exact ⟨_, rfl⟩
    | cases h

/-- An integer's type is the integer type of its width and signedness. -/
theorem int_type {b : Nat} {s : Bool} {z : Int} {ty : MT} (h : secondCaseTyped (.int b s z) ty = true) :
    ty = .owned (.int b s) := by
  unfold secondCaseTyped at h
  split at h
  · obtain ⟨_, hs, _⟩ := (Option.any_eq_true _ _).1 h
    cases arraySlots_spec hs
  · exact mtTyped_integer h

theorem typed_owned {w : Owned} {ty : MT} (h : secondCaseTyped w ty = true) : ∃ u, ty = .owned u := by
  unfold secondCaseTyped at h
  split at h
  · rename_i e n ha
    unfold arrayOf? at ha
    split at ha
    · exact ⟨_, rfl⟩
    · cases ha
  · exact scalar_owned h

/-- A value is read back from the number a relation has for it at the value's
own type. -/
theorem read_back {w : Owned} {u : Ty} (h : secondCaseTyped w (.owned u) = true) :
    valAt u (Val.ofOwned w) = some w := by
  rcases TableRows.int_or_other w with ⟨b, s, z, rfl⟩ | other
  · cases int_type h
    rfl
  · rw [other]
    cases u <;> rfl

/-- What a relation reads at a term is read at the type the term has. -/
theorem reads_back (f : RelFrame secondCaseStateSetting.toRelSetting) (t : Term) (w : Owned)
    (h : ReadTyped secondCaseStateSetting f t w) : ∃ (ty : secondCaseStateSetting.Ty) (u : Ty),
      typeOf secondCaseStateSetting.toRelSetting f.tyOf t = some ty ∧ MT.ownedTy? ty = some u ∧
        valAt u (Val.ofOwned w) = some w := by
  obtain ⟨ty, typed, known | ⟨b, s, z, rfl, rfl⟩⟩ := h
  · obtain ⟨u, rfl⟩ := typed_owned (ty := ty) typed
    exact ⟨_, u, known, rfl, read_back typed⟩
  · exact ⟨MT.owned (.int b s), .int b s, by simp only [typeOf]; rfl, rfl, rfl⟩

theorem row_cmp (r : String) (op : Cmp) (x y z : Owned) (a b : Term) (f : RelFrame secondCaseStateSetting.toRelSetting)
    (h : secondCaseStateSetting.rowCmp r = some op) (app : secondCaseStateSetting.apply r [x, y] = some z)
    (one : ∃ ty, secondCaseStateSetting.typed x ty = true ∧ secondCaseStateSetting.typed y ty = true)
    (ha : evalVal secondCaseStateSetting.toRelSetting f a = some (Val.ofOwned x))
    (hb : evalVal secondCaseStateSetting.toRelSetting f b = some (Val.ofOwned y)) :
    ∃ t, evalRel secondCaseStateSetting.toRelSetting f (.cmp op a b) = some t ∧ z = Owned.bool t := by
  obtain ⟨ty, tx, ty_⟩ := one
  have width : ∀ {u v : Owned} {w s}, secondCaseTyped u ty = true → secondCaseTyped v ty = true →
      (∃ m, u = .int w s m) → ∃ n, v = .int w s n := by
    rintro u v w s hu hv ⟨m, rfl⟩
    cases int_type hu
    exact mtTyped_int (w := v) hv
  exact TableRows.cmp_row h (apply_named (TableRows.cmp_key h) app)
    (fun _ _ => ⟨width tx ty_, width ty_ tx⟩) ha hb

theorem row_truth (r : String) (k : TruthRow) (ws : List Owned) (z : Owned)
    (h : secondCaseStateSetting.rowTruth r = some k) (app : secondCaseStateSetting.apply r ws = some z) :
    ∃ bs t, ws = bs.map Owned.bool ∧ k.apply bs = some t ∧ z = Owned.bool t :=
  TableRows.truth_row h (apply_named (TableRows.truth_key h) app)

theorem row_query (r : String) (ws : List Owned) (z : Owned) (args : Terms)
    (f : RelFrame secondCaseStateSetting.toRelSetting) (h : secondCaseStateSetting.rowQuery r = true)
    (app : secondCaseStateSetting.apply r ws = some z)
    (vals : evalVals secondCaseStateSetting.toRelSetting f args = some (ws.map Val.ofOwned))
    (typed : ∀ p ∈ args.toList.zip ws, ReadTyped secondCaseStateSetting f p.1 p.2) :
    ∃ t, evalRel secondCaseStateSetting.toRelSetting f (.bare (.row r [] args)) = some t ∧ z = Owned.bool t := by
  obtain ⟨_, _, _, key⟩ := TableRows.query_named h
  refine TableRows.query_row (σ := secondCaseStateSetting) (own := MT.ownedTy?) (fun r ats vs => ?_) (reads_back f) h h
    (apply_named key app) vals typed
  show (match ([] : List MT).mapM MT.ownedTy?, List.mapM (m := Option) MT.ownedTy? ats with
    | some ts, some us => opRowValue r ts us vs
    | _, _ => none) = _
  have none_ : ([] : List MT).mapM MT.ownedTy? = some [] := rfl
  rw [none_]
  cases read : List.mapM (m := Option) MT.ownedTy? ats with
  | none =>
    show _ = Option.bind (List.mapM (m := Option) MT.ownedTy? ats) _
    rw [read]
    rfl
  | some us =>
    show _ = Option.bind (List.mapM (m := Option) MT.ownedTy? ats) _
    rw [read]
    rfl

/-- The array setting has no relation to a second measure. -/
private theorem literal_fact {ty : secondCaseStateSetting.Ty} {m : String} {x y : Term} {rel : Rel}
    (mem : rel ∈ secondCaseStateSetting.fullMeasureFacts ty m x y) :
    rel ∈ secondCaseStateSetting.measureFacts ty m x y := by
  change rel ∈ secondCaseStateSetting.measureFacts ty m x y ++ [] at mem
  exact (List.mem_append.mp mem).elim id (fun bad => absurd bad List.not_mem_nil)

/-- In this setting the only slots are in arrays and their plain projections. -/
theorem count_words : CountWords secondCaseStateSetting where
  counts z ty typed := by
    obtain rfl := int_type typed
    have range := mtTyped_inRange typed
    change decide (0 ≤ z ∧ z < (2 : Int) ^ 64) = true at range
    exact (of_decide_eq_true range).1
  whole z range := mtTyped_word.2 ((inRange_iff IntTy.u64 z).1 range)
  unmeasured b g z ty m typed := by
    obtain rfl := int_type typed
    change (if m == "len" then (none : Option Nat).map Int.ofNat else none) = none
    split <;> rfl
  slotted ty w z k slot := by
    obtain ⟨n, len, _⟩ := slot_spec slot
    refine (congrArg (fun x : Option MT => x.isSome) (element_eq ty)).trans ?_
    unfold lengthOf? at len
    cases run : runOf? ty with
    | some => rfl
    | none =>
      cases arr : arrayOf? ty with
      | some pair => cases pair; rfl
      | none => simp [run, arr] at len

/-! ## All of them -/

/-- **The second program's setting meets the laws the state's chapter takes of a
setting.** -/
theorem laws : StateLaws secondCaseStateSetting where
  theory_sound := theory_sound
  theory_sup := theory_sup
  sup_holds := sup_holds
  row_facts := row_facts
  row_commutes := row_commutes
  row_cmp := row_cmp
  row_truth := row_truth
  row_query := row_query
  truth_variants := truth_variants
  row_facts_names := TableRows.exact_names
  measure_facts_names ty m x y rel mem :=
    measure_facts_names ty m x y rel (literal_fact mem)
  measure_facts_uses ty m x y rel mem bs u hu :=
    .inl (measure_facts_uses ty m x y rel (literal_fact mem) bs u hu)
  row_facts_stable := TableRows.exact_stable
  measure_facts_stable ty m x y _ stable rel mem :=
    measure_facts_stable ty m x y stable rel (literal_fact mem)
  ranges := ranges
  variants := variants
  parts := parts
  part_replaced := part_replaced
  literal_measures := fun ty m x y f w z _ h hy => measures ty m x y f w z h hy
  measures ty m x y f w z _ h hy _ _ rel mem :=
    measures ty m x y f w z h hy rel (literal_fact mem)
  const_bounds := fun _ _ _ h => nomatch h
  range_ordered := range_ordered
  variants_distinct := variants_distinct
  layout_stable := secondCase_layout_stable
  measure_path := fun _ _ _ _ => rfl
  slot_admitted := fun ty a b z tag count _ _ =>
    secondCase_layout_stable ty a b (.slot z) tag count fun _ mem => absurd mem List.not_mem_nil
  segment_admitted := fun ty a b z tag count _ _ =>
    secondCase_layout_stable ty a b (.segment z) tag count fun _ mem => absurd mem List.not_mem_nil
  layout_flat := by
    intro ty a q
    refine ⟨fun _ mem => absurd mem List.not_mem_nil, ?_⟩
    change (if (runOf? ty).isSome then ([] : Path) else [Layout.slots]).length ≤ 1
    split <;> decide
  referent_not_reference := referent_single
  part_plain := by
    intro ty el h
    rcases h with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | h
    · cases h
    · cases h
    · obtain ⟨_, rfl, _, _⟩ := element_spec h
      rfl
  count_range := by
    intro z h
    change (decide (0 ≤ z) && decide (z ≤ (2 : Int) ^ 64 - 1)) = true at h
    change decide (0 ≤ z ∧ z < (2 : Int) ^ 64) = true
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    rw [decide_eq_true_eq]
    omega
  layout_apart := layout_apart
  slots_apart := fun _ _ _ _ _ => rfl
  steps_fields := fun _ _ _ _ h => nomatch h
  steps_payloads := fun _ _ _ _ _ h => nomatch h
  measure_inside := fun _ _ _ h => nomatch h
  lookup_reads := fun _ _ _ _ _ _ h => nomatch h
  slots_beside := fun _ _ _ _ _ _ _ mem => nomatch mem
  part_slots := part_slots
  parts_unmapped := by
    intro ty w typed
    constructor
    · rintro m rfl
      change secondCaseTyped (.keyed m) ty = true at typed
      unfold secondCaseTyped at typed
      split at typed
      · cases typed
      · cases ty <;> cases typed
    · intro el k element
      obtain ⟨_, ps, _, plain, _, rfl, _⟩ := typed_array typed element
      rw [slotPath_array plain]
      rfl
  range_words := fun _ _ _ _ h => nomatch h
  count_words := count_words
  projection_row_slots := fun _ _ _ _ _ _ _ _ => rfl
  projection_slots := secondCase_projection_slots
  validity_extends d r :=
    ⟨⟨r, [], ⟨none, []⟩, true⟩ :: d, by
      show ((r == r && true) || ValidityDigest.valid d r) = true
      rw [beq_self_eq_true]
      rfl, fun r' h => by
      show ((r == r' && true) || ValidityDigest.valid d r') = true
      rw [show ValidityDigest.valid d r' = true from h, Bool.or_true]⟩
  referent_no_value := referent_no_value
  entries_no_field := fun _ _ _ _ => rfl
  int_no_referent := fun _ _ => rfl
  int_no_element := fun _ _ => rfl
  int_no_range := fun _ _ _ h => nomatch h
  range_element := fun _ _ _ _ h => nomatch h
  int_no_field := fun _ _ _ => rfl
  int_no_payload := fun _ _ _ _ => rfl
  referent_plain := referent_plain
  element_len := element_len
  slot_outside := slot_outside
  parts_distinct := parts_distinct
  part_present := part_present
  part_inside := part_inside
  plain_tags := plain_tags
  slots_typed := slots_typed
  entries_typed := fun _ _ _ _ _ _ h => nomatch h
  slot_inside := slot_inside
  run_slots := fun _ _ h => nomatch h
  segment_order := fun _ _ h => nomatch h
  descriptor_slots := fun _ _ h => nomatch h
  slots_aligned := fun ty a b i z p q _ _ _ hp hq => slots_aligned ty a b i z p q hp hq
  support_beside_len := fun _ _ _ _ h => nomatch h
  slot_within_both := fun _ _ _ z _ _ _ count _ _ _ _ _ => slot_same count z
  window_parts := fun _ _ _ _ _ _ _ _ h => nomatch h
  row_keeps := fun _ _ _ _ _ _ _ _ _ _ _ h => nomatch h
  row_changes := fun _ _ _ _ _ _ _ _ _ _ _ h => nomatch h
  end_rows :=
    { layout := fun _ _ h => nomatch h
      take := fun _ _ _ _ h => nomatch h
      place := fun _ _ _ _ _ _ h => nomatch h
      elements := ⟨fun _ _ => [], (fun _ _ _ _ _ _ _ h => nomatch h), fun _ _ _ _ _ h => nomatch h⟩ }
  measure_present := measure_present
  equal_values := equal_values
  same_ty := secondCase_same_ty
  same_ty_refl := fun a => (MT.same_iff a a).2 rfl
  const_names := fun _ h => nomatch h

end SecondCaseLaws
end Kernel
