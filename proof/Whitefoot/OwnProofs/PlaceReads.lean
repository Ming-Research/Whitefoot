import Whitefoot.OwnProofs.FormedFit
import Whitefoot.OwnProofs.RowReads

/-!
# Each read of a written place's resolution is defined (part L4)

A written place is resolved by reads: of the reference variable it goes
through, of the binding each captured subscript is of, of the bytes of a map's
key, and of the descriptor words and the boundaries of a run of segments a
slot step reads; the access of the place itself comes after them
(`resolveAccesses`). Where the store holds what the place itself uses (`Ground`),
each of them is at a place that exists and holds a value (`resolved_there`,
`place_itself`). Nothing is asked of other bindings and references, so the
lemmas serve an operand, the target of a write and a place an atomic
statement's guard reads alike, and an operand read after an earlier access
of its event emptied another place (`gone`), as `LaterAccesses.lean` needs. The
read of a key's byte is at a place the key's reference selects (`key_there`),
and that such a place is there is asked of the caller, who knows the reference
valid (`keys_valid`). An access is admitted by the root of its place, and
`Origin` says which roots there are.

`place_there` is the step they share: a place resolved from a selection whose
places are sound, or on the way to a sound one above it (`OnWay`), exists, fits
and is under the selection's root.
-/

namespace Kernel
namespace PlaceReads

/-! ## Places cut from a written place -/

section Static
variable {Ty : Type} [DecidableEq Ty] {c : Ctx Ty} {p : RPlace Ty}

omit [DecidableEq Ty] in
/-- A place cut from one that goes through no reference variable, with a word
step after it, goes through none. -/
theorem word_holder (h : holderOf c p = none) (n w : Nat) :
    holderOf c ((p.take n).extend [.measure w]) = none := by
  rcases p with ⟨r, steps⟩
  cases r <;> cases steps <;> cases n <;> first
    | rfl
    | (rename_i s rest n; cases s <;> first | rfl | exact h)

omit [DecidableEq Ty] in
/-- A place cut from one that names no window's part, with a word step after
it, names none. -/
theorem cut_parts (parts : namesPart p = false) (n w : Nat) :
    namesPart ((p.take n).extend [.measure w]) = false := by
  unfold namesPart at parts ⊢
  simp only [List.any_eq_false] at parts ⊢
  intro s hs
  rcases List.mem_append.mp hs with hs | hs
  · exact parts s (List.mem_of_mem_take hs)
  · rw [List.mem_singleton.mp hs]
    simp

omit [DecidableEq Ty] in
theorem written_none (through : holderOf c p = none) : writtenSteps c p = (0, p.steps) := by
  simp [writtenSteps, through]

omit [DecidableEq Ty] in
/-- The steps written below a reference variable are steps of the place. -/
theorem written_sub {x : StepR Ty} (h : x ∈ (writtenSteps c p).2) : x ∈ p.steps := by
  cases through : holderOf c p with
  | none =>
    rw [written_none through] at h
    exact h
  | some r =>
    obtain ⟨_, _, rest, hr⟩ := RowTail.holder_some through
    simp only [writtenSteps, through, hr] at h
    rw [hr]
    exact List.mem_cons_of_mem _ h

omit [DecidableEq Ty] in
/-- The steps written below a reference variable, as steps of the place. -/
theorem written_at (n : Nat) : p.steps[(writtenSteps c p).1 + n]? = (writtenSteps c p).2[n]? := by
  cases through : holderOf c p with
  | none => simp [written_none through]
  | some r =>
    obtain ⟨_, _, rest, hr⟩ := RowTail.holder_some through
    simp [writtenSteps, through, hr, Nat.add_comm 1 n]

omit [DecidableEq Ty] in
/-- A base cut from a place at one of its written steps, with a word step after
it, goes through the reference variable the place goes through, if any. -/
theorem cut_holder {d : Nat} (cut : d = (writtenSteps c p).1) (n w : Nat) :
    holderOf c ((p.take (d + n)).extend [.measure w]) = holderOf c p := by
  subst cut
  cases through : holderOf c p with
  | none =>
    rw [written_none through]
    exact word_holder through _ w
  | some r =>
    obtain ⟨ref, root, rest, steps⟩ := RowTail.holder_some through
    have one : (writtenSteps c p).1 = 1 := by simp [writtenSteps, through, steps]
    rw [one, Nat.add_comm]
    rcases p with ⟨pr, ps⟩
    obtain rfl : pr = .binding r := root
    obtain rfl : ps = .deref :: rest := steps
    simp [holderOf, RPlace.take, RPlace.extend, ref]

omit [DecidableEq Ty] in
/-- The resolution of such a base starts where the place's does. -/
theorem cut_start {d : Nat} (cut : d = (writtenSteps c p).1) (st : Store) (act : ActId)
    (refs : List (String × Option Sel)) (n w : Nat) :
    RowTail.startSel c st act refs ((p.take (d + n)).extend [.measure w]) = RowTail.startSel c st act refs p := by
  unfold RowTail.startSel
  rw [cut_holder cut n w] <;> rfl

omit [DecidableEq Ty] in
/-- The resolution of a place that goes through no reference variable starts at
its root. -/
theorem start_root (through : holderOf c p = none) {st : Store} {act : ActId} {refs : List (String × Option Sel)}
    {z : Sel} (start : RowTail.startSel c st act refs p = some z) : rootSel st act p.root = some z := by
  simpa only [RowTail.startSel, through] using start

omit [DecidableEq Ty] in
/-- The place of a map's key has no step below the reference it is read
through. -/
theorem key_below {k : String} (through : holderOf c (keyPlace k) = some k) :
    (writtenSteps c (keyPlace k)).2 = [] := by
  unfold writtenSteps
  rw [through]
  rfl

/-- A slot path has a referent step only at its start, through a reference
variable. -/
theorem no_deref (typed : stepsTyped c.tc c.body p = true) (slot : ∃ s ∈ p.steps, s.isSlot = true)
    (through : holderOf c p = none) : .deref ∉ p.steps := by
  intro mem
  obtain ⟨_, steps⟩ := slot_path_typed typed (List.any_eq_true.mpr slot)
  obtain ⟨n, lt, at_⟩ := List.getElem_of_mem mem
  have here := steps n lt
  have get : p.steps[n]? = some .deref := by rw [List.getElem?_eq_getElem lt, at_]
  unfold slotStepTyped at here
  simp only [get] at here
  split at here
  · rename_i t s _ hs
    obtain rfl := Option.some.inj hs
    simp only [Bool.and_eq_true, beq_iff_eq] at here
    obtain ⟨rfl, ref⟩ := here
    rcases p with ⟨r, l⟩
    cases l with
    | nil => cases get
    | cons s rest =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at get
      subst get
      cases r <;> simp at ref
      simp [holderOf, ref] at through
  · cases here

end Static

/-! ## A place resolved from what is there -/

section Store
variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {val : Valuation}

omit [DecidableEq Ty] in
/-- Each descriptor word of a storage that is there, no place of `gone` above
it, and the boundaries of a run of segments, exist and hold a value. -/
theorem word_there {q : Place} {S : Ty} {i : Nat} {gone : List Place} (good : FormedFit.Good tc s rt gone q)
    (no : (exemptUnder q gone).contains [] = false) (base : RowEdit.storageAt tc s rt q = some S) (beside : tc.partBeside S i = true) :
    s.placeExists (q.below [i]) = true ∧ s.holds (q.below [i]) = true := by
  obtain ⟨ty, plain, e, he⟩ := RowEdit.storage_facts base
  obtain ⟨pq, fit⟩ := good.part S ty
  obtain ⟨v, hg, hf⟩ := holdsFit_get fit no
  generalize exemptUnder q gone = holes at no hf
  simp only [Bool.or_eq_false_iff] at plain
  obtain ⟨hp, tag, ps, rfl⟩ : ∃ hp tag ps, v = .agg hp tag ps := by
    simp only [fitsF, no, Bool.false_eq_true, ↓reduceIte] at hf
    cases v <;> first
      | exact ⟨_, _, _, rfl⟩
      | (exfalso; revert hf; first | (simp [plain.1]; done) | (simp [plain.2]; done) | exact fun h => nomatch h)
  have early : ∀ {w0 w1 w2 : Owned} {rest : Parts}, i < Layout.slots →
      ∃ w, (Parts.full w0 (.full w1 (.full w2 rest))).get? i = some (some w) := by
    intro w0 w1 w2 rest lt
    have bound : i < 3 := lt
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact ⟨w0, rfl⟩
    · exact ⟨w1, rfl⟩
    · exact ⟨w2, rfl⟩
  simp only [TypeCells.partBeside, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', beq_iff_eq] at beside
  have part : ∃ w, ps.get? i = some (some w) := by
    simp only [fitsF, no, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, he] at hf
    have body := hf.2
    cases hk : tc.keyed S with
    | true =>
      have lt : i < Layout.slots := by
        rcases beside with lt | ⟨⟨_, no⟩, _⟩
        · exact lt
        · rw [hk] at no
          cases no
      simp only [hk, ↓reduceIte] at body
      split at body
      · exact early lt
      · cases body
    | false =>
      simp only [hk, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at body
      have shape := body.1
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rest, eq⟩ := window_form shape
      cases eq
      rcases beside with lt | ⟨⟨seg, _⟩, rfl⟩
      · exact early lt
      · obtain ⟨⟨_, _, after⟩, _⟩ := window_iff.mp shape
        cases rest with
        | nil => simp [afterSlots, seg] at after
        | vacant r => simp [afterSlots] at after
        | full b r => exact ⟨b, rfl⟩
  obtain ⟨w, hw⟩ := part
  refine ⟨FormedFit.child_exists pq hg (StateProof.get?_lt _ _ _ hw), ?_⟩
  simp [Store.holds, RowHeldFit.get_part hg hw]

omit [DecidableEq Ty] in
/-- A place whose root has a type is there: it exists, holds a value and fits
the part of the type or the descriptor word it is, but at the places `gone`,
which hold no value. Of a place at or under one of those it says nothing. -/
def Sound (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) (gone : List Place) (q : Place) : Prop :=
  (∃ T, rt q.root = some T) → (∀ g ∈ gone, g.covers q = false) →
    s.holds q = true ∧ FormedFit.Good tc s rt gone q

omit [DecidableEq Ty] in
/-- A root whose value is there and fits its type is sound. A root is no
descriptor word. -/
theorem root_good {q : Place} (whole : q.path = [])
    (h : ∀ u, rt q.root = some u → s.placeExists q = true ∧ holdsFitExcept tc s u q [] = true) :
    Sound tc s rt [] q := by
  rintro ⟨T, hT⟩ -
  have full := holds_of_holdsFitExcept_nil (h T hT).2
  refine ⟨full, fun u hu => ?_, fun word => ?_, .inl full⟩
  · exact h u (by simpa [RowEdit.addressTy, RowEdit.route, whole] using hu)
  · obtain ⟨z, i, _, eq, _⟩ := wordPos_iff.mp word
    rw [eq] at whole
    simp [Place.below] at whole

omit [DecidableEq Ty] in
/-- A place that exists and fits what a reference selects it as is sound: no
place is both a part of a type and a descriptor word. -/
theorem good_of_placed {q : Place} {v : Ty} (placed : RowFormedStep.PlaceAt tc s rt v q)
    (there : s.placeExists q = true) (fit : holdsFitExcept tc s v q [] = true) : Sound tc s rt [] q := by
  have apart : ∀ u, RowEdit.addressTy tc s rt q = some u → RowEdit.wordPos tc s rt q = true → False := by
    intro u ty word
    have no := RowHeldFit.word_covers_none word ty
    rw [ov_covers_refl] at no
    cases no
  have full := holds_of_holdsFitExcept_nil fit
  refine fun _ _ => ⟨full, fun u hu => ?_, fun word => ?_, .inl full⟩
  · rcases placed with ty | ⟨_, word⟩
    · obtain rfl := Option.some.inj (ty.symm.trans hu)
      exact ⟨there, fit⟩
    · exact (apart u hu word).elim
  · rcases placed with ty | ⟨eq, _⟩
    · exact (apart v ty word).elim
    · rw [← eq]
      exact ⟨there, fit⟩

omit [DecidableEq Ty] in
/-- Emptying a place `W` that has a type leaves a place that is not under it
sound but at `W`. -/
theorem Sound.after {u : Store} {W q : Place} {U : Ty} (put : s.put W none = some u)
    (typed : RowEdit.addressTy tc s rt W = some U) (occ : ∃ w, s.get? W = some (.owned w))
    (good : Sound tc s rt [] q) : Sound tc u rt [W] q := by
  intro rooted off
  have off : W.covers q = false := off W (List.mem_singleton_self W)
  obtain ⟨full, good⟩ := good rooted (by simp)
  have edit : RowKept.Edit s u W := .inr ⟨none, put⟩
  have safe : W.covers q = true → q.path.length ≤ W.path.length := fun h => by rw [off] at h; cases h
  have free : (exemptUnder q [W]).contains [] = false := by
    cases h : (exemptUnder q [W]).contains [] with
    | false => rfl
    | true =>
      obtain ⟨z, hz, cover⟩ := RowHeldFit.covers_of_exempt h
      rw [List.mem_singleton.mp hz, off] at cover
      cases cover
  have kept : ∀ v, (RowEdit.addressTy tc s rt q = some v ∨ RowEdit.wordPos tc s rt q = true) →
      s.placeExists q = true ∧ holdsFitExcept tc s v q [] = true →
      u.placeExists q = true ∧ holdsFitExcept tc u v q [W] = true := by
    rintro v here ⟨there, fit⟩
    refine ⟨edit.existsAt (RowKept.protect safe) there, ?_⟩
    have fit : holdsFitExcept tc s v q [W] = true := holdsFit_mono (by simp) fit
    cases above : q.covers W with
    | false =>
      exact FitEdit.fit_of_same (StateProof.get?_put_apart put (by simp [Place.overlaps, off, above])) fit
    | true =>
      rcases here with ty | word
      · exact FitEdit.fit_edit edit (ov_covers_refl W) above off ty typed occ fit
      · rw [RowHeldFit.word_covers_none word typed] at above
        cases above
  have holds : u.holds q = true :=
    ((edit.head (q := q) (by simp [off])).present).symm.trans full
  refine ⟨holds, fun v hv => ?_, fun word => ?_, .inl holds⟩
  · rw [RowEdit.addressTy_put put safe] at hv
    exact kept v (.inl hv) (good.part v hv)
  · rw [RowEdit.wordPos_put put safe] at word
    exact kept _ (.inr word) (good.word word)

omit [DecidableEq Ty] in
/-- Writing at a place `W` a value of its type over a value keeps each place `W`
is not strictly above sound. -/
theorem Sound.put (law : LawfulCells tc) {u : Store} {W q : Place} {U : Ty} {x : Owned} {m : Nat}
    (put : s.put W (some (.owned x)) = some u) (typed : RowEdit.addressTy tc s rt W = some U)
    (occ : ∃ w, s.get? W = some (.owned w)) (new : fitsF tc m U x [] = true)
    (safe : W.covers q = true → q.path.length ≤ W.path.length) (good : Sound tc s rt [] q) : Sound tc u rt [] q := by
  intro rooted _
  obtain ⟨full, good⟩ := good rooted (by simp)
  have edit : RowKept.Edit s u W := .inr ⟨_, put⟩
  have holds : u.holds q = true := by
    by_cases above : W.covers q = true
    · obtain rfl := FitEdit.same_of_cover above (safe above)
      simp [Store.holds, StateProof.get?_put_self put]
    · exact ((edit.head (q := q) above).present).symm.trans full
  refine ⟨holds, fun v hv => ?_, fun word => ?_, .inl holds⟩
  · rw [RowEdit.addressTy_put put safe] at hv
    obtain ⟨there, fit⟩ := good.part v hv
    exact ⟨edit.existsAt (RowKept.protect safe) there, (FitEdit.put_fit law put fit hv typed occ new safe).1⟩
  · rw [RowEdit.wordPos_put put safe] at word
    obtain ⟨there, fit⟩ := good.word word
    have off := RowHeldFit.word_covers_none word typed
    have above : W.covers q = false := by
      refine Bool.eq_false_iff.mpr fun above => ?_
      obtain rfl := FitEdit.same_of_cover above (safe above)
      rw [ov_covers_refl] at off
      cases off
    exact ⟨edit.existsAt (RowKept.protect safe) there,
      FitEdit.fit_of_same (StateProof.get?_put_apart put (by simp [Place.overlaps, off, above])) fit⟩

omit [DecidableEq Ty] in
/-- A place whose root holds the same in another store, with the same type, is
as sound there. -/
theorem Sound.congr {u : Store} {rt' : Root → Option Ty} {gone : List Place} {q : Place}
    (acts : u.rootExists q.root = s.rootExists q.root) (root : u.root? q.root = s.root? q.root)
    (types : rt' q.root = rt q.root) (good : Sound tc s rt gone q) : Sound tc u rt' gone q := by
  have same : ∀ p : Place, p.root = q.root → u.get? p = s.get? p := fun p hp =>
    RowTail.get_congr (by rw [hp]; exact root)
  have here := same q rfl
  have address : RowEdit.addressTy tc u rt' q = RowEdit.addressTy tc s rt q := by
    unfold RowEdit.addressTy
    rw [types]
    congr 1
    funext t
    exact RowEdit.route_eq ⟨q.root, []⟩ t q.path same
  have word : RowEdit.wordPos tc u rt' q = RowEdit.wordPos tc s rt q := by
    have base : ∀ p : Place, p.root = q.root → RowEdit.storageAt tc u rt' p = RowEdit.storageAt tc s rt p := by
      intro p hp
      unfold RowEdit.storageAt RowEdit.addressTy
      rw [hp, types]
      congr 1
      congr 1
      funext t
      exact RowEdit.route_eq ⟨q.root, []⟩ t p.path same
    unfold RowEdit.wordPos
    cases q.path.getLast? with
    | none => rfl
    | some i => simp only [base ⟨q.root, q.path.dropLast⟩ rfl]
  have there : u.placeExists q = s.placeExists q := by
    simp only [Store.placeExists, acts, Store.holds]
    have cut : ∀ n, u.get? ⟨q.root, q.path.take n⟩ = s.get? ⟨q.root, q.path.take n⟩ := fun n => same _ rfl
    simp only [cut, same ⟨q.root, q.path.dropLast⟩ rfl]
  have fit : ∀ v, holdsFitExcept tc u v q gone = holdsFitExcept tc s v q gone := fun v => by
    unfold holdsFitExcept
    rw [here]
  intro rooted off
  obtain ⟨full, good⟩ := good (by rwa [types] at rooted) off
  have full' : u.holds q = true := by rw [Store.holds, here]; exact full
  refine ⟨full', fun v hv => ?_, fun hw => ?_, .inl full'⟩
  · rw [there, fit]
    exact good.part v (address ▸ hv)
  · rw [there, fit]
    exact good.word (word ▸ hw)

/-- What the store holds on the way from the place `d` down to the place `W`:
`d` is sound, or a place strictly below it, at or above `W`, that has a type is.
A reference may select a place above a reached entry target of the row, whose
other contents the row does not say. -/
def OnWay (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) (gone : List Place) (W d : Place) : Prop :=
  Sound tc s rt gone d ∨ ∃ Z v, RowFormedStep.PlaceAt tc s rt v Z ∧ Sound tc s rt gone Z ∧ d.covers Z = true ∧
    d ≠ Z ∧ Z.covers W = true

/-- What `OnWay` says of a place of a typed root, no place of `gone` above
`W`. -/
def Way (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) (gone : List Place) (W d : Place) : Prop :=
  FormedFit.Good tc s rt gone d ∨ ∃ Z v, RowFormedStep.PlaceAt tc s rt v Z ∧ FormedFit.Good tc s rt gone Z ∧
    d.covers Z = true ∧ d ≠ Z ∧ Z.covers W = true

omit [DecidableEq Ty] in
theorem OnWay.way {gone : List Place} {W d : Place} (h : OnWay tc s rt gone W d)
    (beside : ∀ g ∈ gone, g.covers W = false) (above : d.covers W = true) (rooted : ∃ T, rt d.root = some T) :
    Way tc s rt gone W d := by
  have off : ∀ {q : Place}, q.covers W = true → ∀ g ∈ gone, g.covers q = false := fun hq g hg =>
    Bool.eq_false_iff.mpr fun cover => by
      have bad := ov_covers_trans cover hq
      rw [beside g hg] at bad
      cases bad
  rcases h with good | ⟨Z, v, placed, good, over, ne, under⟩
  · exact .inl (good rooted (off above)).2
  · exact .inr ⟨Z, v, placed, (good placed.rooted (off under)).2, over, ne, under⟩

/-- Two places above one are comparable. -/
theorem comparable {a b W : Place} (ha : a.covers W = true) (hb : b.covers W = true) :
    a.covers b = true ∨ b.covers a = true := by
  obtain ⟨ra, pa⟩ := ov_covers_iff.mp ha
  obtain ⟨rb, pb⟩ := ov_covers_iff.mp hb
  rcases List.prefix_or_prefix_of_prefix pa pb with h | h
  · exact .inl (ov_covers_iff.mpr ⟨rb.symm.trans ra, h⟩)
  · exact .inr (ov_covers_iff.mpr ⟨ra.symm.trans rb, h⟩)

omit [DecidableEq Ty] in
/-- Writing at a place `P` a value of its type over a value keeps a place that
`P` is not strictly above on the way to `W`. Where `P` lies between the two,
the value written is what is whole on the way. -/
theorem OnWay.put (law : LawfulCells tc) {u : Store} {P W d : Place} {U : Ty} {x : Owned} {m : Nat}
    (put : s.put P (some (.owned x)) = some u) (typed : RowEdit.addressTy tc s rt P = some U)
    (occ : ∃ w, s.get? P = some (.owned w)) (there : s.placeExists P = true) (new : fitsF tc m U x [] = true)
    (safe : P.covers d = true → d.path.length ≤ P.path.length) (way : OnWay tc s rt [] W d) :
    OnWay tc u rt [] W d := by
  rcases way with good | ⟨Z, v, at_, good, over, ne, under⟩
  · exact .inl (good.put law put typed occ new safe)
  by_cases above : P.covers Z = true
  · have edit : RowKept.Edit s u P := .inr ⟨_, put⟩
    have self : ∀ {t : Ty}, RowEdit.addressTy tc u rt P = some t ↔ RowEdit.addressTy tc s rt P = some t := by
      intro t
      rw [RowEdit.addressTy_put put fun _ => Nat.le_refl _]
    have goodP : Sound tc u rt [] P := good_of_placed (.inl (self.mpr typed))
      (edit.existsAt (RowKept.protect fun _ => Nat.le_refl _) there)
      (FitEdit.fit_of_get (StateProof.get?_put_self put) new)
    by_cases same : d = P
    · exact .inl (same ▸ goodP)
    rcases comparable above over with pd | dp
    · exact (same (FitEdit.same_of_cover pd (safe pd)).symm).elim
    · exact .inr ⟨P, U, .inl (self.mpr typed), goodP, dp, same, ov_covers_trans above under⟩
  · have safeZ : P.covers Z = true → Z.path.length ≤ P.path.length := fun h => absurd h above
    refine .inr ⟨Z, v, ?_, good.put law put typed occ new safeZ, over, ne, under⟩
    rcases at_ with ty | ⟨eq, word⟩
    · exact .inl ((RowEdit.addressTy_put put safeZ).trans ty)
    · exact .inr ⟨eq, (RowEdit.wordPos_put put safeZ).trans word⟩

/-- A freshly written step from a place on the way to `W` selects places on the
way to `W`. -/
theorem way_step (law : LawfulCells tc) {gone : List Place} {W q d : Place} (beside : ∀ g ∈ gone, g.covers W = false)
    {a : StepR Ty} {z : Sel} (parent : RowEdit.parentFits tc s rt (.one q) a = true)
    (bound : (Sel.one q).stepBound tc val s a = true) (shape : (Sel.one q).stepShaped tc val s a = true)
    (sel : selStep tc val s (.one q) a = some z) (no : ∀ t w, a ≠ .part t w) (hd : d ∈ z.places)
    (above : d.covers W = true) (way : q.covers W = true → Way tc s rt gone W q) : Way tc s rt gone W d := by
  have shapes := FormedFit.child parent shape sel hd no
  have cover : q.covers d = true := by
    rcases shapes with ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> exact ov_covers_below _ _
  rcases way (ov_covers_trans cover above) with good | ⟨Z, v, placed, good, over, ne, under⟩
  · have next := FormedFit.next (F := fun p => p.covers W = true) law
      (fun q p h => ov_covers_trans (ov_covers_below q p) h) (R := True) (K := gone)
      (fun _ _ _ hp _ _ _ bad => by
        obtain ⟨g, hg, cover⟩ := RowHeldFit.covers_of_exempt bad
        have bad := ov_covers_trans cover hp
        rw [beside g hg] at bad
        cases bad) (fun _ => ⟨trivial, good⟩) parent bound shape sel no d hd above
    exact .inl next.2
  by_cases same : d = Z
  · exact .inl (same ▸ good)
  rcases comparable above under with below | up
  · exact .inr ⟨Z, v, placed, good, below, same, under⟩
  exfalso
  have back : Z.covers q = true → False := fun h => ne (covers_antisymm over h)
  rcases shapes with ⟨i, _, _, rfl, _⟩ | ⟨i, _, _, rfl, _⟩ | ⟨j, t, rfl, base, _⟩
  · exact (cover_one up).elim back fun h => same h.symm
  · exact (cover_one up).elim back fun h => same h.symm
  · rcases EntryOccupancy.cover_two up with h | rfl | h
    · exact back h
    · rcases placed with ty | ⟨_, word⟩
      · rw [RowEdit.component_untyped _ base] at ty
        cases ty
      · obtain ⟨_, _, _, eq, lt, _⟩ := wordPos_iff.mp word
        obtain ⟨_, index⟩ := below_one_inj eq
        rw [← index] at lt
        exact Nat.lt_irrefl _ lt
    · exact same h.symm

omit [DecidableEq Ty] in
/-- A part of a root holds an owned value where it holds one. -/
theorem owned_part {q : Place} {i : Nat} (full : s.holds (q.below [i]) = true) :
    ∃ w, s.get? (q.below [i]) = some (.owned w) := by
  obtain ⟨r, path⟩ := q
  obtain ⟨j, rest, eq⟩ : ∃ j rest, path ++ [i] = j :: rest := by cases path <;> exact ⟨_, _, rfl⟩
  have at_ : (⟨r, path⟩ : Place).below [i] = ⟨r, j :: rest⟩ := by rw [← eq]; rfl
  rw [at_] at full ⊢
  obtain ⟨v, get⟩ := Option.isSome_iff_exists.mp full
  cases root : s.root? r with
  | none => simp [Store.get?, root] at get
  | some h =>
    cases h with
    | ref | range => simp [Store.get?, root] at get
    | owned a =>
      have get' := get
      simp only [Store.get?, root] at get'
      obtain ⟨w, _, eq⟩ := Option.map_eq_some_iff.mp get'
      exact ⟨w, get.trans (congrArg some eq.symm)⟩

/-- Freshly written steps from a selection whose places above `W` are on the way
to it select such places; what `K` says of the roots of the first it says of
the root of `W`. -/
theorem walk_way (law : LawfulCells tc) {W : Place} {K : Root → Prop} {gone : List Place}
    (beside : ∀ g ∈ gone, g.covers W = false) (ss : List (StepR Ty)) {z0 z : Sel} (no : ∀ t w, StepR.part t w ∉ ss)
    (goods : ∀ d ∈ z0.places, d.covers W = true → K d.root ∧ OnWay tc s rt gone W d)
    (h : ss.foldl (fun o a => o.bind fun x => RowEdit.freshStep tc val s rt x a) (some z0) = some z)
    (rooted : ∃ T, rt W.root = some T) : ∀ d ∈ z.places, d.covers W = true → K W.root ∧ Way tc s rt gone W d := by
  refine FormedFit.steps (G := fun d => d.covers W = true → K W.root ∧ Way tc s rt gone W d)
    (fun {q a z} parent bound shape sel no way d hd above => ?_) ss z0 h no ?_
  · have cover : q.covers d = true := by
      rcases FormedFit.child parent shape sel hd no with ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;>
        exact ov_covers_below _ _
    exact ⟨(way (ov_covers_trans cover above)).1,
      way_step law beside parent bound shape sel no hd above fun h => (way h).2⟩
  · intro d hd above
    have same : W.root = d.root := (ov_covers_iff.mp above).1
    obtain ⟨known, good⟩ := goods d hd above
    exact ⟨same ▸ known, good.way beside above (same ▸ rooted)⟩

/-- A place resolved, at the type written or at a descriptor word, from a
selection whose places are on the way to it exists and holds an owned value, where it
is at or under no place of `gone`, and it is under a root of theirs: what `K`
says of their roots it says of its root. At the type written it fits that
type. -/
theorem place_there (law : LawfulCells tc) {c : Ctx Ty} (cells : c.tc = tc) {act : ActId} {p : RPlace Ty}
    {W : Place} {sel : Sel} {acc : Access} {entry : Store} {refs : List (String × Option Sel)} {K : Root → Prop}
    {gone : List Place} (beside : ∀ g ∈ gone, g.covers W = false) (at_ : acc.place = W) (parts : namesPart p = false)
    (start : ∀ z, RowTail.startSel c (formationStore entry s act p.root) act refs p = some z →
      .deref ∉ (writtenSteps c p).2 → ∀ d ∈ z.places, d.covers W = true → K d.root ∧ OnWay tc s rt gone W d)
    (fresh : RowEdit.fresh c val entry s rt act refs p = some sel) (mem : W ∈ sel.places)
    (typed : RowEdit.editTyped c s rt acc p = true) :
    K W.root ∧ s.placeExists W = true ∧ s.holds W = true ∧ (∃ w, s.get? W = some (.owned w)) ∧
      ((∀ i, p.steps.getLast? ≠ some (.measure i)) → ∀ t, c.body.placeTy c.tc p = some t →
        holdsFitExcept c.tc s t W gone = true) := by
  subst cells
  have plain := RowTail.fresh_noDeref fresh
  have free : ∀ {q : Place}, q.covers W = true → (exemptUnder q gone).contains [] = false := by
    intro q hq
    refine Bool.eq_false_iff.mpr fun bad => ?_
    obtain ⟨g, hg, cover⟩ := RowHeldFit.covers_of_exempt bad
    have bad := ov_covers_trans cover hq
    rw [beside g hg] at bad
    cases bad
  unfold RowEdit.fresh at fresh
  rw [RowTail.resolve_split] at fresh
  cases begin_ : RowTail.startSel c (formationStore entry s act p.root) act refs p with
  | none =>
    rw [begin_, FormedFit.fold_none] at fresh
    cases fresh
  | some z0 =>
    rw [begin_] at fresh
    have goods := start z0 begin_ plain
    have no : ∀ t w, StepR.part t w ∉ (writtenSteps c p).2 := by
      intro t w bad
      have : namesPart p = true := List.any_eq_true.mpr ⟨_, written_sub bad, rfl⟩
      rw [parts] at this
      cases this
    have walk : ∀ (ss : List (StepR Ty)) {z : Sel}, (∀ x ∈ ss, x ∈ (writtenSteps c p).2) →
        ss.foldl (fun o a => o.bind fun x => RowEdit.freshStep c.tc val s rt x a) (some z0) = some z →
        (∃ T, rt W.root = some T) → ∀ d ∈ z.places, d.covers W = true → K W.root ∧ Way c.tc s rt gone W d :=
      fun ss _ sub h rooted => walk_way law beside ss (fun t w m => no t w (sub _ m)) goods h rooted
    by_cases last : ∃ i, p.steps.getLast? = some (.measure i)
    · obtain ⟨i, last⟩ := last
      obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp (RowShape.measure_written (c := c) last)
      rw [hys, List.foldl_append] at fresh
      simp only [List.foldl_cons, List.foldl_nil] at fresh
      obtain ⟨z, hz, one⟩ := Option.bind_eq_some_iff.mp fresh
      have goods := walk ys (fun x hx => by rw [hys]; exact List.mem_append_left _ hx) hz
      unfold RowEdit.freshStep at one
      split at one
      · rename_i parent
        unfold formationStep at one
        split at one
        · cases z with
          | one q =>
            obtain ⟨S, hS, known⟩ := any_witness parent
            simp only [selStep, Option.some.injEq] at one
            subst one
            obtain rfl := List.mem_singleton.mp mem
            have above := ov_covers_below q [i]
            obtain ⟨T, hT⟩ := RowFormedStep.PlaceAt.rooted (q := q) (Or.inl (RowEdit.storage_facts hS).1)
            obtain ⟨under, way⟩ := goods ⟨T, hT⟩ q (List.mem_singleton_self q) above
            rcases way with good | ⟨Z, v, placed, good, over, ne, low⟩
            · have there := word_there good (free above) hS known
              exact ⟨under, there.1, there.2, owned_part there.2, fun nm => (nm i last).elim⟩
            · rcases cover_one low with back | rfl
              · exact (ne (covers_antisymm over back)).elim
              · obtain ⟨there, fit⟩ := FormedFit.good_at good placed
                have full := RowHeldFit.holds_of_fit fit (free low)
                exact ⟨under, there, full, owned_part full, fun nm => (nm i last).elim⟩
          | elems b es => simp [selStep] at one
        · cases one
      · cases one
    · have nm : ∀ i, p.steps.getLast? ≠ some (.measure i) := fun i h => last ⟨i, h⟩
      have some_ : ∃ t, c.body.placeTy c.tc p = some t := by
        cases ht : c.body.placeTy c.tc p with
        | some t => exact ⟨t, rfl⟩
        | none =>
          unfold RowEdit.editTyped at typed
          split at typed <;> split at typed <;> first
            | exact absurd ‹_› (nm _)
            | simp [ht] at typed
      obtain ⟨t, ht⟩ := some_
      have ta := RowShape.edit_placed typed nm ht
      rw [at_] at ta
      obtain ⟨under, way⟩ := walk _ (fun _ h => h) fresh ta.rooted W mem (ov_covers_refl W)
      have good : FormedFit.Good c.tc s rt gone W := by
        rcases way with good | ⟨Z, _, _, _, over, ne, low⟩
        · exact good
        · exact (ne (covers_antisymm over low)).elim
      obtain ⟨there, fit⟩ := FormedFit.good_at good ta
      obtain ⟨w, get, _⟩ := holdsFit_get fit (free (ov_covers_refl W))
      refine ⟨under, there, RowHeldFit.holds_of_fit fit (free (ov_covers_refl W)), ⟨w, get⟩, fun _ t' ht' => ?_⟩
      obtain rfl := Option.some.inj (ht.symm.trans ht')
      exact fit

end Store

/-! ## What a store holds of an activation's bindings -/

theorem own_decl {Ty : Type} {b : Body Ty} {x : String} (own : b.isOwn x = true) :
    ∃ t, b.decl? x = some (t, .own) := by
  unfold Body.isOwn at own
  cases hd : b.decl? x with
  | none => simp [hd] at own
  | some d =>
    obtain ⟨t, md⟩ := d
    simp [hd] at own
    exact ⟨t, by rw [own]⟩

/-- A live own-mode binding fits its declared type. -/
theorem live_fit {Ty : Type} {tc : TypeCells Ty} {s : Store} {b : Body Ty} {act : ActId} {a : AState Ty}
    (fits : liveFit tc s b act [] a = true) {x : String} (live : x ∈ a.live) {t : Ty}
    (decl : b.decl? x = some (t, .own)) : holdsFitExcept tc s t (Place.binding act x) [] = true := by
  unfold liveFit at fits
  have here := List.all_eq_true.mp fits x live
  simpa only [decl] using here

/-- The place of an access whose static access is of a whole binding. -/
theorem at_binding {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {entry now : Store} {act : ActId}
    {dests : List Place} {acc : Access} {sa : SAccess Ty}
    (matched : accessMatches tc val entry now act dests acc sa = true) {x : String}
    (locs : sa.locs = [bindingLoc x]) : acc.place = Place.binding act x := by
  simp only [accessMatches, Bool.and_eq_true] at matched
  have located := matched.2
  rw [locs] at located
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true] at located
  exact RowTail.bindingLoc_place located.1

/-- The root of a binding of the activation on top of the stack `f :: rest` has
a type only where the body declares it own. -/
theorem decl_of_type {P Ty : Type} {prog : OwnProgram Ty} {nodeOf : P → Option (Nat × Nat)} {f : Frame P}
    {rest : List (Frame P)} {fn j : Nat} {b : Body Ty} (point : nodeOf f.point = some (fn, j))
    (body : prog[fn]? = some b) {u : Store} {x : String} {t : Ty}
    (ty : stackRootTy prog nodeOf (f :: rest) u (.binding f.act x) = some t) : b.decl? x = some (t, .own) := by
  simp only [stackRootTy, List.find?_cons, beq_self_eq_true, point, body, Option.bind_some] at ty
  cases hd : b.decl? x with
  | none => simp [hd] at ty
  | some d =>
    obtain ⟨t', md⟩ := d
    cases md with
    | own =>
      simp only [hd, Option.some.injEq] at ty
      rw [ty]
    | ref => simp [hd] at ty

/-! ## The reads of a place -/

/-- The selection the reference variable `x` holds for a resolution: the one an
earlier binding of the node gave it (`refs`), or else the store's. -/
def heldSel (s : Store) (act : ActId) (refs : List (String × Option Sel)) (x : String) : Option Sel :=
  match refs.lookup x with
  | some sel => sel
  | none => (s.root? (.binding act x)).bind Held.sel?

/-- `x` is a reference variable a map's key in `p` is read through. -/
def KeyRef {Ty : Type} (c : Ctx Ty) (p : RPlace Ty) (x : String) : Prop :=
  ∃ i, .key i ∈ (writtenSteps c p).2 ∧ c.body.keyVar? i = some x ∧ holderOf c (keyPlace x) = some x

theorem KeyRef.holder {Ty : Type} {c : Ctx Ty} {p : RPlace Ty} {x : String} (h : KeyRef c p x) :
    holderOf c (keyPlace x) = some x := by
  obtain ⟨_, _, _, through⟩ := h
  exact through

/-- `x` is a reference variable the reads of `p` go through: the one `p` goes
through itself, or one a map's key in it is read through. -/
def Through {Ty : Type} (c : Ctx Ty) (p : RPlace Ty) (x : String) : Prop :=
  holderOf c p = some x ∨ KeyRef c p x

section Keys
variable {Ty : Type} [DecidableEq Ty] {c : Ctx Ty} {a : AState Ty} {p : RPlace Ty}

/-- The judgment of the keys a place reads leaves each reference they are read
through valid. -/
theorem keys_valid (ok : keyRejection c a p = none) : ∀ x, KeyRef c p x → FirstEvent.Valid a.holders x := by
  rintro x ⟨i, step, var, through⟩
  have key : (c.body.keyVar? i).bind (fun k => placeRejection c a (keyPlace k)) = none :=
    List.findSome?_eq_none_iff.mp ok (.key i) step
  rw [var] at key
  have none_ : keyRejection c a (keyPlace x) = none := by
    unfold keyRejection
    rw [key_below through]
    rfl
  exact (FirstEvent.access (Option.or_eq_none_iff.mpr ⟨key, none_⟩)).1 x through

theorem access_keys (ok : accessRejection c a p = none) : ∀ x, KeyRef c p x → FirstEvent.Valid a.holders x :=
  keys_valid (Option.or_eq_none_iff.mp ok).2

theorem formation_keys (ok : formationRejection c a p = none) : ∀ x, KeyRef c p x → FirstEvent.Valid a.holders x := by
  unfold formationRejection at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  · exact access_keys (by assumption)

/-- The place of a key's bytes is ready where the reference they are read
through is valid. -/
theorem key_ready {x : String} (through : holderOf c (keyPlace x) = some x) (valid : FirstEvent.Valid a.holders x) :
    FirstEvent.Ready c a (keyPlace x) := by
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · obtain rfl := Option.some.inj (through.symm.trans hy)
    exact valid
  · rw [FirstEvent.no_owner (c := c) (p := keyPlace x) (by rw [through]; simp)] at hy
    cases hy

end Keys

/-- What the store `s` holds of what the reads of the place `p` use, and of
nothing else. The own-mode binding or the constant `p` is rooted at is sound,
where it has a type, but at the places `gone` that earlier accesses emptied. The
reference variable `p` goes through holds a value, and each place it selects
above the place `W` accessed is on the way there. Each binding a subscript of
`p` is captured from holds a value.
Nothing is said of the bytes a map's key selects (`resolved_there`). -/
structure Ground {Ty : Type} [DecidableEq Ty] (c : Ctx Ty) (s : Store) (rt : Root → Option Ty) (act : ActId)
    (refs : List (String × Option Sel)) (gone : List Place) (W : Place) (p : RPlace Ty) : Prop where
  own : ∀ x t, p.root = .binding x → rt (.binding act x) = some t → c.body.isOwn x = true
  root : ∀ x, ownRoot c p = some x → Sound c.tc s rt gone (Place.binding act x)
  constant : ∀ x, p.root = .constant x → Sound c.tc s rt gone ⟨.constant x, []⟩
  held : ∀ x, holderOf c p = some x →
    s.placeExists (Place.binding act x) = true ∧ s.holds (Place.binding act x) = true
  selected : ∀ x, holderOf c p = some x → ∀ z, heldSel s act refs x = some z →
    ∀ d ∈ z.places, d.covers W = true → OnWay c.tc s rt gone W d
  syms : ∀ e ∈ p.steps, ∀ i ∈ e.syms, ∀ y, c.body.syms.find? (·.1 == i) = some y →
    s.placeExists (Place.binding act y.2) = true ∧ s.holds (Place.binding act y.2) = true

/-- The roots of what is reached from the place `p` or through one of the
reference variables `via`: a binding of the activation, the constant `p`
names, or the root of a place such a variable selects. -/
def OriginBy {Ty : Type} (via : String → Prop) (s : Store) (act : ActId) (refs : List (String × Option Sel))
    (p : RPlace Ty) (r : Root) : Prop :=
  (∃ x, r = .binding act x) ∨ (∃ x, p.root = .constant x ∧ r = .constant x) ∨
    ∃ x z, via x ∧ heldSel s act refs x = some z ∧ ∃ d ∈ z.places, r = d.root

/-- The roots the reads of the place `p` are under. -/
abbrev Origin {Ty : Type} (c : Ctx Ty) (s : Store) (act : ActId) (refs : List (String × Option Sel)) (p : RPlace Ty)
    (r : Root) : Prop :=
  OriginBy (Through c p) s act refs p r

/-- The roots the place `p` itself is under. -/
abbrev OwnOrigin {Ty : Type} (c : Ctx Ty) (s : Store) (act : ActId) (refs : List (String × Option Sel)) (p : RPlace Ty)
    (r : Root) : Prop :=
  OriginBy (fun x => holderOf c p = some x) s act refs p r

theorem OriginBy.origin {Ty : Type} {c : Ctx Ty} {s : Store} {act : ActId} {refs : List (String × Option Sel)}
    {p : RPlace Ty} {r : Root} (h : OwnOrigin c s act refs p r) : Origin c s act refs p r :=
  h.imp_right (.imp_right fun ⟨x, z, through, rest⟩ => ⟨x, z, .inl through, rest⟩)

/-- The place `q` of a read of `p` exists, holds a value and has a root
`Origin` names. -/
def There {Ty : Type} (c : Ctx Ty) (s : Store) (act : ActId) (refs : List (String × Option Sel)) (p : RPlace Ty)
    (q : Place) : Prop :=
  Origin c s act refs p q.root ∧ s.placeExists q = true ∧ s.holds q = true

section Reads
variable {Ty : Type} [DecidableEq Ty] {c : Ctx Ty} {a : AState Ty} {p : RPlace Ty} {sa : SAccess Ty} {s : Store}
  {rt : Root → Option Ty} {act : ActId} {gone : List Place} {W : Place}

/-- Whether an access is the read of a byte of a map's key. -/
def KeyByte (sa : SAccess Ty) : Prop := ∃ k i n, sa.key = some ⟨k, i, some n⟩

/-- The places the resolution of `p` starts from are on the way to `W`. -/
theorem start_good {refs : List (String × Option Sel)} (ground : Ground c s rt act refs gone W p)
    (plain : holderOf c p = none → .deref ∉ p.steps)
    (root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x) {entry : Store} {z : Sel}
    (start : RowTail.startSel c (formationStore entry s act p.root) act refs p = some z) :
    ∀ d ∈ z.places, d.covers W = true → OwnOrigin c s act refs p d.root ∧ OnWay c.tc s rt gone W d := by
  intro d hd above
  cases through : holderOf c p with
  | some x =>
    obtain ⟨_, hroot, _⟩ := RowTail.holder_some through
    have held : heldSel s act refs x = some z := by
      rw [hroot] at start
      simp only [RowTail.startSel, through] at start
      exact start
    exact ⟨.inr (.inr ⟨x, z, through, held, d, hd, rfl⟩), ground.selected x through z held d hd above⟩
  | none =>
    have start := start_root through start
    rcases root with ⟨x, hx⟩ | ⟨x, hx⟩
    · rw [hx] at start
      obtain rfl : Sel.one (Place.binding act x) = z := Option.some.inj start
      rw [List.mem_singleton.mp hd]
      refine ⟨.inl ⟨x, rfl⟩, .inl fun typed off => ?_⟩
      obtain ⟨u, ty⟩ := typed
      have ty : rt (.binding act x) = some u := ty
      have own : ownRoot c p = some x := by simp [ownRoot, hx, ground.own x u hx ty, plain through]
      exact ground.root x own ⟨u, ty⟩ off
    · rw [hx] at start
      obtain rfl : Sel.one ⟨.constant x, []⟩ = z := Option.some.inj start
      rw [List.mem_singleton.mp hd]
      exact ⟨.inr (.inl ⟨x, hx, rfl⟩), .inl (ground.constant x hx)⟩

/-- The read of a byte of a map's key is at a place the key's reference
selects. -/
theorem key_there {val : Valuation} {entry : Store} {acc : Access} {prior : List RowEvent}
    {i : Sym} {k : String} {n : Nat}
    (step : .key i ∈ (writtenSteps c p).2) (var : c.body.keyVar? i = some k)
    {kind : AccessKind} {locs : List (Loc Ty)} {mark : Bool}
    (held : accessHeld c val entry s rt act prior acc ⟨kind, locs, mark, none, some ⟨k, i, some n⟩⟩ = true) :
    ∃ z, KeyRef c p k ∧ RowEdit.fresh c val entry s rt act (boundSoFar act prior) (keyPlace k) = some z ∧
      heldSel s act (boundSoFar act prior) k = some z ∧ acc.place ∈ z.places := by
  simp only [accessHeld, Option.all_some] at held
  unfold keyHeld at held
  dsimp only at held
  cases fresh : RowEdit.fresh c val entry s rt act (boundSoFar act prior) (keyPlace k) with
  | none => simp [fresh] at held
  | some z =>
    cases z with
    | one q => simp [fresh] at held
    | elems b es =>
      simp only [fresh] at held
      obtain ⟨w, _, held⟩ := any_witness held
      have mem : acc.place ∈ es := List.mem_of_getElem? (beq_iff_eq.mp (Bool.and_eq_true_iff.mp held).1)
      have plain := RowTail.fresh_noDeref fresh
      have through : holderOf c (keyPlace k) = some k := by
        cases h : holderOf c (keyPlace k) with
        | none =>
          rw [written_none h] at plain
          exact absurd (List.mem_singleton_self _) plain
        | some r =>
          have root : SRoot.binding k = SRoot.binding r := (RowTail.holder_some h).2.1
          cases root
          rfl
      have chosen := fresh
      unfold RowEdit.fresh at chosen
      rw [RowTail.resolve_split, key_below through, List.foldl_nil] at chosen
      simp only [RowTail.startSel, through] at chosen
      exact ⟨_, ⟨i, step, var, through⟩, rfl, chosen, mem⟩

/-- Each read of a place's resolution is at a place that exists and holds a
value, where no descriptor word it reads is at or under a place of `gone`, and
where the place of a key's byte is there (`bytes`). -/
theorem resolved_there (law : LawfulCells c.tc) {kw : KeyWidths} {val : Valuation} {entry : Store}
    {dests : List Place} {acc : Access} {prior : List RowEvent}
    (ground : ¬ KeyByte sa → Ground c s rt act (boundSoFar act prior) gone acc.place p)
    (bytes : ∀ k z, KeyRef c p k →
      RowEdit.fresh c val entry s rt act (boundSoFar act prior) (keyPlace k) = some z →
      heldSel s act (boundSoFar act prior) k = some z → acc.place ∈ z.places → sa.locs = resolve a (keyPlace k) →
      s.placeExists acc.place = true ∧ s.holds acc.place = true)
    (parts : namesPart p = false) (typed : stepsTyped c.tc c.body p = true)
    (root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x)
    (beside : ∀ ls m w, sa = wordRead ls (p.take m) w → (∃ e, p.steps[m]? = some e ∧ e.isSlot = true) →
      ∀ g ∈ gone, g.covers acc.place = false)
    (mem : sa ∈ resolveAccesses kw c a p) (matched : accessMatches c.tc val entry s act dests acc sa = true)
    (held : accessHeld c val entry s rt act prior acc sa = true) :
    There c s act (boundSoFar act prior) p acc.place := by
  have bound : ∀ {x : String}, sa.locs = [bindingLoc x] →
      s.placeExists (Place.binding act x) = true ∧ s.holds (Place.binding act x) = true →
      There c s act (boundSoFar act prior) p acc.place := by
    intro x locs there
    rw [at_binding matched locs]
    exact ⟨.inl ⟨x, rfl⟩, there⟩
  have keyless : sa.key = none → ¬ KeyByte sa := by
    rintro none_ ⟨_, _, _, eq⟩
    rw [none_] at eq
    cases eq
  unfold resolveAccesses at mem
  rcases written : writtenSteps c p with ⟨d, below⟩
  have cut : d = (writtenSteps c p).1 := by rw [written]
  simp only [written] at mem
  rcases List.mem_append.mp mem with head | later
  · cases through : holderOf c p with
    | some r =>
      simp only [through, List.mem_singleton] at head
      exact bound (congrArg SAccess.locs head) ((ground (keyless (by rw [head]))).held r through)
    | none => rcases root with ⟨y, hy⟩ | ⟨y, hy⟩ <;> simp [through, hy] at head
  · obtain ⟨n, _, inside⟩ := List.mem_flatMap.mp later
    cases hs : below[n]? with
    | none => simp [hs] at inside
    | some e =>
      have ms : e ∈ p.steps := written_sub (c := c) (by rw [written]; exact List.mem_of_getElem? hs)
      have sym : ∀ i ∈ e.syms, sa ∈ symRead (Ty := Ty) c.body i →
          There c s act (boundSoFar act prior) p acc.place := by
        intro i hi h
        unfold symRead at h
        split at h
        · rename_i y x found
          have h := List.mem_singleton.mp h
          exact bound (congrArg SAccess.locs h) ((ground (keyless (by rw [h]))).syms e ms i hi _ found)
        · cases h
      have word : e.isSlot = true → ∀ ls w, sa = wordRead ls (p.take (d + n)) w →
          There c s act (boundSoFar act prior) p acc.place := by
        intro slot ls w eq
        have ground := ground (keyless (by rw [eq]; rfl))
        have beside := beside ls (d + n) w eq ⟨e, by rw [cut, written_at, written]; exact hs, slot⟩
        rw [eq] at held
        simp only [accessHeld, wordRead] at held
        split at held
        · rename_i sel fresh
          obtain ⟨within, edit⟩ := Bool.and_eq_true_iff.mp held
          have found := place_there law rfl (K := OwnOrigin c s act (boundSoFar act prior) p) beside rfl
            (cut_parts parts _ w) (fun z start _ => ?_) fresh (List.contains_iff_mem.mp within) edit
          · exact ⟨found.1.origin, found.2.1, found.2.2.1⟩
          rw [cut_start cut] at start
          exact start_good ground (no_deref typed ⟨e, ms, slot⟩) root start
        · cases held
      have words : e.isSlot = true → ∀ (q : Prop) [Decidable q] (ls : List (Loc Ty)) (u v : Nat),
          sa ∈ (if q then [wordRead ls (p.take (d + n)) u, wordRead ls (p.take (d + n)) v] else []) →
          There c s act (boundSoFar act prior) p acc.place := by
        intro slot q _ ls u v h
        split at h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h <;> exact word slot _ _ h
        · cases h
      cases e with
      | index t i =>
        simp only [hs, List.mem_append] at inside
        rcases inside with h | h
        · exact sym i (by simp [StepR.syms]) h
        · exact words rfl _ _ _ _ h
      | range t lo hi =>
        simp only [hs, List.mem_append] at inside
        rcases inside with (h | h) | h
        · exact sym lo (by simp [StepR.syms]) h
        · exact sym hi (by simp [StepR.syms]) h
        · exact words rfl _ _ _ _ h
      | page t i =>
        simp only [hs, List.mem_append, List.mem_singleton] at inside
        rcases inside with (h | h) | h
        · exact sym i (by simp [StepR.syms]) h
        · exact word rfl _ _ h
        · exact words rfl _ _ _ _ h
      | segment t i =>
        simp only [hs, List.mem_append] at inside
        rcases inside with h | h
        · exact sym i (by simp [StepR.syms]) h
        · split at h
          · exact word rfl _ _ (List.mem_singleton.mp h)
          · cases h
      | segAll t =>
        simp only [hs] at inside
        split at inside
        · exact word rfl _ _ (List.mem_singleton.mp inside)
        · cases inside
      | key i =>
        simp only [hs, keyAccesses, Body.keyVar?] at inside
        cases found : c.body.syms.find? (·.1 == i) with
        | none => simp [found] at inside
        | some y =>
          simp only [found, Option.map_some, List.mem_cons] at inside
          rcases inside with h | h
          · have plain : ¬ KeyByte sa := by
              rintro ⟨_, _, _, eq⟩
              rw [h] at eq
              cases eq
            exact bound (congrArg SAccess.locs h) ((ground plain).syms _ ms i (by simp [StepR.syms]) y found)
          · obtain ⟨_, _, eq⟩ := List.mem_map.mp h
            have locs := congrArg SAccess.locs eq.symm
            rw [← eq] at held
            obtain ⟨z, ref, fresh, sel, within⟩ := key_there (p := p) (by rw [written]; exact List.mem_of_getElem? hs)
              (by simp [Body.keyVar?, found]) held
            exact ⟨.inr (.inr ⟨_, z, .inr ref, sel, _, within, rfl⟩), bytes _ z ref fresh sel within locs⟩
      | part t w =>
        simp only [hs, List.mem_cons, List.not_mem_nil, or_false] at inside
        rcases inside with h | h | h <;> exact word rfl _ _ h
      | _ => simp [hs] at inside

/-- The access of a written place itself is at a place that exists and holds an
owned value, where it is at or under no place of `gone`, and the value fits the type
written. -/
theorem place_itself (law : LawfulCells c.tc) {val : Valuation} {entry : Store} {acc : Access} {prior : List RowEvent}
    (ground : Ground c s rt act (boundSoFar act prior) gone acc.place p)
    (beside : ∀ g ∈ gone, g.covers acc.place = false)
    (parts : namesPart p = false) (root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x)
    {kind : AccessKind} {locs : List (Loc Ty)} {mark : Bool} {key : Option KeyRead}
    (held : accessHeld c val entry s rt act prior acc ⟨kind, locs, mark, some p, key⟩ = true) :
    (OwnOrigin c s act (boundSoFar act prior) p acc.place.root ∧ s.placeExists acc.place = true ∧
      s.holds acc.place = true) ∧ (∃ w, s.get? acc.place = some (.owned w)) ∧
      ((∀ i, p.steps.getLast? ≠ some (.measure i)) → ∀ t, c.body.placeTy c.tc p = some t →
        holdsFitExcept c.tc s t acc.place gone = true) := by
  simp only [accessHeld] at held
  split at held
  · rename_i sel fresh
    obtain ⟨within, typed⟩ := Bool.and_eq_true_iff.mp held
    have found := place_there law rfl (K := OwnOrigin c s act (boundSoFar act prior) p) beside rfl parts
      (fun z start plain => ?_) fresh (List.contains_iff_mem.mp within) typed
    · exact ⟨⟨found.1, found.2.1, found.2.2.1⟩, found.2.2.2⟩
    exact start_good ground (fun through => by rwa [written_none through] at plain) root start
  · cases held

end Reads

end PlaceReads
end Kernel
