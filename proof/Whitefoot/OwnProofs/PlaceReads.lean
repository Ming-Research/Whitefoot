module

public import Whitefoot.OwnProofs.KeyOrigins
public import Whitefoot.OwnProofs.FormedFit
public import Whitefoot.OwnProofs.RowReads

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

@[expose] public section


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
    obtain ⟨_, _, rest, hr⟩ := RowOperands.holder_some through
    simp only [writtenSteps, through, hr] at h
    rw [hr]
    exact List.mem_cons_of_mem _ h

omit [DecidableEq Ty] in
/-- The steps written below a reference variable, as steps of the place. -/
theorem written_at (n : Nat) : p.steps[(writtenSteps c p).1 + n]? = (writtenSteps c p).2[n]? := by
  cases through : holderOf c p with
  | none => simp [written_none through]
  | some r =>
    obtain ⟨_, _, rest, hr⟩ := RowOperands.holder_some through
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
    obtain ⟨ref, root, rest, steps⟩ := RowOperands.holder_some through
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
    RowOperands.startSel c st act refs ((p.take (d + n)).extend [.measure w]) = RowOperands.startSel c st act refs p := by
  unfold RowOperands.startSel
  rw [cut_holder cut n w] <;> rfl

omit [DecidableEq Ty] in
/-- The resolution of a place that goes through no reference variable starts at
its root. -/
theorem start_root (through : holderOf c p = none) {st : Store} {act : ActId} {refs : List (String × Option Sel)}
    {z : Sel} (start : RowOperands.startSel c st act refs p = some z) : rootSel st act p.root = some z := by
  simpa only [RowOperands.startSel, through] using start

omit [DecidableEq Ty] in
/-- The place of a map's key has no step below the reference it is read
through. -/
theorem key_below {k : String} (through : holderOf c (keyPlace k) = some k) :
    (writtenSteps c (keyPlace k)).2 = [] := by
  unfold writtenSteps
  rw [through]
  rfl

/-- A path that selects slots has a referent step only through a reference
variable. -/
abbrev DirectSlots (c : Ctx Ty) (p : RPlace Ty) : Prop :=
  (∃ s ∈ p.steps, s.isSlot = true) → holderOf c p = none → .deref ∉ p.steps

/-- A typed slot path has a referent step only at its start, through a
reference variable. -/
theorem no_deref (typed : stepsTyped c.tc c.body p = true) : DirectSlots c p := by
  intro slot through mem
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
/-- Each descriptor word of a place that is there, no place of `gone` above it,
exists and holds a value. -/
theorem word_there (law : LawfulCells tc) {q : Place} {S : Ty} {ws : Path} {gone : List Place}
    (good : FormedFit.Good tc s rt gone q) (no : (exemptUnder q gone).contains [] = false)
    (base : RowEdit.addressTy tc s rt q = some S) (word : wordPath tc S ws = true) :
    s.placeExists (q.below ws) = true ∧ s.holds (q.below ws) = true := by
  obtain ⟨pq, fit⟩ := good.part S base
  obtain ⟨w, value, _⟩ := RowHeldFit.word_value law word fit no
  exact ⟨RowHeldFit.below_there pq value, by simp [Store.holds, value]⟩

omit [DecidableEq Ty] in
/-- The boundaries of a run of segments that is there, no place of `gone` above
it, exist and hold a value. -/
theorem bounds_there {q : Place} {S : Ty} {i : Nat} {gone : List Place} (good : FormedFit.Good tc s rt gone q)
    (no : (exemptUnder q gone).contains [] = false) (base : RowEdit.storageAt tc s rt q = some S)
    (bounds : tc.boundsPart S i = true) :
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
  simp only [TypeCells.boundsPart, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at bounds
  obtain ⟨⟨seg, map⟩, rfl⟩ := bounds
  have part : ∃ w, ps.get? Layout.bounds = some (some w) := by
    simp only [fitsF, no, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, he, map] at hf
    have shape := hf.2.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rest, eq⟩ := window_form shape
    cases eq
    obtain ⟨⟨_, _, after⟩, _⟩ := window_iff.mp shape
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
  · obtain ⟨z, ws, _, eq, path, _⟩ := wordPos_iff.mp word
    rw [eq] at whole
    exact absurd (List.append_eq_nil_iff.mp whole).2 (wordPath_ne path)

omit [DecidableEq Ty] in
/-- What is sound but at some places is sound but at more. -/
theorem Sound.mono {gone more : List Place} {q : Place} (sub : ∀ g ∈ gone, g ∈ more) (good : Sound tc s rt gone q) :
    Sound tc s rt more q := by
  intro rooted off
  obtain ⟨full, good⟩ := good rooted fun g hg => off g (sub g hg)
  exact ⟨full, fun u hu => ⟨(good.part u hu).1, holdsFit_mono sub (good.part u hu).2⟩,
    fun word => ⟨(good.word word).1, holdsFit_mono sub (good.word word).2⟩, good.occ⟩

omit [DecidableEq Ty] in
/-- A place that exists and fits what a reference selects it as, but at the
places `gone`, is sound but there: no place is both a part of a type and a
descriptor word. -/
theorem good_of_placed {q : Place} {v : Ty} (placed : RowFormedStep.PlaceAt tc s rt v q)
    (there : s.placeExists q = true) {gone : List Place} (fit : holdsFitExcept tc s v q gone = true) :
    Sound tc s rt gone q := by
  have apart : ∀ u, RowEdit.addressTy tc s rt q = some u → RowEdit.wordPos tc s rt q = true → False := by
    intro u ty word
    have no := RowHeldFit.word_covers_none word ty
    rw [ov_covers_refl] at no
    cases no
  intro _ off
  have free : (exemptUnder q gone).contains [] = false := by
    refine Bool.eq_false_iff.mpr fun hole => ?_
    obtain ⟨g, mem, above⟩ := RowHeldFit.covers_of_exempt hole
    rw [off g mem] at above
    cases above
  obtain ⟨w, get, _⟩ := holdsFit_get fit free
  have full : s.holds q = true := by simp [Store.holds, get]
  refine ⟨full, fun u hu => ?_, fun word => ?_, .inl full⟩
  · rcases placed with ty | ⟨_, word⟩
    · obtain rfl := Option.some.inj (ty.symm.trans hu)
      exact ⟨there, fit⟩
    · exact (apart u hu word).elim
  · rcases placed with ty | ⟨eq, _⟩
    · exact (apart v ty word).elim
    · rw [← eq]
      exact ⟨there, fit⟩

omit [DecidableEq Ty] in
/-- Emptying a place `W` that has a type, a whole root or a part that is
there, leaves a place that is not under it as sound as it was but at `W`. -/
theorem Sound.after {u : Store} {W q : Place} {U : Ty} (put : s.put W none = some u)
    (typed : RowEdit.addressTy tc s rt W = some U) (occ : W.path = [] ∨ ∃ w, s.get? W = some (.owned w))
    {gone : List Place} (good : Sound tc s rt gone q) : Sound tc u rt (W :: gone) q := by
  intro rooted all
  have off : W.covers q = false := all W List.mem_cons_self
  obtain ⟨full, good⟩ := good rooted fun g hg => all g (List.mem_cons_of_mem _ hg)
  have edit : RowKept.Edit s u W := .inr ⟨none, put⟩
  have safe : W.covers q = true → q.path.length ≤ W.path.length := fun h => by rw [off] at h; cases h
  have kept : ∀ v, (RowEdit.addressTy tc s rt q = some v ∨ RowEdit.wordPos tc s rt q = true) →
      s.placeExists q = true ∧ holdsFitExcept tc s v q gone = true →
      u.placeExists q = true ∧ holdsFitExcept tc u v q (W :: gone) = true := by
    rintro v here ⟨there, fit⟩
    refine ⟨edit.existsAt (RowKept.protect safe) there, ?_⟩
    have fit : holdsFitExcept tc s v q (W :: gone) = true :=
      holdsFit_mono (fun _ hd => List.mem_cons_of_mem _ hd) fit
    cases above : q.covers W with
    | false =>
      exact FitEdit.fit_of_same (StateProof.get?_put_apart put (by simp [Place.overlaps, off, above])) fit
    | true =>
      rcases here with ty | word
      · refine FitEdit.fit_edit edit (ov_covers_refl W) above List.mem_cons_self all ty typed (occ.resolve_left ?_) fit
        intro whole
        obtain ⟨root, _⟩ := ov_covers_iff.mp above
        rw [ov_covers_iff.mpr ⟨root.symm, by rw [whole]; exact List.nil_prefix⟩] at off
        cases off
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
    RowOperands.get_congr (by rw [hp]; exact root)
  have here := same q rfl
  have address : RowEdit.addressTy tc u rt' q = RowEdit.addressTy tc s rt q := by
    unfold RowEdit.addressTy
    rw [types]
    congr 1
    funext t
    exact RowEdit.route_eq ⟨q.root, []⟩ t q.path same
  have word : RowEdit.wordPos tc u rt' q = RowEdit.wordPos tc s rt q := by
    refine wordPos_congr fun p hp => ?_
    unfold RowEdit.addressTy
    rw [hp, types]
    congr 1
    funext t
    exact RowEdit.route_eq ⟨q.root, []⟩ t p.path same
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
  rcases shapes with ⟨i, _, _, rfl, _⟩ | ⟨_, _, ⟨i, rfl⟩, _⟩ | ⟨j, t, rfl, base, _⟩
  · exact (cover_one up).elim back fun h => same h.symm
  · simp only [selStep, Option.some.injEq] at sel
    subst sel
    obtain rfl := List.mem_singleton.mp hd
    exact (cover_one up).elim back fun h => same h.symm
  · rcases EntryOccupancy.cover_two up with h | rfl | h
    · exact back h
    · rcases placed with ty | ⟨_, word⟩
      · rw [RowEdit.part_untyped _ base] at ty
        cases ty
      · rw [RowEdit.part_no_word base (Nat.le_refl _)] at word
        cases word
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
to it select such places, or the length of selected entries, which is below
none of them. -/
theorem walk_way (law : LawfulCells tc) {W : Place} {gone : List Place} (beside : ∀ g ∈ gone, g.covers W = false)
    (ss : List (StepR Ty)) {z0 z : Sel} (no : ∀ t w, StepR.part t w ∉ ss)
    (goods : ∀ d ∈ z0.places, d.covers W = true → OnWay tc s rt gone W d)
    (h : ss.foldl (fun o a => o.bind fun x => RowEdit.freshStep tc val s rt x a) (some z0) = some z)
    (rooted : ∃ T, rt W.root = some T) :
    ∀ d ∈ z.places, (d.covers W = true → Way tc s rt gone W d) ∨ RowEdit.lengthPlace tc s rt d = true := by
  refine FormedFit.steps (G := fun d => d.covers W = true → Way tc s rt gone W d)
    (fun {q a z} parent bound shape sel no way d hd above =>
      way_step law beside parent bound shape sel no hd above way) ss z0 h no ?_
  intro d hd
  refine .inl fun above => ?_
  have same : W.root = d.root := (ov_covers_iff.mp above).1
  exact (goods d hd above).way beside above (same ▸ rooted)

/-- What freshly written steps reach lies under what they start from. -/
theorem fresh_reach : ∀ (ss : List (StepR Ty)) (x : Sel) {z : Sel}, .deref ∉ ss →
    ss.foldl (fun o a => o.bind fun x => RowEdit.freshStep tc val s rt x a) (some x) = some z →
    ∀ d ∈ z.reach, ∃ y ∈ x.reach, y.covers d = true
  | [], x, z, _, h => by
    obtain rfl := Option.some.inj h
    exact fun d hd => ⟨d, hd, ov_covers_refl d⟩
  | a :: ss, x, z, plain, h => by
    rw [List.foldl_cons, Option.bind_some] at h
    cases hy : RowEdit.freshStep tc val s rt x a with
    | none =>
      rw [hy, FormedFit.fold_none] at h
      cases h
    | some y =>
      rw [hy] at h
      intro d hd
      obtain ⟨w, hw, wd⟩ := fresh_reach ss y (fun m => plain (List.mem_cons_of_mem _ m)) h d hd
      have step : ovStep tc val s (some x) a = some y := by
        unfold RowEdit.freshStep formationStep at hy
        split at hy
        · split at hy
          · exact hy
          · cases hy
        · cases hy
      obtain ⟨v, hv, vw⟩ := ov_step_covers (some x) a (.inl fun e => plain (e ▸ List.mem_cons_self)) w
        (by rw [step]; exact hw)
      exact ⟨v, hv, ov_covers_trans vw wd⟩

omit [DecidableEq Ty] in
/-- A place that holds a value exists where its root does. -/
theorem under_root {W : Place} {v : Owned} (there : s.placeExists ⟨W.root, []⟩ = true)
    (value : s.get? W = some (.owned v)) : s.placeExists W = true :=
  RowHeldFit.below_there (z := ⟨W.root, []⟩) (l := W.path) there value

/-- A place resolved, at the type written or at a descriptor word, from a
selection whose places are on the way to it exists and holds an owned value, where it
is at or under no place of `gone`, and it is under a root the selection
reaches: what `K` says of those roots it says of its root. At the type written
it fits that type. The length of selected entries is under none of them, and
there may be none, so that it exists is asked of the store (`exist`). -/
theorem place_there (law : LawfulCells tc) {c : Ctx Ty} (cells : c.tc = tc) {act : ActId} {p : RPlace Ty}
    {W : Place} {sel : Sel} {acc : Access} {entry : Store} {refs : List (String × Option Sel)} {K : Root → Prop}
    {gone : List Place} (beside : ∀ g ∈ gone, g.covers W = false) (at_ : acc.place = W) (parts : namesPart p = false)
    (start : ∀ z, RowOperands.startSel c (formationStore entry s act p.root) act refs p = some z →
      .deref ∉ (writtenSteps c p).2 →
        (∀ d ∈ z.reach, K d.root) ∧ ∀ d ∈ z.places, d.covers W = true →
          RowEdit.lengthPlace tc s rt W = false → OnWay tc s rt gone W d)
    (exist : K W.root → ∀ v, s.get? W = some (.owned v) → s.placeExists W = true)
    (fresh : RowEdit.fresh c val entry s rt act refs p = some sel) (mem : W ∈ sel.places)
    (typed : RowEdit.editTyped c s rt acc p = true) :
    K W.root ∧ s.placeExists W = true ∧ s.holds W = true ∧ (∃ w, s.get? W = some (.owned w)) ∧
      ((∀ i, p.steps.getLast? ≠ some (.measure i)) → ∀ t, c.body.placeTy c.tc p = some t →
        holdsFitExcept c.tc s t W gone = true) := by
  subst cells
  have plain := RowOperands.fresh_noDeref fresh
  have free : ∀ {q : Place}, q.covers W = true → (exemptUnder q gone).contains [] = false := by
    intro q hq
    refine Bool.eq_false_iff.mpr fun bad => ?_
    obtain ⟨g, hg, cover⟩ := RowHeldFit.covers_of_exempt bad
    have bad := ov_covers_trans cover hq
    rw [beside g hg] at bad
    cases bad
  unfold RowEdit.fresh at fresh
  rw [RowOperands.resolve_split] at fresh
  cases begin_ : RowOperands.startSel c (formationStore entry s act p.root) act refs p with
  | none =>
    rw [begin_, FormedFit.fold_none] at fresh
    cases fresh
  | some z0 =>
    rw [begin_] at fresh
    obtain ⟨reached, goods⟩ := start z0 begin_ plain
    have under : K W.root := by
      obtain ⟨y, hy, cov⟩ := fresh_reach _ z0 plain fresh W (Sel.places_reach mem)
      rw [(ov_covers_iff.mp cov).1]
      exact reached y hy
    -- The length of selected entries holds its number, whatever is above it.
    cases len : RowEdit.lengthPlace c.tc s rt W with
    | true =>
      obtain ⟨_, _, _, _, _, _, value⟩ := lengthPlace_iff.mp len
      have good : FormedFit.Good c.tc s rt gone W := .of_length law len (exist under _ value)
      refine ⟨under, exist under _ value, by simp [Store.holds, value], ⟨_, value⟩, fun nm t ht => ?_⟩
      have ta := RowShape.edit_placed typed nm ht
      rw [at_] at ta
      exact (FormedFit.good_at good ta).2
    | false =>
    have goods := fun d hd above => goods d hd above len
    have no : ∀ t w, StepR.part t w ∉ (writtenSteps c p).2 := by
      intro t w bad
      have : namesPart p = true := List.any_eq_true.mpr ⟨_, written_sub bad, rfl⟩
      rw [parts] at this
      cases this
    have walk : ∀ (ss : List (StepR Ty)) {z : Sel}, (∀ x ∈ ss, x ∈ (writtenSteps c p).2) →
        ss.foldl (fun o a => o.bind fun x => RowEdit.freshStep c.tc val s rt x a) (some z0) = some z →
        (∃ T, rt W.root = some T) →
        ∀ d ∈ z.places, (d.covers W = true → Way c.tc s rt gone W d) ∨ RowEdit.lengthPlace c.tc s rt d = true :=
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
            obtain ⟨S, hS, path⟩ := measure_word parent
            simp only [selStep, Option.some.injEq] at one
            subst one
            obtain rfl := List.mem_singleton.mp mem
            have above := ov_covers_below q [i]
            obtain ⟨T, hT⟩ := RowFormedStep.PlaceAt.rooted (q := q) (Or.inl hS)
            have way := (goods ⟨T, hT⟩ q (List.mem_singleton_self q)).resolve_right (fun len => by
              cases (RowEdit.wordPos_untyped (lengthPlace_word len)).symm.trans hS) above
            rcases way with good | ⟨Z, v, placed, good, over, ne, low⟩
            · have there : s.placeExists (q.below [i]) = true ∧ s.holds (q.below [i]) = true := by
                rcases path with path | ⟨storage, bounds⟩
                · exact word_there law good (free above) hS path
                · exact bounds_there good (free above) storage bounds
              exact ⟨under, there.1, there.2, owned_part there.2, fun nm => (nm i last).elim⟩
            · rcases cover_one low with back | rfl
              · exact (ne (covers_antisymm over back)).elim
              · obtain ⟨there, fit⟩ := FormedFit.good_at good placed
                have full := RowHeldFit.holds_of_fit fit (free low)
                exact ⟨under, there, full, owned_part full, fun nm => (nm i last).elim⟩
          | elems b es =>
            simp only [selStep] at one
            split at one
            · obtain rfl := Option.some.inj one
              have eq := List.mem_singleton.mp mem
              obtain ⟨_, n, _, _, _, _, value⟩ := lengthPlace_iff.mp (measure_length parent)
              rw [← eq] at value
              exact ⟨under, exist under _ value, by simp [Store.holds, value], ⟨_, value⟩, fun nm => (nm i last).elim⟩
            · cases one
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
      have good : FormedFit.Good c.tc s rt gone W := by
        have way := (walk _ (fun _ h => h) fresh ta.rooted W mem).resolve_right (by simp [len])
        rcases way (ov_covers_refl W) with good | ⟨Z, _, _, _, over, ne, low⟩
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
  have located := matched_storage matched (matched_plain matched (by rw [locs]; simp))
  rw [locs] at located
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true] at located
  exact RowOperands.bindingLoc_place located.1

/-- The root of a binding of the activation on top of the stack `f :: rest` has
a type only where the body declares it own. -/
theorem decl_of_type {P Ty : Type} {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty} {f : Frame P}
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

/-- The reference variable `x` names a range of primitive elements, as the
subscript of a map does [OP-4]. -/
def KeyTyped {Ty : Type} (c : Ctx Ty) (x : String) : Prop :=
  ∃ t, c.body.decl? x = some (t, .ref) ∧ (c.tc.rangeElem? t).any c.tc.primitive = true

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
  have key : placeRejection c a (keyPlace x) = none :=
    key_operand_valid ok step (by simp [Body.keyOperand?, var])
  have none_ : keyRejection c a (keyPlace x) = none := by
    unfold keyRejection checkKeySteps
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
above the place `W` accessed is on the way there, unless `W` is the length of
selected entries, which holds its number whatever is above it. Each binding a subscript of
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
    ∀ d ∈ z.places, d.covers W = true → RowEdit.lengthPlace c.tc s rt W = false → OnWay c.tc s rt gone W d
  syms : ∀ e ∈ p.steps, ∀ i ∈ e.syms, ∀ y, c.body.syms.find? (·.1 == i) = some y →
    s.placeExists (Place.binding act y.2) = true ∧ s.holds (Place.binding act y.2) = true

/-- The roots of what is reached from the place `p` or through one of the
reference variables `via`: a binding of the activation, the constant `p`
names, or the root of a place the selection of such a variable reaches. -/
def OriginBy {Ty : Type} (via : String → Prop) (s : Store) (act : ActId) (refs : List (String × Option Sel))
    (p : RPlace Ty) (r : Root) : Prop :=
  (∃ x, r = .binding act x) ∨ (∃ x, p.root = .constant x ∧ r = .constant x) ∨
    ∃ x z, via x ∧ heldSel s act refs x = some z ∧ ∃ d ∈ z.reach, r = d.root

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
def KeyByte (sa : SAccess Ty) : Prop := ∃ k i n, sa.subject = some (.key ⟨k, i, some n⟩)

/-- What the resolution of `p` starts from is under the roots `OwnOrigin` names,
and its places above `W` are on the way there. -/
theorem start_good {refs : List (String × Option Sel)} (ground : Ground c s rt act refs gone W p)
    (plain : holderOf c p = none → .deref ∉ p.steps)
    (root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x) {entry : Store} {z : Sel}
    (start : RowOperands.startSel c (formationStore entry s act p.root) act refs p = some z) :
    (∀ d ∈ z.reach, OwnOrigin c s act refs p d.root) ∧
      ∀ d ∈ z.places, d.covers W = true → RowEdit.lengthPlace c.tc s rt W = false → OnWay c.tc s rt gone W d := by
  cases through : holderOf c p with
  | some x =>
    obtain ⟨_, hroot, _⟩ := RowOperands.holder_some through
    have held : heldSel s act refs x = some z := by
      rw [hroot] at start
      simp only [RowOperands.startSel, through] at start
      exact start
    exact ⟨fun d hd => .inr (.inr ⟨x, z, through, held, d, hd, rfl⟩),
      ground.selected x through z held⟩
  | none =>
    have start := start_root through start
    rcases root with ⟨x, hx⟩ | ⟨x, hx⟩
    · rw [hx] at start
      obtain rfl : Sel.one (Place.binding act x) = z := Option.some.inj start
      refine ⟨fun d hd => .inl ⟨x, by rw [List.mem_singleton.mp hd]; rfl⟩, fun d hd _ _ => ?_⟩
      rw [List.mem_singleton.mp hd]
      refine .inl fun typed off => ?_
      obtain ⟨u, ty⟩ := typed
      have ty : rt (.binding act x) = some u := ty
      have own : ownRoot c p = some x := by simp [ownRoot, hx, ground.own x u hx ty, plain through]
      exact ground.root x own ⟨u, ty⟩ off
    · rw [hx] at start
      obtain rfl : Sel.one ⟨.constant x, []⟩ = z := Option.some.inj start
      refine ⟨fun d hd => .inr (.inl ⟨x, hx, by rw [List.mem_singleton.mp hd]⟩), fun d hd _ _ => ?_⟩
      rw [List.mem_singleton.mp hd]
      exact .inl (ground.constant x hx)

/-- The read of a byte of a map's key is at a place the key's reference
selects. -/
theorem key_there {val : Valuation} {entry : Store} {acc : Access} {prior : List RowEvent}
    {i : Sym} {k : String} {n : Nat}
    (step : .key i ∈ (writtenSteps c p).2) (var : c.body.keyVar? i = some k)
    {kind : AccessKind} {locs : List (Loc Ty)} {mark : Bool}
    (held : accessHeld c val entry s rt act prior acc ⟨kind, locs, mark, none, some (.key ⟨some k, i, some n⟩)⟩ = true) :
    ∃ b es, KeyRef c p k ∧
      RowEdit.fresh c val entry s rt act (boundSoFar act prior) (keyPlace k) = some (.elems b es) ∧
      heldSel s act (boundSoFar act prior) k = some (.elems b es) ∧ acc.place ∈ es := by
  simp only [accessHeld, Option.all_some] at held
  unfold keyHeld KeyRead.selection at held
  dsimp only [KeyRead.operand?, Option.bind_some] at held
  cases fresh : RowEdit.fresh c val entry s rt act (boundSoFar act prior) (keyPlace k) with
  | none => simp [fresh] at held
  | some z =>
    cases z with
    | one q => simp [fresh] at held
    | elems b es =>
      simp only [fresh] at held
      obtain ⟨w, _, held⟩ := any_witness held
      have mem : acc.place ∈ es := List.mem_of_getElem? (beq_iff_eq.mp (Bool.and_eq_true_iff.mp held).1)
      have plain := RowOperands.fresh_noDeref fresh
      have through : holderOf c (keyPlace k) = some k := by
        cases h : holderOf c (keyPlace k) with
        | none =>
          rw [written_none h] at plain
          exact absurd (List.mem_singleton_self _) plain
        | some r =>
          have root : SRoot.binding k = SRoot.binding r := (RowOperands.holder_some h).2.1
          cases root
          rfl
      have chosen := fresh
      unfold RowEdit.fresh at chosen
      rw [RowOperands.resolve_split, key_below through, List.foldl_nil] at chosen
      simp only [RowOperands.startSel, through] at chosen
      exact ⟨b, es, ⟨i, step, var, through⟩, rfl, chosen, mem⟩

/-- Each read of a place's resolution is at a place that exists and holds a
value, where no descriptor word it reads is at or under a place of `gone`, and
where the place of a key's byte is there (`bytes`). -/
theorem resolved_there (law : LawfulCells c.tc) {kw : ReadWidths} {val : Valuation} {entry : Store}
    {dests : List Place} {acc : Access} {prior : List RowEvent}
    (ground : ¬ KeyByte sa → Ground c s rt act (boundSoFar act prior) gone acc.place p)
    (bytes : ∀ k b es, KeyRef c p k →
      RowEdit.fresh c val entry s rt act (boundSoFar act prior) (keyPlace k) = some (.elems b es) →
      heldSel s act (boundSoFar act prior) k = some (.elems b es) → acc.place ∈ es →
      sa.locs = resolve a (keyPlace k) → s.placeExists acc.place = true ∧ s.holds acc.place = true)
    (roots : RootsExist s) (parts : namesPart p = false) (direct : DirectSlots c p)
    (root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x)
    (beside : ∀ ls m w, sa = wordRead ls (p.take m) w → (∃ e, p.steps[m]? = some e ∧ e.isSlot = true) →
      ∀ g ∈ gone, g.covers acc.place = false)
    (mem : sa ∈ resolveWithKeys (keyAccesses kw c.body a) c a p) (matched : accessMatches c.tc val entry s act dests acc sa = true)
    (held : accessHeld c val entry s rt act prior acc sa = true) :
    There c s act (boundSoFar act prior) p acc.place := by
  have bound : ∀ {x : String}, sa.locs = [bindingLoc x] →
      s.placeExists (Place.binding act x) = true ∧ s.holds (Place.binding act x) = true →
      There c s act (boundSoFar act prior) p acc.place := by
    intro x locs there
    rw [at_binding matched locs]
    exact ⟨.inl ⟨x, rfl⟩, there⟩
  have keyless : sa.subject = none → ¬ KeyByte sa := by
    rintro none_ ⟨_, _, _, eq⟩
    rw [none_] at eq
    cases eq
  unfold resolveWithKeys at mem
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
          obtain ⟨within, edit⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp held).1
          have found := place_there law rfl (K := OwnOrigin c s act (boundSoFar act prior) p) beside rfl
            (cut_parts parts _ w) (fun z start _ => ?_) (fun _ _ get => RowFormedStep.value_exists roots get) fresh
            (List.contains_iff_mem.mp within) edit
          · exact ⟨found.1.origin, found.2.1, found.2.2.1⟩
          rw [cut_start cut] at start
          exact start_good ground (direct ⟨e, ms, slot⟩) root start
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
            obtain ⟨b, es, ref, fresh, sel, within⟩ := key_there (p := p) (by rw [written]; exact List.mem_of_getElem? hs)
              (by simp [Body.keyVar?, found]) held
            exact ⟨.inr (.inr ⟨_, .elems b es, .inr ref, sel, _, Sel.places_reach within, rfl⟩),
              bytes _ b es ref fresh sel within locs⟩
      | part t w =>
        simp only [hs, List.mem_cons, List.not_mem_nil, or_false] at inside
        rcases inside with h | h | h <;> exact word rfl _ _ h
      | _ => simp [hs] at inside

/-- The access of a written place itself is at a place that exists and holds an
owned value, where it is at or under no place of `gone`, and the value fits the type
written. -/
theorem place_itself (law : LawfulCells c.tc) {val : Valuation} {entry : Store} {acc : Access} {prior : List RowEvent}
    (ground : Ground c s rt act (boundSoFar act prior) gone acc.place p) (roots : RootsExist s)
    (beside : ∀ g ∈ gone, g.covers acc.place = false)
    (parts : namesPart p = false) (root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x)
    {kind : AccessKind} {locs : List (Loc Ty)} {mark : Bool} {key : Option (Subject Ty)}
    (held : accessHeld c val entry s rt act prior acc ⟨kind, locs, mark, some p, key⟩ = true) :
    (OwnOrigin c s act (boundSoFar act prior) p acc.place.root ∧ s.placeExists acc.place = true ∧
      s.holds acc.place = true) ∧ (∃ w, s.get? acc.place = some (.owned w)) ∧
      ((∀ i, p.steps.getLast? ≠ some (.measure i)) → ∀ t, c.body.placeTy c.tc p = some t →
        holdsFitExcept c.tc s t acc.place gone = true) := by
  simp only [accessHeld] at held
  split at held
  · rename_i sel fresh
    obtain ⟨within, typed⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp held).1
    have found := place_there law rfl (K := OwnOrigin c s act (boundSoFar act prior) p) beside rfl parts
      (fun z start plain => ?_) (fun _ _ get => RowFormedStep.value_exists roots get) fresh
      (List.contains_iff_mem.mp within) typed
    · exact ⟨⟨found.1, found.2.1, found.2.2.1⟩, found.2.2.2⟩
    exact start_good ground (fun through => by rwa [written_none through] at plain) root start
  · cases held

end Reads

end PlaceReads
end Kernel

namespace Kernel.PlaceReads
variable {T : Type} [DecidableEq T] {c : Ctx T} {a : AState T} {p : RPlace T}
  {s entry : Store} {rt : Root → Option T} {act : ActId} {gone : List Place}
  {val : Valuation} {refs : List (String × Option Sel)} {W : Place}

theorem direct_there (law : LawfulCells c.tc)
    (ground : Ground c s rt act refs gone W p)
    (beside : ∀ g ∈ gone, g.covers W = false)
    (parts : namesPart p = false) (root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x)
    {b : RunBase} {es : List Place}
    (fresh : RowEdit.fresh c val entry s rt act refs p = some (.elems b es))
    (mem : W ∈ es) {t : T} (typed : RowEdit.addressTy c.tc s rt W = some t) :
    OwnOrigin c s act refs p W.root ∧ s.placeExists W = true ∧ s.holds W = true := by
  have plain := RowOperands.fresh_noDeref fresh
  unfold RowEdit.fresh at fresh
  rw [RowOperands.resolve_split] at fresh
  cases start : RowOperands.startSel c (formationStore entry s act p.root) act refs p with
  | none => rw [start, FormedFit.fold_none] at fresh; cases fresh
  | some z =>
    rw [start] at fresh
    obtain ⟨reached, goods⟩ := start_good ground (fun h => by rwa [written_none h] at plain) root start
    have inside : W ∈ (Sel.elems b es).places := mem
    have under : OwnOrigin c s act refs p W.root := by
      obtain ⟨y, hy, cov⟩ := fresh_reach _ z plain fresh W (Sel.places_reach inside)
      rw [(ov_covers_iff.mp cov).1]
      exact reached y hy
    have no : ∀ t w, StepR.part t w ∉ (writtenSteps c p).2 := by
      intro t w bad
      have : namesPart p = true := List.any_eq_true.mpr ⟨_, written_sub bad, rfl⟩
      rw [parts] at this
      cases this
    have len : RowEdit.lengthPlace c.tc s rt W = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      cases (RowEdit.wordPos_untyped (lengthPlace_word yes)).symm.trans typed
    have placed : RowFormedStep.PlaceAt c.tc s rt t W := .inl typed
    have way := (walk_way law beside _ no (fun d hd above => goods d hd above len)
      fresh placed.rooted W inside).resolve_right (by simp [len])
    have good : FormedFit.Good c.tc s rt gone W := by
      rcases way (ov_covers_refl W) with good | ⟨Z, _, _, _, over, ne, low⟩
      · exact good
      · exact (ne (covers_antisymm over low)).elim
    obtain ⟨there, fit⟩ := good.part t typed
    refine ⟨under, there, RowHeldFit.holds_of_fit fit ?_⟩
    apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨g, hg, cover⟩ := RowHeldFit.covers_of_exempt bad
    rw [beside g hg] at cover
    cases cover

end Kernel.PlaceReads

namespace Kernel.PlaceReads
variable {T : Type} [DecidableEq T] {tc : TypeCells T} {s : Store} {rt : Root → Option T}
  {val : Valuation} {z : Sel} {b : RunBase} {es : List Place}

private theorem range_storage {step : StepR T} {t : T} (base : step.baseTy? = some t)
    (last : RowEdit.freshStep tc val s rt z step = some (.elems b es)) :
    ∃ u, RowEdit.storageAt tc s rt b = some u := by
  unfold RowEdit.freshStep at last
  split at last
  case isFalse => cases last
  rename_i parent
  unfold formationStep at last
  split at last
  case isFalse => cases last
  have plain : step ≠ .deref := by rintro rfl; cases base
  have slot : RowEdit.slotBase tc s rt z step = true := by
    cases step <;> cases base <;> cases z <;> exact parent
  cases z with
  | one q =>
    rcases ov_one_shape (tc := tc) (val := val) (st := s) q step plain with h | ⟨_,_,h⟩ | ⟨_,_,h,_⟩ <;>
      rw [h] at last <;> cases last
    exact ⟨t, by cases step <;> simp_all [StepR.baseTy?, RowEdit.slotBase]⟩
  | elems r xs =>
    rcases ov_elems_shape (tc := tc) (val := val) (st := s) r xs step plain with h | ⟨_,_,h⟩ |
      ⟨_,_,h⟩ | ⟨_,_,h⟩ <;> rw [h] at last <;> cases last
    cases h : RowEdit.storageAt tc s rt b with
    | some u => exact ⟨u,rfl⟩
    | none => cases step <;> simp_all [StepR.baseTy?, RowEdit.slotBase]

theorem direct_address {c : Ctx T} {p : RPlace T} {entry : Store} {act : ActId}
    {refs : List (String × Option Sel)}
    (range : p.formsRange = true)
    (sibs : SibsO (RowOperands.startSel c (formationStore entry s act p.root) act refs p))
    (fresh : RowEdit.fresh c val entry s rt act refs p = some (.elems b es)) :
    ∃ e, ∀ w ∈ es, RowEdit.addressTy c.tc s rt w = some e := by
  have base : ∃ step t, (writtenSteps c p).2.getLast? = some step ∧ step.baseTy? = some t := by
    unfold RPlace.formsRange at range
    have last : (writtenSteps c p).2.getLast? = p.steps.getLast? := by
      cases through : holderOf c p with
      | none => rw [written_none through]
      | some r =>
        obtain ⟨_, _, rest, hr⟩ := RowOperands.holder_some through
        cases rest <;> simp [writtenSteps, through, hr] at range ⊢
    rw [last]
    split at range <;> first | contradiction | exact ⟨_,_,by assumption,rfl⟩
  obtain ⟨step,t,last,ty⟩ := base
  obtain ⟨pre,eq⟩ := List.getLast?_eq_some_iff.mp last
  unfold RowEdit.fresh at fresh
  rw [RowOperands.resolve_split, eq, List.foldl_append, List.foldl_cons, List.foldl_nil] at fresh
  obtain ⟨z,hz,one⟩ := Option.bind_eq_some_iff.mp fresh
  have keep : ∀ (xs : List (StepR T)) (start : Option Sel), SibsO start →
      SibsO (xs.foldl (fun o a => o.bind fun y => RowEdit.freshStep c.tc val s rt y a) start) := by
    intro xs
    induction xs with
    | nil => exact fun _ h => h
    | cons x xs ih =>
      intro start ok
      apply ih
      cases start with
      | none => trivial
      | some y =>
        simp only [Option.bind_some]
        cases h : RowEdit.freshStep c.tc val s rt y x with
        | none => trivial
        | some _ => exact RowEdit.fresh_slots ok h
  have init := keep pre _ sibs
  rw [hz] at init
  obtain ⟨u,storage⟩ := range_storage ty one
  obtain ⟨e,el⟩ := (RowEdit.storage_facts storage).2.2
  exact ⟨e,RowEdit.slot_types storage el (RowEdit.fresh_slots init one)⟩

end Kernel.PlaceReads

namespace Kernel.PlaceReads
variable {T : Type} [DecidableEq T] {c : Ctx T} {p : RPlace T}
  {s entry : Store} {rt : Root → Option T} {act : ActId} {gone : List Place}
  {val : Valuation} {prior : List RowEvent} {acc : Access}

theorem direct_forms_range {tc : TypeCells T} {body : Body T} {i : Sym}
    (ordered : directKeysOrdered tc body [] body.directKeys = true)
    (defn : (i,p) ∈ body.directKeys) : p.formsRange = true := by
    suffices ∀ defs pre, directKeysOrdered tc body pre defs = true →
        (i,p) ∈ defs → p.formsRange = true from this _ _ ordered defn
    intro defs
    induction defs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨j,q⟩ := x
      intro pre h m
      simp only [directKeysOrdered, Bool.and_eq_true] at h
      rcases List.mem_cons.mp m with e | m
      · cases e
        have check := h.1.1.2
        simp only [directByteRange, Bool.and_eq_true] at check
        exact check.1.1.1
      · exact ih _ h.2 m

/-- The read of a byte of a direct key is of an element of the range its
operand forms, and what the element holds, if anything, is a byte. -/
theorem direct_fresh (ordered : directKeysOrdered c.tc c.body [] c.body.directKeys = true)
    {i : Sym} (defn : (i,p) ∈ c.body.directKeys) {n : Nat} {ls : List (Loc T)}
    (held : accessHeld c val entry s rt act prior acc
      ⟨.read, ls, false, none, some (.key ⟨none,i,some n⟩)⟩ = true) :
    ∃ b es, RowEdit.fresh c val entry s rt act (boundSoFar act prior) p = some (.elems b es) ∧ acc.place ∈ es ∧
      ∀ v, s.get? acc.place = some (.owned v) → (Prelude.KeySet.byte (some v)).isSome = true := by
  obtain ⟨_,var,found⟩ := (directKeysOrdered_lookup ordered).2 i p defn
  simp only [accessHeld, Option.all_some, keyHeld, KeyRead.selection, KeyRead.operand?,
    var, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, found, Option.bind_some] at held
  cases fresh : RowEdit.fresh c val entry s rt act (boundSoFar act prior) p with
  | none => simp [fresh] at held
  | some z =>
    cases z with
    | one q => simp [fresh] at held
    | elems b es =>
      simp only [fresh] at held
      obtain ⟨_,_,ok⟩ := any_witness held
      have mem : acc.place ∈ es := List.mem_of_getElem? (beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).1)
      refine ⟨b, es, rfl, mem, fun v get => ?_⟩
      have value := (Bool.and_eq_true_iff.mp ok).2
      simp only [get] at value
      rw [beq_iff_eq.mp value]
      rfl

theorem direct_key_there (law : LawfulCells c.tc)
    (ordered : directKeysOrdered c.tc c.body [] c.body.directKeys = true)
    {i : Sym} (defn : (i,p) ∈ c.body.directKeys)
    (sibs : SibsO (RowOperands.startSel c (formationStore entry s act p.root) act (boundSoFar act prior) p))
    (ground : Ground c s rt act (boundSoFar act prior) gone acc.place p)
    (beside : ∀ g ∈ gone, g.covers acc.place = false)
    (parts : namesPart p = false) (root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x)
    {n : Nat} {ls : List (Loc T)}
    (held : accessHeld c val entry s rt act prior acc
      ⟨.read, ls, false, none, some (.key ⟨none,i,some n⟩)⟩ = true) :
    OwnOrigin c s act (boundSoFar act prior) p acc.place.root ∧
      s.placeExists acc.place = true ∧ s.holds acc.place = true := by
  obtain ⟨_, _, fresh, mem, _⟩ := direct_fresh ordered defn held
  obtain ⟨_,typed⟩ := direct_address (direct_forms_range ordered defn) sibs fresh
  exact direct_there law ground beside parts root fresh mem (typed _ mem)

end Kernel.PlaceReads

namespace Kernel.FirstAccess
open PlaceReads
variable {T : Type} [DecidableEq T] {c : Ctx T} {i j : Sym} {p : RPlace T} {x : String}

theorem directSteps {tc : TypeCells T} {b : Body T} {prior : List Sym}
    {defs : List (Sym × RPlace T)} {i : Sym} {q : RPlace T}
    (order : directKeysOrdered tc b prior defs = true) (defn : (i, q) ∈ defs) :
    stepsTyped tc b q = true := by
  induction defs generalizing prior with
  | nil => cases defn
  | cons pair rest ih =>
    obtain ⟨j, r⟩ := pair
    simp only [directKeysOrdered, directByteRange, Bool.and_eq_true] at order
    rcases List.mem_cons.mp defn with eq | later
    · cases eq
      exact order.1.1.2.1.1.2
    · exact ih order.2 later

/-- The primitive element check follows the saved dependency even
when the current key is a direct range. -/
theorem input_key_typed {defs : List (Sym × RPlace T)} {prior : List Sym}
    (order : directKeysOrdered c.tc c.body prior defs = true)
    (mem : (i, p) ∈ defs) (step : .key j ∈ p.steps) (saved : c.body.keyVar? j = some x) :
    KeyTyped c x := by
  induction defs generalizing prior with
  | nil => cases mem
  | cons pair rest ih =>
    obtain ⟨k, q⟩ := pair
    simp only [directKeysOrdered, Bool.and_eq_true] at order
    rcases List.mem_cons.mp mem with eq | later
    · cases eq
      have available : keyAvailable c.tc c.body prior j = true :=
        List.all_eq_true.mp order.1.2 _ step
      unfold Body.keyVar? at saved
      rw [← List.head?_filter] at saved
      unfold keyAvailable at available
      split at available
      · rename_i empty
        rw [empty] at saved
        cases saved
      · rename_i _ y only
        rw [only] at saved
        obtain rfl : y = x := Option.some.inj saved
        split at available
        · rename_i t decl
          exact ⟨t, decl, (Bool.and_eq_true_iff.mp available).2⟩
        · cases available
      · cases available
    · exact ih order.2 later

end Kernel.FirstAccess
