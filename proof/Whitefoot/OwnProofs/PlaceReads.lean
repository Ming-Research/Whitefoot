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
statement's guard reads alike. An access is admitted by the root of its place, and
`Origin` says which roots there are.

`place_there` is the step they share: a place resolved from a selection whose
places exist and fit exists, fits and is under the selection's root.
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
/-- Each descriptor word of a place that is there exists and holds a value. -/
theorem word_there (law : LawfulCells tc) {q : Place} {S : Ty} {ws : Path} (good : FormedFit.Good tc s rt [] q)
    (base : RowEdit.addressTy tc s rt q = some S) (word : wordPath tc S ws = true) :
    s.placeExists (q.below ws) = true ∧ s.holds (q.below ws) = true := by
  obtain ⟨pq, fit⟩ := good.part S base
  obtain ⟨w, value, _⟩ := RowHeldFit.word_value law word fit (by simp [exemptUnder])
  exact ⟨RowHeldFit.below_there pq value, by simp [Store.holds, value]⟩

omit [DecidableEq Ty] in
/-- The boundaries of a run of segments that is there exist and hold a value. -/
theorem bounds_there {q : Place} {S : Ty} {i : Nat} (good : FormedFit.Good tc s rt [] q)
    (base : RowEdit.storageAt tc s rt q = some S) (bounds : tc.boundsPart S i = true) :
    s.placeExists (q.below [i]) = true ∧ s.holds (q.below [i]) = true := by
  obtain ⟨ty, plain, e, he⟩ := RowEdit.storage_facts base
  obtain ⟨pq, fit⟩ := good.part S ty
  obtain ⟨v, hg, hf⟩ := holdsFit_get fit (by simp [exemptUnder])
  simp only [exemptUnder, List.filterMap_nil] at hf
  simp only [Bool.or_eq_false_iff] at plain
  obtain ⟨hp, tag, ps, rfl⟩ := FitEdit.agg_of_fit plain.1 plain.2 hf
  simp only [TypeCells.boundsPart, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at bounds
  obtain ⟨⟨seg, map⟩, rfl⟩ := bounds
  have part : ∃ w, ps.get? Layout.bounds = some (some w) := by
    simp only [fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, he, map] at hf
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
the part of the type or the descriptor word it is. -/
def Sound (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) (q : Place) : Prop :=
  (∃ T, rt q.root = some T) → FormedFit.Good tc s rt [] q

omit [DecidableEq Ty] in
/-- A root whose value is there and fits its type is sound. A root is no
descriptor word. -/
theorem root_good {q : Place} (whole : q.path = [])
    (h : ∀ u, rt q.root = some u → s.placeExists q = true ∧ holdsFitExcept tc s u q [] = true) :
    Sound tc s rt q := by
  rintro ⟨T, hT⟩
  refine ⟨fun u hu => ?_, fun word => ?_, .inl (holds_of_holdsFitExcept_nil (h T hT).2)⟩
  · exact h u (by simpa [RowEdit.addressTy, RowEdit.route, whole] using hu)
  · obtain ⟨z, ws, _, eq, path, _⟩ := wordPos_iff.mp word
    rw [eq] at whole
    exact absurd (List.append_eq_nil_iff.mp whole).2 (wordPath_ne path)

omit [DecidableEq Ty] in
/-- A place that exists and fits what a reference selects it as is good: no
place is both a part of a type and a descriptor word. -/
theorem good_of_placed {q : Place} {v : Ty} (placed : RowFormedStep.PlaceAt tc s rt v q)
    (there : s.placeExists q = true) (fit : holdsFitExcept tc s v q [] = true) : FormedFit.Good tc s rt [] q := by
  have apart : ∀ u, RowEdit.addressTy tc s rt q = some u → RowEdit.wordPos tc s rt q = true → False := by
    intro u ty word
    have no := RowHeldFit.word_covers_none word ty
    rw [ov_covers_refl] at no
    cases no
  refine ⟨fun u hu => ?_, fun word => ?_, .inl (holds_of_holdsFitExcept_nil fit)⟩
  · rcases placed with ty | ⟨_, word⟩
    · obtain rfl := Option.some.inj (ty.symm.trans hu)
      exact ⟨there, fit⟩
    · exact (apart u hu word).elim
  · rcases placed with ty | ⟨eq, _⟩
    · exact (apart v ty word).elim
    · rw [← eq]
      exact ⟨there, fit⟩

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
selection whose places exist and fit exists and holds a value, and it is under
a root the selection reaches: what `K` says of those roots it says of its root.
The length of a selection without entries is under none of its places, so that
it exists is asked of the store (`exist`). -/
theorem place_there (law : LawfulCells tc) {c : Ctx Ty} (cells : c.tc = tc) {act : ActId} {p : RPlace Ty}
    {W : Place} {sel : Sel} {acc : Access} {entry : Store} {refs : List (String × Option Sel)} {K : Root → Prop}
    (at_ : acc.place = W) (parts : namesPart p = false)
    (start : ∀ z, RowTail.startSel c (formationStore entry s act p.root) act refs p = some z →
      .deref ∉ (writtenSteps c p).2 → (∀ d ∈ z.reach, K d.root) ∧ ∀ d ∈ z.places, Sound tc s rt d)
    (exist : ∀ v, K W.root → s.get? W = some (.owned v) → s.placeExists W = true)
    (fresh : RowEdit.fresh c val entry s rt act refs p = some sel) (mem : W ∈ sel.places)
    (typed : RowEdit.editTyped c s rt acc p = true) :
    K W.root ∧ s.placeExists W = true ∧ s.holds W = true := by
  subst cells
  have plain := RowTail.fresh_noDeref fresh
  unfold RowEdit.fresh at fresh
  rw [RowTail.resolve_split] at fresh
  cases begin_ : RowTail.startSel c (formationStore entry s act p.root) act refs p with
  | none =>
    rw [begin_, FormedFit.fold_none] at fresh
    cases fresh
  | some z0 =>
    rw [begin_] at fresh
    obtain ⟨reached, sound⟩ := start z0 begin_ plain
    have goods : ∀ d ∈ z0.places, K d.root ∧ Sound c.tc s rt d := fun d hd =>
      ⟨reached d (Sel.places_reach hd), sound d hd⟩
    have under : K W.root := by
      obtain ⟨y, hy, cov⟩ := fresh_reach _ z0 plain fresh W (Sel.places_reach mem)
      rw [(ov_covers_iff.mp cov).1]
      exact reached y hy
    have no : ∀ t w, StepR.part t w ∉ (writtenSteps c p).2 := by
      intro t w bad
      have : namesPart p = true := List.any_eq_true.mpr ⟨_, written_sub bad, rfl⟩
      rw [parts] at this
      cases this
    have walk : ∀ (ss : List (StepR Ty)) {z : Sel}, (∀ x ∈ ss, x ∈ (writtenSteps c p).2) →
        ss.foldl (fun o a => o.bind fun x => RowEdit.freshStep c.tc val s rt x a) (some z0) = some z →
        ∀ d ∈ z.places, (∃ T, rt d.root = some T) →
          (K d.root ∧ FormedFit.Good c.tc s rt [] d) ∨ RowEdit.lengthPlace c.tc s rt d = true := by
      intro ss z sub h d hd rooted
      exact FormedFit.walk law (r0 := d.root) (R := K d.root) (K := [])
        (fun _ q u _ _ _ _ bad => by simp [exemptUnder] at bad) ss z0 h (fun t w m => no t w (sub _ m))
        (fun d' hd' same => by
          rw [← same] at rooted ⊢
          exact .inl ⟨(goods d' hd').1, (goods d' hd').2 rooted⟩) d hd rfl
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
            rw [List.mem_singleton.mp mem]
            have good := (goods q (List.mem_singleton_self q)
              (RowFormedStep.PlaceAt.rooted (q := q) (Or.inl hS))).resolve_right fun len => by
                cases (RowEdit.wordPos_untyped (lengthPlace_word len)).symm.trans hS
            rcases path with path | ⟨storage, bounds⟩
            · exact ⟨good.1, word_there law good.2 hS path⟩
            · exact ⟨good.1, bounds_there good.2 storage bounds⟩
          | elems b es =>
            simp only [selStep] at one
            split at one
            · obtain rfl := Option.some.inj one
              have eq := List.mem_singleton.mp mem
              obtain ⟨_, n, _, _, _, _, value⟩ := lengthPlace_iff.mp (measure_length parent)
              rw [← eq] at value
              exact ⟨under, exist _ under value, by simp [Store.holds, value]⟩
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
      rcases walk _ (fun _ h => h) fresh W mem ta.rooted with ⟨under, good⟩ | len
      · obtain ⟨there, fit⟩ := FormedFit.good_at good ta
        exact ⟨under, there, holds_of_holdsFitExcept_nil fit⟩
      · obtain ⟨_, _, _, _, _, _, value⟩ := lengthPlace_iff.mp len
        exact ⟨under, exist _ under value, by simp [Store.holds, value]⟩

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

/-- `x` is a reference variable the reads of `p` go through: the one `p` goes
through itself, or one a map's key in it is read through. -/
def Through {Ty : Type} (c : Ctx Ty) (p : RPlace Ty) (x : String) : Prop :=
  holderOf c p = some x ∨ KeyRef c p x

/-- What the store `s` holds of what the reads of the place `p` use, and of
nothing else, so it can hold where an earlier access emptied another place: each
root with a value exists; an own-mode binding `p` is rooted at fits, where it has a type; a constant fits;
the reference variable `p` goes through holds a value, whose selection's places
exist and fit; the places a reference selects that a map's key is read through
exist; and each binding a subscript of `p` is of holds a value. -/
structure Ground {Ty : Type} [DecidableEq Ty] (c : Ctx Ty) (s : Store) (rt : Root → Option Ty) (act : ActId)
    (refs : List (String × Option Sel)) (p : RPlace Ty) : Prop where
  roots : RootsExist s
  own : ∀ x t, p.root = .binding x → rt (.binding act x) = some t → c.body.isOwn x = true
  root : ∀ x, ownRoot c p = some x → Sound c.tc s rt (Place.binding act x)
  constant : ∀ x, p.root = .constant x → Sound c.tc s rt ⟨.constant x, []⟩
  held : ∀ x, holderOf c p = some x →
    s.placeExists (Place.binding act x) = true ∧ s.holds (Place.binding act x) = true
  selected : ∀ x, holderOf c p = some x → ∀ z, heldSel s act refs x = some z →
    ∀ d ∈ z.places, Sound c.tc s rt d
  keys : ∀ x, KeyRef c p x → ∀ z, heldSel s act refs x = some z → ∀ d ∈ z.places, s.placeExists d = true
  syms : ∀ e ∈ p.steps, ∀ i ∈ e.syms, ∀ y, c.body.syms.find? (·.1 == i) = some y →
    s.placeExists (Place.binding act y.2) = true ∧ s.holds (Place.binding act y.2) = true

/-- The roots the reads of the place `p` are under: a binding of the
activation, the constant `p` names, or the root of a place that the selection
of a reference variable they go through reaches. -/
def Origin {Ty : Type} (c : Ctx Ty) (s : Store) (act : ActId) (refs : List (String × Option Sel)) (p : RPlace Ty)
    (r : Root) : Prop :=
  (∃ x, r = .binding act x) ∨ (∃ x, p.root = .constant x ∧ r = .constant x) ∨
    ∃ x z, Through c p x ∧ heldSel s act refs x = some z ∧ ∃ d ∈ z.reach, r = d.root

/-- The place `q` of a read of `p` exists, holds a value and has a root
`Origin` names. -/
def There {Ty : Type} (c : Ctx Ty) (s : Store) (act : ActId) (refs : List (String × Option Sel)) (p : RPlace Ty)
    (q : Place) : Prop :=
  Origin c s act refs p q.root ∧ s.placeExists q = true ∧ s.holds q = true

section Reads
variable {Ty : Type} [DecidableEq Ty] {c : Ctx Ty} {a : AState Ty} {p : RPlace Ty} {sa : SAccess Ty} {s : Store}
  {rt : Root → Option Ty} {act : ActId}

/-- What the resolution of `p` starts from is under the roots `Origin` names,
and its places exist and fit. -/
theorem start_good {refs : List (String × Option Sel)} (ground : Ground c s rt act refs p)
    (plain : holderOf c p = none → .deref ∉ p.steps)
    (root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x) {entry : Store} {z : Sel}
    (start : RowTail.startSel c (formationStore entry s act p.root) act refs p = some z) :
    (∀ d ∈ z.reach, Origin c s act refs p d.root) ∧ ∀ d ∈ z.places, Sound c.tc s rt d := by
  cases through : holderOf c p with
  | some x =>
    obtain ⟨_, hroot, _⟩ := RowTail.holder_some through
    have held : heldSel s act refs x = some z := by
      rw [hroot] at start
      simp only [RowTail.startSel, through] at start
      exact start
    exact ⟨fun d hd => .inr (.inr ⟨x, z, .inl through, held, d, hd, rfl⟩), ground.selected x through z held⟩
  | none =>
    have start := start_root through start
    rcases root with ⟨x, hx⟩ | ⟨x, hx⟩
    · rw [hx] at start
      obtain rfl : Sel.one (Place.binding act x) = z := Option.some.inj start
      refine ⟨fun d hd => .inl ⟨x, by rw [List.mem_singleton.mp hd]; rfl⟩, fun d hd => ?_⟩
      rw [List.mem_singleton.mp hd]
      intro typed
      obtain ⟨u, ty⟩ := typed
      have ty : rt (.binding act x) = some u := ty
      have own : ownRoot c p = some x := by simp [ownRoot, hx, ground.own x u hx ty, plain through]
      exact ground.root x own ⟨u, ty⟩
    · rw [hx] at start
      obtain rfl : Sel.one ⟨.constant x, []⟩ = z := Option.some.inj start
      refine ⟨fun d hd => .inr (.inl ⟨x, hx, by rw [List.mem_singleton.mp hd]⟩), fun d hd => ?_⟩
      rw [List.mem_singleton.mp hd]
      exact ground.constant x hx

/-- The read of a byte of a map's key is at a place the key's reference
selects, and finds the byte there. -/
theorem key_there {val : Valuation} {entry : Store} {acc : Access} {prior : List RowEvent}
    (ground : Ground c s rt act (boundSoFar act prior) p) {i : Sym} {k : String} {n : Nat}
    (step : .key i ∈ (writtenSteps c p).2) (var : c.body.keyVar? i = some k)
    {kind : AccessKind} {locs : List (Loc Ty)} {mark : Bool}
    (held : accessHeld c val entry s rt act prior acc ⟨kind, locs, mark, none, some ⟨k, i, some n⟩⟩ = true) :
    There c s act (boundSoFar act prior) p acc.place := by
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
      cases get : s.get? acc.place with
      | none => simp [get] at held
      | some h =>
        cases h with
        | owned v =>
          cases byte : (Sparse.bytes (val i))[n]? with
          | none => simp [get, byte] at held
          | some w =>
            simp only [get, byte, Bool.and_eq_true, beq_iff_eq] at held
            have mem : acc.place ∈ es := List.mem_of_getElem? held.1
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
            unfold RowEdit.fresh at fresh
            rw [RowTail.resolve_split, key_below through, List.foldl_nil] at fresh
            simp only [RowTail.startSel, through] at fresh
            have chosen : heldSel s act (boundSoFar act prior) k = some (.elems b es) := fresh
            have key : KeyRef c p k := ⟨i, step, var, through⟩
            exact ⟨.inr (.inr ⟨k, _, .inr key, chosen, _, Sel.places_reach mem, rfl⟩), ground.keys k key _ chosen _ mem,
              by simp [Store.holds, get]⟩
        | ref => simp [get] at held
        | range => simp [get] at held

/-- Each read of a place's resolution is at a place that exists and holds a
value. -/
theorem resolved_there (law : LawfulCells c.tc) {kw : KeyWidths} {val : Valuation} {entry : Store} {dests : List Place} {acc : Access}
    {prior : List RowEvent} (ground : Ground c s rt act (boundSoFar act prior) p) (parts : namesPart p = false)
    (typed : stepsTyped c.tc c.body p = true) (root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x)
    (mem : sa ∈ resolveAccesses kw c a p) (matched : accessMatches c.tc val entry s act dests acc sa = true)
    (held : accessHeld c val entry s rt act prior acc sa = true) :
    There c s act (boundSoFar act prior) p acc.place := by
  have bound : ∀ {x : String}, sa.locs = [bindingLoc x] →
      s.placeExists (Place.binding act x) = true ∧ s.holds (Place.binding act x) = true →
      There c s act (boundSoFar act prior) p acc.place := by
    intro x locs there
    rw [at_binding matched locs]
    exact ⟨.inl ⟨x, rfl⟩, there⟩
  unfold resolveAccesses at mem
  rcases written : writtenSteps c p with ⟨d, below⟩
  have cut : d = (writtenSteps c p).1 := by rw [written]
  simp only [written] at mem
  rcases List.mem_append.mp mem with head | later
  · cases through : holderOf c p with
    | some r =>
      simp only [through, List.mem_singleton] at head
      exact bound (congrArg SAccess.locs head) (ground.held r through)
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
          exact bound (congrArg SAccess.locs (List.mem_singleton.mp h)) (ground.syms e ms i hi _ found)
        · cases h
      have word : e.isSlot = true → ∀ ls w, sa = wordRead ls (p.take (d + n)) w →
          There c s act (boundSoFar act prior) p acc.place := by
        intro slot ls w eq
        rw [eq] at held
        simp only [accessHeld, wordRead] at held
        split at held
        · rename_i sel fresh
          obtain ⟨within, edit⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp held).1
          refine place_there law rfl (K := Origin c s act (boundSoFar act prior) p) rfl (cut_parts parts _ w)
            (fun z start _ => ?_) (fun _ _ get => RowFormedStep.value_exists ground.roots get) fresh
            (List.contains_iff_mem.mp within) edit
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
          · exact bound (congrArg SAccess.locs h) (ground.syms _ ms i (by simp [StepR.syms]) y found)
          · obtain ⟨_, _, eq⟩ := List.mem_map.mp h
            rw [← eq] at held
            exact key_there ground (by rw [written]; exact List.mem_of_getElem? hs)
              (by simp [Body.keyVar?, found]) held
      | part t w =>
        simp only [hs, List.mem_cons, List.not_mem_nil, or_false] at inside
        rcases inside with h | h | h <;> exact word rfl _ _ h
      | _ => simp [hs] at inside

/-- The access of a written place itself is at a place that exists and holds a
value. -/
theorem place_itself (law : LawfulCells c.tc) {val : Valuation} {entry : Store} {acc : Access} {prior : List RowEvent}
    (ground : Ground c s rt act (boundSoFar act prior) p)
    (parts : namesPart p = false) (root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x)
    {kind : AccessKind} {locs : List (Loc Ty)} {mark : Bool} {key : Option KeyRead}
    (held : accessHeld c val entry s rt act prior acc ⟨kind, locs, mark, some p, key⟩ = true) :
    There c s act (boundSoFar act prior) p acc.place := by
  simp only [accessHeld] at held
  split at held
  · rename_i sel fresh
    obtain ⟨within, typed⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp held).1
    refine place_there law rfl (K := Origin c s act (boundSoFar act prior) p) rfl parts
      (fun z start plain => ?_) (fun _ _ get => RowFormedStep.value_exists ground.roots get) fresh
      (List.contains_iff_mem.mp within) typed
    exact start_good ground (fun through => by rwa [written_none through] at plain) root start
  · cases held

end Reads

end PlaceReads
end Kernel
