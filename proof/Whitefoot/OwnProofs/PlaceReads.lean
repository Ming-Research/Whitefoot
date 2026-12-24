import Whitefoot.OwnProofs.FormedFit
import Whitefoot.OwnProofs.RowReads

/-!
# Each read of a written place's resolution is defined (part L4)

A written place is resolved by reads: of the reference variable it goes
through, of the binding each captured subscript is of, and of the descriptor
words a slot step reads; the access of the place itself comes after them
(`resolveAccesses`). Where one store holds what the analysis says of the place,
each of them is at a place that exists and holds a value (`resolved_there`,
`place_itself`). What the store holds is plain data (`Ground`), so the lemmas
serve an operand, the target of a write and a place an atomic statement's
guard reads alike. An access is admitted by the root of its place, and
`Origin` says which roots there are.

`place_there` is the step they share: a place resolved from a selection whose
places exist and fit exists, fits and is under the selection's root.
-/

namespace Kernel
namespace PlaceReads

/-! ## Places cut from a written place -/

section Static
variable {Ty : Type} [DecidableEq Ty] {c : Ctx Ty} {a : AState Ty} {p : RPlace Ty} {sa : SAccess Ty}

/-- What the first access of a place's resolution needs of the place. -/
structure Fit (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) : Prop where
  ready : placeReady c a p
  parts : namesPart p = false
  typed : stepsTyped c.tc c.body p = true
  root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x
  syms : ∀ s ∈ p.steps, ∀ i ∈ s.syms, ∀ x, c.body.syms.find? (·.1 == i) = some x → x.2 ∈ a.live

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
/-- Each descriptor word of a storage that is there exists and holds a value. -/
theorem word_there {q : Place} {S : Ty} {i : Nat} (good : FormedFit.Good tc s rt [] q)
    (base : RowEdit.storageAt tc s rt q = some S) (lt : i < Layout.slots) :
    s.placeExists (q.below [i]) = true ∧ s.holds (q.below [i]) = true := by
  obtain ⟨ty, plain, e, he⟩ := RowEdit.storage_facts base
  obtain ⟨pq, fit⟩ := good S ty
  obtain ⟨v, hg, hf⟩ := holdsFit_get fit (by simp [exemptUnder])
  simp only [exemptUnder, List.filterMap_nil] at hf
  simp only [Bool.or_eq_false_iff] at plain
  obtain ⟨hp, tag, ps, rfl⟩ := FitEdit.agg_of_fit plain.1 plain.2 hf
  have words : ∃ w0 w1 w2 rest, ps = .full w0 (.full w1 (.full w2 rest)) := by
    simp only [fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, he] at hf
    have body := hf.2
    cases hk : tc.keyed S with
    | true =>
      simp only [hk, ↓reduceIte] at body
      split at body
      · exact ⟨_, _, _, _, rfl⟩
      · cases body
    | false =>
      simp only [hk, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at body
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, eq⟩ := window_form body.1
      cases eq
      exact ⟨_, _, _, _, rfl⟩
  obtain ⟨w0, w1, w2, rest, rfl⟩ := words
  have bound : i < 3 := lt
  have part : ∃ w, (Parts.full w0 (.full w1 (.full w2 rest))).get? i = some (some w) := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact ⟨w0, rfl⟩
    · exact ⟨w1, rfl⟩
    · exact ⟨w2, rfl⟩
  obtain ⟨w, hw⟩ := part
  refine ⟨FormedFit.child_exists pq hg (by simp only [Parts.length]; omega), ?_⟩
  simp [Store.holds, RowHeldFit.get_part hg hw]

/-- A place resolved, at the type written, from a selection whose places exist
and fit exists and holds a value, and it is under a root of theirs: what `K`
says of their roots it says of its root. -/
theorem place_there (law : LawfulCells tc) {c : Ctx Ty} (cells : c.tc = tc) {act : ActId} {p : RPlace Ty}
    {W : Place} {sel : Sel} {acc : Access} {entry : Store} {refs : List (String × Option Sel)} {K : Root → Prop}
    (at_ : acc.place = W) (parts : namesPart p = false)
    (start : ∀ z, RowTail.startSel c (formationStore entry s act p.root) act refs p = some z →
      .deref ∉ (writtenSteps c p).2 → ∀ d ∈ z.places, K d.root ∧ FormedFit.Good tc s rt [] d)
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
    have goods := start z0 begin_ plain
    have no : ∀ t w, StepR.part t w ∉ (writtenSteps c p).2 := by
      intro t w bad
      have : namesPart p = true := List.any_eq_true.mpr ⟨_, written_sub bad, rfl⟩
      rw [parts] at this
      cases this
    have walk : ∀ (ss : List (StepR Ty)) {z : Sel}, (∀ x ∈ ss, x ∈ (writtenSteps c p).2) →
        ss.foldl (fun o a => o.bind fun x => RowEdit.freshStep c.tc val s rt x a) (some z0) = some z →
        ∀ d ∈ z.places, K d.root ∧ FormedFit.Good c.tc s rt [] d := by
      intro ss z sub h d hd
      exact FormedFit.walk law (r0 := d.root) (R := K d.root) (K := [])
        (fun _ q u _ _ _ _ bad => by simp [exemptUnder] at bad) ss z0 h (fun t w m => no t w (sub _ m))
        (fun d' hd' same => by rw [← same]; exact goods d' hd') d hd rfl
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
            simp only [RowEdit.parentFits, Bool.and_eq_true, decide_eq_true_eq] at parent
            obtain ⟨S, hS⟩ := Option.isSome_iff_exists.mp parent.1
            simp only [selStep, Option.some.injEq] at one
            subst one
            rw [List.mem_singleton.mp mem]
            have good := goods q (List.mem_singleton_self q)
            exact ⟨good.1, word_there good.2 hS parent.2⟩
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
      have ta := RowShape.edit_address typed nm ht
      rw [at_] at ta
      obtain ⟨under, good⟩ := walk _ (fun _ h => h) fresh W mem
      obtain ⟨there, fit⟩ := good t ta
      exact ⟨under, there, holds_of_holdsFitExcept_nil fit⟩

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

/-- What the store `s` holds of the activation `act` where the analysis's state
is `a`: each live binding exists, holds a value and fits its type; each binding
with a type is own; each constant fits; and each reference variable `a` holds
valid holds a value, whose selection's places exist and fit. -/
structure Ground {Ty : Type} (c : Ctx Ty) (a : AState Ty) (s : Store) (rt : Root → Option Ty) (act : ActId)
    (refs : List (String × Option Sel)) : Prop where
  live : ∀ x ∈ a.live, s.placeExists (Place.binding act x) = true ∧ s.holds (Place.binding act x) = true
  fits : ∀ x ∈ a.live, FormedFit.Good c.tc s rt [] (Place.binding act x)
  own : ∀ x t, rt (.binding act x) = some t → c.body.isOwn x = true
  constants : ∀ x, FormedFit.Good c.tc s rt [] ⟨.constant x, []⟩
  held : ∀ x, FirstEvent.Valid a.holders x →
    s.placeExists (Place.binding act x) = true ∧ s.holds (Place.binding act x) = true
  selected : ∀ x, FirstEvent.Valid a.holders x → ∀ z, heldSel s act refs x = some z →
    ∀ d ∈ z.places, FormedFit.Good c.tc s rt [] d

/-- The roots the reads of the place `p` are under: a binding of the
activation, the constant `p` names, or the root of a place the reference
variable of `p` selects. -/
def Origin {Ty : Type} (c : Ctx Ty) (s : Store) (act : ActId) (refs : List (String × Option Sel)) (p : RPlace Ty)
    (r : Root) : Prop :=
  (∃ x, r = .binding act x) ∨ (∃ x, p.root = .constant x ∧ r = .constant x) ∨
    ∃ x z, holderOf c p = some x ∧ heldSel s act refs x = some z ∧ ∃ d ∈ z.places, r = d.root

/-- The place `q` of a read of `p` exists, holds a value and has a root
`Origin` names. -/
def There {Ty : Type} (c : Ctx Ty) (s : Store) (act : ActId) (refs : List (String × Option Sel)) (p : RPlace Ty)
    (q : Place) : Prop :=
  Origin c s act refs p q.root ∧ s.placeExists q = true ∧ s.holds q = true

section Reads
variable {Ty : Type} [DecidableEq Ty] {c : Ctx Ty} {a : AState Ty} {p : RPlace Ty} {sa : SAccess Ty} {s : Store}
  {rt : Root → Option Ty} {act : ActId}

/-- The places the resolution of `p` starts from exist and fit. -/
theorem start_good {refs : List (String × Option Sel)} (ground : Ground c a s rt act refs)
    (holder : ∀ x, holderOf c p = some x → FirstEvent.Valid a.holders x)
    (owner : holderOf c p = none → ∀ x, ownRoot c p = some x → x ∈ a.live)
    (plain : holderOf c p = none → .deref ∉ p.steps)
    (root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x) {entry : Store} {z : Sel}
    (start : RowTail.startSel c (formationStore entry s act p.root) act refs p = some z) :
    ∀ d ∈ z.places, Origin c s act refs p d.root ∧ FormedFit.Good c.tc s rt [] d := by
  intro d hd
  cases through : holderOf c p with
  | some x =>
    obtain ⟨_, hroot, _⟩ := RowTail.holder_some through
    have held : heldSel s act refs x = some z := by
      rw [hroot] at start
      simp only [RowTail.startSel, through] at start
      exact start
    exact ⟨.inr (.inr ⟨x, z, through, held, d, hd, rfl⟩), ground.selected x (holder x through) z held d hd⟩
  | none =>
    have start := start_root through start
    rcases root with ⟨x, hx⟩ | ⟨x, hx⟩
    · rw [hx] at start
      obtain rfl : Sel.one (Place.binding act x) = z := Option.some.inj start
      rw [List.mem_singleton.mp hd]
      refine ⟨.inl ⟨x, rfl⟩, fun u hu => ?_⟩
      have ty : rt (.binding act x) = some u := by
        simpa [RowEdit.addressTy, RowEdit.route, Place.binding] using hu
      have own : ownRoot c p = some x := by simp [ownRoot, hx, ground.own x u ty, plain through]
      exact ground.fits x (owner through x own) u hu
    · rw [hx] at start
      obtain rfl : Sel.one ⟨.constant x, []⟩ = z := Option.some.inj start
      rw [List.mem_singleton.mp hd]
      exact ⟨.inr (.inl ⟨x, hx, rfl⟩), ground.constants x⟩

/-- Each read of a place's resolution is at a place that exists and holds a
value. -/
theorem resolved_there (law : LawfulCells c.tc) {val : Valuation} {entry : Store} {dests : List Place} {acc : Access}
    {prior : List RowEvent} (ground : Ground c a s rt act (boundSoFar act prior)) (fit : Fit c a p)
    (mem : sa ∈ resolveAccesses c a p) (matched : accessMatches c.tc val entry s act dests acc sa = true)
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
      exact bound (congrArg SAccess.locs head) (ground.held r (fit.ready.1 r through))
    | none => rcases fit.root with ⟨y, hy⟩ | ⟨y, hy⟩ <;> simp [through, hy] at head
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
          exact bound (congrArg SAccess.locs (List.mem_singleton.mp h)) (ground.live x (fit.syms e ms i hi _ found))
        · cases h
      have word : e.isSlot = true → ∀ ls w, sa = wordRead ls (p.take (d + n)) w →
          There c s act (boundSoFar act prior) p acc.place := by
        intro slot ls w eq
        rw [eq] at held
        simp only [accessHeld, wordRead] at held
        split at held
        · rename_i sel fresh
          obtain ⟨within, typed⟩ := Bool.and_eq_true_iff.mp held
          refine place_there law rfl (K := Origin c s act (boundSoFar act prior) p) rfl (cut_parts fit.parts _ w)
            (fun z start _ => ?_) fresh (List.contains_iff_mem.mp within) typed
          rw [cut_start cut] at start
          exact start_good ground fit.ready.1
            (fun _ x hx => fit.ready.2 x hx (by intro none_; rw [none_] at ms; cases ms))
            (no_deref fit.typed ⟨e, ms, slot⟩) fit.root start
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
      | part t w =>
        simp only [hs, List.mem_cons, List.not_mem_nil, or_false] at inside
        rcases inside with h | h | h <;> exact word rfl _ _ h
      | _ => simp [hs] at inside

/-- The access of a written place itself is at a place that exists and holds a
value. -/
theorem place_itself (law : LawfulCells c.tc) {val : Valuation} {entry : Store} {acc : Access} {prior : List RowEvent}
    (ground : Ground c a s rt act (boundSoFar act prior)) (ready : FirstEvent.Ready c a p)
    (parts : namesPart p = false) (root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x)
    {kind : AccessKind} {locs : List (Loc Ty)} {mark : Bool}
    (held : accessHeld c val entry s rt act prior acc ⟨kind, locs, mark, some p⟩ = true) :
    There c s act (boundSoFar act prior) p acc.place := by
  simp only [accessHeld] at held
  split at held
  · rename_i sel fresh
    obtain ⟨within, typed⟩ := Bool.and_eq_true_iff.mp held
    refine place_there law rfl (K := Origin c s act (boundSoFar act prior) p) rfl parts
      (fun z start plain => ?_) fresh (List.contains_iff_mem.mp within) typed
    exact start_good ground ready.1 (fun _ => ready.2) (fun through => by rwa [written_none through] at plain) root
      start
  · cases held

end Reads

end PlaceReads
end Kernel
