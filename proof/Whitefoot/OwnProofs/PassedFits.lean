module

public import Whitefoot.OwnProofs.CallMoves
public import Whitefoot.OwnProofs.CountRows
public import Whitefoot.OwnProofs.PassedApart

/-!
# What a passed reference selects has its parameter's type (#2030)

A call checks what each reference it passes selects against the parameter's
type (`callValues_of_obligations`). `passed_fits` says that the same places
hold values of that type once the callee's last row has run, where the callee's
contract reads through the reference (`ReadApart`).

The places the call may write in an old root lie under the targets of the
references whose parameters the callee's row writes (`written`). Those targets
fit their types at the call, and at the callee's last row by its own frame
(`rowEntryTargetsFit`), since the entry bindings are still the ones the call
made (`bound_through`). `WritesUnder` puts the value of the passed reference's
targets together from theirs. It asks that no write lies strictly above a
target: of the read reference this is EFF-5's comparison (`passed_apart`), and
of two written ones it is the comparison of the callee's row with itself
(`Checked.written_apart`).
-/

@[expose] public section


namespace Kernel
namespace CallWrites

open CallAccess (callActuals)
open RowKept (Protected)
open WritesUnder (Under Spared Holes)

variable {C P Ty : Type} [DecidableEq Ty]

/-- The targets in root `r` of the references that the parameters the row
writes were passed. -/
def written (store : Store) (b : Body Ty) (act : ActId) (r : Root) : List Place :=
  (b.params.flatMap fun p =>
    if p.2.2 == .ref && b.writesParam p.1 then heldTargets store (.binding act (entryName p.1)) else []).filter
      (·.root == r)

omit [DecidableEq Ty] in
theorem mem_written {store : Store} {b : Body Ty} {act : ActId} {r : Root} {q : Place} :
    q ∈ written store b act r ↔ (∃ y T, (y, T, BindMode.ref) ∈ b.params ∧ b.writesParam y = true ∧
      q ∈ heldTargets store (.binding act (entryName y))) ∧ q.root = r := by
  unfold written
  rw [List.mem_filter, List.mem_flatMap, beq_iff_eq]
  refine and_congr_left fun _ => ⟨?_, ?_⟩
  · rintro ⟨⟨y, T, m⟩, param, mem⟩
    dsimp only at mem
    split at mem
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, writes⟩ := h
      exact ⟨y, T, param, writes, mem⟩
    · cases mem
  · rintro ⟨y, T, param, writes, mem⟩
    refine ⟨(y, T, .ref), param, ?_⟩
    show q ∈ if (BindMode.ref == BindMode.ref && b.writesParam y) = true then _ else _
    rw [ite_eq_left (by simp [writes])]
    exact mem

/-- A place that lies strictly above nothing of a list is protected from. -/
theorem protected_of_proper {c q : Place} (no : machineRel.properPrefix c q = false) : Protected c q := by
  refine RowKept.protect fun over => Nat.le_of_not_lt fun lt => ?_
  obtain ⟨root, path⟩ := ov_covers_iff.mp over
  rw [RowEditClass.proper_of_prefix root.symm lt path] at no
  cases no

/-- What a reference passed for a written parameter selects has a type, which
its value fits before the call and after it. -/
theorem hole_typed {tc : TypeCells Ty} {s t : Store} {rt : Root → Option Ty} {T : Ty} {u : Held}
    (value : ReferenceAt tc s rt T u) (part : ∀ q ks, u = .ref q ks → TargetAt tc s rt T q)
    (after : selFitsExcept tc t [] T u.sel? = true) {a : Place} (ha : a ∈ u.targets.getD []) :
    ∃ A, typedAt tc s rt A a = true ∧ holdsFitExcept tc s A a [] = true ∧ holdsFitExcept tc t A a [] = true := by
  cases u with
  | owned => simp [Held.targets] at ha
  | ref q ks =>
    obtain rfl : a = q := by simpa [Held.targets] using ha
    have at' := part a ks rfl
    exact ⟨T, at'.typed, at'.fits, after⟩
  | range base es ks =>
    obtain ⟨_, e, elem, all⟩ := value
    have ha : a ∈ es := by simpa [Held.targets] using ha
    simp only [Held.sel?, selFitsExcept] at after
    split at after
    · rename_i e' found
      obtain rfl := Option.some.inj ((rangeElem_eq found).symm.trans elem)
      exact ⟨_, (all a ha).typed, (all a ha).fits, List.all_eq_true.mp after a ha⟩
    · cases after

omit [DecidableEq Ty] in
/-- The selection of an entry binding whose record is the one the call made is
the one the call passed. -/
private theorem entry_selection {tc : TypeCells Ty} {store : Store} {t : History} {act : ActId} {y : String}
    {T : Ty} {u : Held} {us : List Place} {i : Nat} (logged : ExitHistory.Logged store t)
    (last : lastBind t (.binding act (entryName y)) = some (i, us, u.support)) (hu : u.targets = some us)
    (fits : selFitsExcept tc store [] T (rootSel store act (.refParam y)) = true) :
    selFitsExcept tc store [] T u.sel? = true := by
  cases held : store.root? (.binding act (entryName y)) with
  | none => simp [rootSel, held, selFitsExcept] at fits
  | some h =>
    cases h with
    | owned => simp [rootSel, held, selFitsExcept] at fits
    | ref p ks =>
      obtain ⟨_, _, now, _⟩ := logged _ _ _ held rfl
      rw [last] at now
      simp only [Option.some.injEq, Prod.mk.injEq, Held.support, RefSupport.mk.injEq] at now
      obtain ⟨_, rfl, base, _⟩ := now
      cases u with
      | owned => cases hu
      | ref p' =>
        cases hu
        simpa only [rootSel, held, Held.sel?] using fits
      | range => simp [Held.base] at base
    | range b es ks =>
      obtain ⟨_, _, now, _⟩ := logged _ _ _ held rfl
      rw [last] at now
      simp only [Option.some.injEq, Prod.mk.injEq, Held.support, RefSupport.mk.injEq] at now
      obtain ⟨_, rfl, base, _⟩ := now
      cases u with
      | owned => cases hu
      | ref => simp [Held.base] at base
      | range b' es' =>
        cases hu
        obtain rfl : b' = b := by simpa [Held.base] using base
        simpa only [rootSel, held, Held.sel?] using fits

variable [Code C P]

omit [Code C P] [DecidableEq Ty] in
/-- Events of a call record no later binding of a kept root. -/
theorem Ongoing.bound_through {R : SeqRun C P Ty} {w : Ongoing R} {r : Root} (kept : w.Kept r)
    {b : Nat × List Place × RefSupport} : ∀ (new : List Event) {t : History}, lastBind t r = some b →
      (∀ e ∈ new, w.Spares e) → lastBind (t ++ new.toArray) r = some b := by
  intro new
  induction new with
  | nil =>
    intro t bound _
    simpa using bound
  | cons e es ih =>
    intro t bound all
    rw [ConsumeKeeps.append_cons_toArray]
    refine ih (Eq.trans ?_ bound) fun x hx => all x (List.mem_cons_of_mem _ hx)
    rw [Creation.last_push]
    split
    · rename_i q us b kind
      have other : (q == r) = false := beq_false_of_ne fun same =>
        (all e List.mem_cons_self).binds q us b kind (by rw [same]; exact kept)
      simp [other]
    · rfl

/-- What a call's row gives of its callee: the entry it enters, how the
arguments are bound, that each range is whole, and that the callee's row is
apart from itself over them. -/
theorem call_parts (d : RowDone C P Ty) {entry resume : P} {bindings : List (String × Held)} {dests : List Place}
    (ctl : d.ctl = .call entry bindings dests resume) {e : Ev Ty} {fa : Nat} {ws : List (RPlace Ty)} {cb : Body Ty}
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws)) (body : d.R.prog[fa]? = some cb)
    {act : ActId} (fresh : ∀ x v, (Root.binding act x, v) ∉ d.store.roots) :
    d.R.nodeOf entry = some (fa, 0) ∧ EntryBindings cb d.store act bindings ∧
      (∀ z ∈ bindings, ∀ r : Root, rangeHeldOk (r, z.2) = true) ∧
      rowsApartHeld (bindArgs d.store act bindings) cb act = true := by
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have ctrl := acts.2
  rw [ctl] at ctrl
  obtain ⟨_, fa', e', ws', _, _, enter, last', callee', _⟩ :=
    callEdge (R := d.R) (m := d.m) (f := d.f) d.atNode ctrl
  obtain rfl : e = e' := Option.some.inj (last.symm.trans last')
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (callee.symm.trans callee'))
  obtain ⟨⟨_, bound⟩, call⟩ := d.checkedCall ctl last callee body
  have bind : EntryBindings cb d.store act bindings :=
    ⟨fresh, bound.distinct, bound.names, bound.copies⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, whole, _⟩ := rowCallArguments d ctl
  exact ⟨enter, bind, whole, CheckedCall.entryApart (d := d) call last callee body (called_row callee body) bind⟩

variable {R : SeqRun C P Ty} {m₀ m₁ n : Machine P} {s : StrandId} {st st₀ : Strand P} {f g₀ : Frame P}

omit [Code C P] [DecidableEq Ty] in
theorem call_depth {frames callers : List (Frame P)} {g : Frame P} (stack : frames = g :: callers) :
    0 < frames.length := by rw [stack]; simp

/-- Only an unused external argument may rely on a source that the
entry itself can overwrite. Ordinary calls have positive depth. -/
def Ongoing.argumentSupport (w : Ongoing R) (before : Store) (x : String) (v : Held) : Prop :=
  LiveSupport R.lent before x v ∨ (w.call.depth = 0 ∧ w.body.inRow x = false ∧
    EntryAnchors.Supports w.body (Code.entryStart (P := P) R.code) before x v)

/-- What the maker of an activation checked of the arguments, which it bound
over the store `before`: how they are bound, that each range is whole, that
the body's row is apart from itself over them, that they are of the
parameters' types, and that what the activation may write lies where its row's
writes select. -/
structure Checked (w : Ongoing R) (before : Store) (args : List (String × Held)) (rt : Root → Option Ty) :
    Prop where
  bind : EntryBindings w.body before w.call.act args
  whole : ∀ z ∈ args, ∀ r : Root, rangeHeldOk (r, z.2) = true
  apart : rowsApartHeld (bindArgs before w.call.act args) w.body w.call.act = true
  values : ArgumentValues R.tc before rt w.body args (w.argumentSupport before)
  keys : entryKeysApart (bindArgs before w.call.act args) w.body w.call.act
  writes : ∀ c, w.chosen c → ∃ e ∈ w.body.row, e.cat = .writes ∧ ∃ h, (entryName e.path.param, h) ∈ args ∧
    c ∈ heldRowPlaces e.path (some h)

theorem Checked.live {w : Ongoing R} {before : Store} {args : List (String × Held)} {rt : Root → Option Ty}
    (h : Checked w before args rt) {x : String} {t : Ty} {v : Held}
    (param : (x, t, BindMode.ref) ∈ w.body.params) (arg : (x, v) ∈ args)
    (used : 0 < w.call.depth ∨ w.body.inRow x = true) : LiveSupport R.lent before x v := by
  rcases h.values.selectors x t param v arg with live | ⟨entry, unused, _⟩
  · exact live
  rcases used with called | read
  · exact False.elim ((Nat.ne_of_gt called) entry)
  · rw [unused] at read
    cases read

/-- A saved argument can be used through return when it was protected
by the call or the entry row. An ordinary reference needs only the
selector backing checked even for unused parameters. -/
theorem Begun.supported {w : Ongoing R} {before : Store} {args : List (String × Held)} {rt : Root → Option Ty}
    (h : Begun w m₁ before args) (checked : Checked w before args rt) {x : String} {t : Ty} {v : Held}
    (param : (x, t, BindMode.ref) ∈ w.body.params) (copy : (entryName x, v) ∈ args)
    (use : (0 < w.call.depth ∨ w.body.inRow x = true) ∨ ∀ q ∈ v.named, q.root.isFrozen = false) :
    selectorRootsLive R.lent m₁.store v = true := by
  obtain ⟨u, direct, saved, _⟩ := entry_pair checked.bind.names checked.bind.copies param
  obtain rfl : u = v := Option.some.inj ((h.root saved).symm.trans (h.root copy))
  rw [h.stored]
  apply bindArgs_live args checked.bind.fresh
  rcases use with used | ordinary
  · exact checked.live param direct used
  rcases checked.values.selectors x t param _ direct with live | ⟨_, _, src⟩
  · exact live
  exact Anchors.live_iff.mpr ⟨src.1, Anchors.anchored_plain ordinary⟩

/-- No place the activation writes at lies strictly above a target of a
reference whose parameter its row writes. -/
theorem Checked.written_apart {w : Ongoing R} {before : Store} {args : List (String × Held)} {rt : Root → Option Ty}
    (h : Checked w before args rt) {y : String} {u : Held} {us : List Place} (passed : (entryName y, u) ∈ args)
    (hu : u.targets = some us) (writes : w.body.writesParam y = true)
    (plain : ∀ c, w.chosen c → c.root.isFrozen = false) :
    ∀ c, w.chosen c → ∀ q ∈ us, Protected c q := by
  intro c chosen q hq
  obtain ⟨f, inRow, cat, v, copied, hc⟩ := h.writes c chosen
  by_cases same : f.path.param = y
  · rw [same] at copied
    obtain rfl : u = v := Option.some.inj ((h.bind.lookup passed).symm.trans (h.bind.lookup copied))
    exact protected_of_proper ((below_passed (h.whole _ passed) hu hc).1 q hq)
  · obtain ⟨f', inRow', eq⟩ := List.any_eq_true.mp writes
    simp only [Bool.and_eq_true, beq_iff_eq] at eq
    have apart := h.apart
    unfold rowsApartHeld at apart
    have one := List.all_eq_true.mp apart f inRow
    simp only [cat, bne_self_eq_false, Bool.false_or] at one
    have two := List.all_eq_true.mp one f' inRow'
    have ne : (f'.path.param == f.path.param) = false := beq_false_of_ne fun h => same (h.symm.trans eq.1)
    simp only [ne, Bool.false_or] at two
    have three := List.all_eq_true.mp two c (by rw [h.bind.lookup copied]; exact hc)
    rw [eq.1, h.bind.lookup passed] at three
    exact rowApartFrom_protected three (ov_covers_refl c) (plain c chosen) (by rw [hu]; exact hq)

/-- The callee's last row leaves what each reference its row reaches selects of
its parameter's type. -/
private theorem last_fits {fn : Nat} {store : Store} {evs : List RowEvent} {out : List Owned} {b : Body Ty}
    (reach : R.Reached n) (run : R.Running n s st f)
    (res : R.result n st f = .ok store evs (.ret out)) (point : ∃ j, R.nodeOf f.point = some (fn, j))
    (body : R.prog[fn]? = some b) {y : String} {T : Ty}
    (param : (y, T, BindMode.ref) ∈ b.params) (inRow : b.inRow y = true) :
    selFitsExcept R.tc store [] T (rootSel store f.act (.refParam y)) = true := by
  obtain ⟨callers, stack⟩ := run.2.2.2.2.2
  obtain ⟨fn', j, b', node, a, left, at'⟩ := SharesKept.at_of reach run res
  obtain ⟨j', point⟩ := point
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans at'.point))
  obtain rfl := Option.some.inj (body.symm.trans at'.body)
  let d : RowDone C P Ty := SharesKept.contextOf reach (allAgree_of_agreeing returnAgrees R n reach) run stack res at'
  have fits : entryTargetsFit R.tc store b f.act [] = true := rowEntryTargetsFit C P Ty d
  have one := List.all_eq_true.mp fits _ param
  simpa [inRow] using one

/-- What a call passed for a reference parameter of type `t`, a reference to
the places `ts`, selects values of the type in the store `before` its row left
and in the store `after` its callee returned from. A range is whole on its
base, and a destination in `dests` that the row left empty is apart from each
place (`dest_apart`). -/
structure FitsAcross (tc : TypeCells Ty) (before after : Store) (dests : List Place) (t : Ty) (v : Held)
    (ts : List Place) : Prop where
  taken : ∀ dest ∈ dests, before.get? dest = none → ∀ q ∈ ts, dest.overlaps q = false
  whole : ∃ r : Root, rangeHeldOk (r, v) = true
  atCall : selFitsExcept tc before [] t v.sel? = true
  atEnd : selFitsExcept tc after [] t v.sel? = true

/-- What a reference selects holds a value where it fits a type. -/
theorem occupied_of {tc : TypeCells Ty} {store : Store} {rt : Root → Option Ty} {t : Ty} {v : Held}
    {ts : List Place} (value : ReferenceAt tc store rt t v) (ht : v.targets = some ts) :
    ∀ q ∈ ts, ∃ w, store.get? q = some (.owned w) := by
  intro q hq
  cases v with
  | owned => cases ht
  | ref =>
    cases ht
    obtain rfl := List.mem_singleton.mp hq
    rcases value with part | word
    · exact EntriesTyped.occupied part.fits
    · exact EntriesTyped.occupied word.fits
  | range =>
    cases ht
    obtain ⟨_, _, _, all⟩ := value
    exact EntriesTyped.occupied (all q hq).fits

/-- The frame of the activation's last row is at a point of its body. -/
theorem Begun.point {w : Ongoing R} {before store : Store} {args : List (String × Held)} {evs : List RowEvent}
    {ctl : Control P} (h : Begun w m₁ before args) (path : RunDirectPath R w.call.strand w.call.depth m₁ n)
    (reach : R.Reached n) (run : R.Running n w.call.strand st f)
    (res : R.result n st f = .ok store evs ctl) (ours : f.act = w.call.act) :
    ∃ j, R.nodeOf f.point = some (w.call.fn, j) := by
  obtain ⟨atEnd, _⟩ := h.under.through h.reached path reach run res
  obtain ⟨above, g, shape, act, here, _⟩ := atEnd.parts run.2.2.1
  obtain ⟨others, frames⟩ := run.2.2.2.2.2
  have order := StackOrder.activationOrder reach (List.mem_of_find?_eq_some run.2.2.1)
  rw [frames] at shape order
  obtain ⟨_, rfl⟩ := (front_order shape order).2.2.2 (ours.trans act.symm)
  exact here

/-- What the activation may write lies in no frozen value. -/
theorem Begun.plain {w : Ongoing R} {before : Store} {args : List (String × Held)} {rt : Root → Option Ty}
    (h : Begun w m₁ before args) (checked : Checked w before args rt) : ∀ c, w.chosen c → c.root.isFrozen = false := by
  intro c chosen
  obtain ⟨e, inRow, cat, v, copied, hc⟩ := checked.writes c chosen
  obtain ⟨y, g, run, act⟩ := h.running
  obtain ⟨callers, stack⟩ := run.2.2.2.2.2
  have found := run.2.2.1
  obtain ⟨above, g', shape, act', point, _⟩ := h.under.parts found
  have order := StackOrder.activationOrder h.reached (List.mem_of_find?_eq_some found)
  have below := h.reached.stack run.2.1 found
  have all := (allAgree_of_agreeing returnAgrees R m₁ h.reached).agree.2 run.2.1 _ y found
  rw [stack] at shape order below
  rw [run.2.2.2.1, stack] at all
  obtain ⟨_, eq⟩ := (front_order shape order).2.2.2 (act.trans act'.symm)
  subst eq
  obtain ⟨j, point⟩ := point
  refine writesNotFrozen callers y.awaited _ _ all.2 below _ j w.body point h.under.body c ?_
  rw [act]
  exact WriteSource.entry_place inRow cat (by rw [h.root copied]; exact hc)

/-- The named constants are the same as the activation begins and once a row of
the call has run. -/
theorem Begun.consts {w : Ongoing R} {before store : Store} {args : List (String × Held)} {evs : List RowEvent}
    {ctl : Control P} (h : Begun w m₁ before args)
    (reach : R.Reached n) (res : R.result n st f = .ok store evs ctl) :
    ConstantsKept.ConstsSame before store := by
  have first : ConstantsKept.ConstsSame before m₁.store := by
    rw [h.stored]
    exact ConstantsKept.bindArgs_consts _ _ _
  refine (first.trans (fun c => (reach.2.2.1.constants c).trans (h.reached.2.2.1.constants c).symm)).trans ?_
  unfold Realized.result at res
  exact ConstantsKept.execRow_consts _ _ res

/-- Binding the arguments leaves an old root. -/
theorem Begun.unmoved {w : Ongoing R} {before : Store} {args : List (String × Held)} (h : Begun w m₁ before args)
    {r : Root} (older : w.Old r) : m₁.store.root? r = before.root? r := by
  rw [h.stored]
  refine bindArgs_other _ _ _ _ fun z eq => ?_
  rw [eq] at older
  exact Ongoing.young (w := w) (a := w.call.act) (x := z) (Nat.le_refl _) older

/-- An activation whose binding holds a value as the callee begins exists. -/
theorem Begun.standing {w : Ongoing R} {before : Store} {args : List (String × Held)} (h : Begun w m₁ before args)
    {q : Place} (present : m₁.store.holds q = true) : Standing q.root m₁.store := by
  intro act name eq
  refine h.reached.2.2.1.inv.bound act name ?_
  rw [← eq]
  cases held : m₁.store.root? q.root with
  | some _ => rfl
  | none =>
    unfold Store.holds at present
    rw [FrameStep.get?_of_root?_none held] at present
    cases present

/-- **The targets of what the written parameters were passed are the holes of
the call**: each place it writes lies under one of them, and each fits its
parameter's type as the activation begins and once its last row has run. -/
theorem Begun.holes {w : Ongoing R} {before store : Store} {args : List (String × Held)} {rt : Root → Option Ty}
    {evs : List RowEvent} {out : List Owned} (h : Begun w m₁ before args) (checked : Checked w before args rt)
    (path : RunDirectPath R w.call.strand w.call.depth m₁ n) (reach : R.Reached n)
    (run : R.Running n w.call.strand st f) (res : R.result n st f = .ok store evs (.ret out))
    (ours : f.act = w.call.act) (r : Root) :
    Holes R.tc rt w.chosen r (written m₁.store w.body w.call.act r) before store := by
  -- What an argument is as its entry copy is what it is as its parameter.
  have both : ∀ {y T}, (y, T, BindMode.ref) ∈ w.body.params → ∀ {u}, (entryName y, u) ∈ args → (y, u) ∈ args := by
    intro y T mem u copy
    obtain ⟨u', one, two, _⟩ := entry_pair checked.bind.names checked.bind.copies mem
    obtain rfl : u = u' := Option.some.inj ((checked.bind.lookup copy).symm.trans (checked.bind.lookup two))
    exact one
  obtain ⟨_, events, trace, spares⟩ := h.under.through h.reached path reach run res
  -- What the references of written parameters select fits at the end.
  have ends : ∀ y T, (y, T, BindMode.ref) ∈ w.body.params → w.body.writesParam y = true → ∀ u,
      (entryName y, u) ∈ args → selFitsExcept R.tc store [] T u.sel? = true := by
    intro y T mem writes u copy
    obtain ⟨us, hu⟩ : ∃ us, u.targets = some us := by
      obtain ⟨u', _, two, some⟩ := entry_pair checked.bind.names checked.bind.copies mem
      obtain rfl : u = u' := Option.some.inj ((checked.bind.lookup copy).symm.trans (checked.bind.lookup two))
      exact Option.isSome_iff_exists.mp some
    obtain ⟨k, _, bound, _⟩ := ExitHistory.recordedAt h.reached _ u us (h.root copy) hu
    have still : lastBind (n.afterRow w.call.strand store evs).trace (.binding f.act (entryName y)) =
        some (k, us, u.support) := by
      rw [trace, ours]
      exact Ongoing.bound_through (w := w) (.inr ⟨y, rfl⟩) events bound spares
    refine entry_selection (ExitHistory.recordedAfter reach run res) still hu ?_
    refine last_fits reach run res (h.point path reach run res ours) h.under.body mem ?_
    obtain ⟨f', inRow, eq⟩ := List.any_eq_true.mp writes
    simp only [Bool.and_eq_true] at eq
    exact List.any_eq_true.mpr ⟨f', inRow, eq.1⟩
  -- A hole is a target of the reference a written parameter was passed.
  have parts : ∀ z ∈ written m₁.store w.body w.call.act r, ∃ y T u us,
      (y, T, BindMode.ref) ∈ w.body.params ∧ w.body.writesParam y = true ∧ (entryName y, u) ∈ args ∧
        u.targets = some us ∧ z ∈ us := by
    intro z hz
    obtain ⟨⟨y, T, mem, writes, hz⟩, _⟩ := mem_written.mp hz
    obtain ⟨u, _, copy, some⟩ := entry_pair checked.bind.names checked.bind.copies mem
    obtain ⟨us, hu⟩ := Option.isSome_iff_exists.mp some
    refine ⟨y, T, u, us, mem, writes, copy, hu, ?_⟩
    simpa [heldTargets, h.root copy, hu] using hz
  refine ⟨fun z hz => (mem_written.mp hz).2, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · intro c chosen inside
    obtain ⟨f', inRow, cat, _, copied, hc⟩ := checked.writes c chosen
    obtain ⟨z, hz, rfl⟩ := heldRowPlaces_target hc
    obtain ⟨T, mem⟩ := rowParameter (reached_rows reach) (List.mem_of_getElem? h.under.body) inRow
    refine ⟨z, mem_written.mpr ⟨⟨f'.path.param, T, mem, ?_, ?_⟩, inside⟩, ov_covers_below _ _⟩
    · exact List.any_eq_true.mpr ⟨f', inRow, by simp [cat]⟩
    · unfold heldTargets
      rw [h.root copied]
      exact hz
  · obtain ⟨y, _, u, us, _, writes, copy, hu, hz⟩ := parts z hz
    exact fun c hc => checked.written_apart copy hu writes (h.plain checked) c hc z hz
  · obtain ⟨y, T, u, us, mem, writes, copy, hu, hz⟩ := parts z hz
    have direct := both mem copy
    exact hole_typed (checked.values.reference y T mem u direct).1
      (fun p ks eq => checked.values.parts y T mem writes p ks (by rw [← eq]; exact direct))
      (ends y T mem writes u copy) (by rw [hu]; exact hz)

/-- What the activation does to a root there before it: from the store it begins
over to the one its last row leaves, writes under the places the call's
written paths select. A place none of them lies strictly above keeps a value. -/
theorem Begun.edits {w : Ongoing R} {before store : Store} {args : List (String × Held)}
    {evs : List RowEvent} {out : List Owned} (h : Begun w m₁ before args)
    (path : RunDirectPath R w.call.strand w.call.depth m₁ n) (reach : R.Reached n)
    (run : R.Running n w.call.strand st f) (res : R.result n st f = .ok store evs (.ret out))
    (ours : f.act = w.call.act) {q : Place} (older : w.Old q.root) (there : before.holds q = true) :
    FrameStep.Edits (WritesUnder.Under w.chosen) q.root before store ∧
      (Spared w.chosen q → store.holds q = true) := by
  obtain ⟨atEnd, _⟩ := h.under.through h.reached path reach run res
  have same := h.unmoved older
  have present : m₁.store.holds q = true := by
    unfold Store.holds at there ⊢
    rw [FrameStep.get?_of_root same]
    exact there
  have stands := h.standing present
  obtain ⟨_, edits, stay⟩ := h.under.moves h.reached.2.2.1 path reach (fun _ => run.2.1) older stands
  obtain ⟨edits', stay'⟩ := atEnd.last reach (allAgree_of_agreeing returnAgrees R n reach) run res ours older
  exact ⟨((FrameStep.Edits.same .refl same).trans edits).trans edits',
    fun spared => stay' q rfl spared (stay q rfl spared (.inl present))⟩

/-- The call compared every selector of the argument against each written entry. -/
theorem Checked.selectors {w : Ongoing R} {before : Store} {args : List (String × Held)} {rt : Root → Option Ty}
    (h : Checked w before args rt) {x : String} {t : Ty} {v : Held}
    (param : (x, t, BindMode.ref) ∈ w.body.params) (passed : (entryName x, v) ∈ args) :
    ∀ c, w.chosen c → ∀ q ∈ v.selectors, c.covers q = false := by
  intro c chosen q hq
  obtain ⟨e, mem, written, _, copied, hc⟩ := h.writes c chosen
  exact (h.keys q ⟨_, param, v, h.bind.lookup passed, hq⟩).2 e mem written c (by rw [h.bind.lookup copied]; exact hc)

/-- **What a reference an activation was passed selects is of its parameter's
type**, as the activation begins and once its last row has run. -/
theorem Begun.fits {w : Ongoing R} {before store : Store} {args : List (String × Held)} {rt : Root → Option Ty}
    {evs : List RowEvent} {out : List Owned} (h : Begun w m₁ before args) (checked : Checked w before args rt)
    (path : RunDirectPath R w.call.strand w.call.depth m₁ n) (reach : R.Reached n)
    (run : R.Running n w.call.strand st f) (res : R.result n st f = .ok store evs (.ret out))
    (ours : f.act = w.call.act) {x : String} {t : Ty} {v : Held} {ts : List Place}
    (param : (x, t, BindMode.ref) ∈ w.body.params) (passed : (entryName x, v) ∈ args) (ht : v.targets = some ts)
    (live : selectorRootsLive R.lent m₁.store v = true)
    (targets : ∀ c, w.chosen c → ∀ q ∈ ts, machineRel.properPrefix c q = false) :
    selFitsExcept R.tc before [] t v.sel? = true ∧ selFitsExcept R.tc store [] t v.sel? = true := by
  -- What an argument is as its entry copy is what it is as its parameter.
  have both : ∀ {y T}, (y, T, BindMode.ref) ∈ w.body.params → ∀ {u}, (entryName y, u) ∈ args → (y, u) ∈ args := by
    intro y T mem u copy
    obtain ⟨u', one, two, _⟩ := entry_pair checked.bind.names checked.bind.copies mem
    obtain rfl : u = u' := Option.some.inj ((checked.bind.lookup copy).symm.trans (checked.bind.lookup two))
    exact one
  obtain ⟨value, ranged⟩ := checked.values.reference x t param v (both param passed)
  obtain ⟨y₁, g₁, run₁, act₁⟩ := h.running
  refine ⟨value.fits ranged, ?_⟩
  obtain ⟨old, _⟩ := h.under.passed_old h.reached run₁ act₁ (h.root passed) ht
  have consts := h.consts reach res
  have law : LawfulCells R.tc := CountRows.cells_lawful reach
  have each : ∀ q ∈ ts, ∀ T, holdsFitExcept R.tc before T q [] = true →
      (typedAt R.tc before rt T q = true ∨ wordTyped R.tc before rt T q = true) →
      holdsFitExcept R.tc store T q [] = true := by
    intro q hq T fit kind
    by_cases constant : ∃ c, q.root = .constant c
    · obtain ⟨c, eq⟩ := constant
      exact FitEdit.fit_of_same (FrameStep.get?_of_root (by rw [eq]; exact consts c)) fit
    have fixed : ∀ c, q.root ≠ .constant c := fun c eq => constant ⟨c, eq⟩
    by_cases inside : q.root.isFrozen = true
    · have kept := (h.frozen path reach run res passed ht live (checked.selectors param passed)).1 q
        (List.mem_append_left _ (List.mem_append_left _ (by rw [ht]; exact hq))) inside
      refine FitEdit.fit_of_same (FrameStep.get?_of_root (kept.trans ?_)) fit
      rw [h.stored]
      refine bindArgs_other _ _ _ _ fun z eq => ?_
      rw [eq] at inside
      cases inside
    have older := (old q hq).resolve_left inside
    have nf : q.root.isFrozen = false := Bool.eq_false_iff.mpr inside
    obtain ⟨value, there⟩ := EntriesTyped.occupied fit
    have present : before.holds q = true := by
      unfold Store.holds
      rw [there]
      rfl
    have spared : Spared w.chosen q :=
      fun c hc => protected_of_proper (targets c hc q hq)
    obtain ⟨whole', stays⟩ := h.edits path reach run res ours older present
    have holds := stays spared
    have holes := h.holes checked path reach run res ours q.root
    rcases kind with typed | word
    · exact WritesUnder.fits_after law fixed nf whole' holes rfl spared typed fit holds
    · exact WritesUnder.word_after law fixed nf whole' holes rfl spared word fit
  cases v with
  | owned => cases ht
  | ref q ks =>
    obtain rfl : [q] = ts := Option.some.inj ht
    rcases value with part | word
    · exact each q (List.mem_singleton_self q) t part.fits (.inl part.typed)
    · exact each q (List.mem_singleton_self q) t word.fits (.inr word.word)
  | range base es ks =>
    obtain rfl : es = ts := Option.some.inj ht
    obtain ⟨_, el, elem, all⟩ := value
    have found : R.tc.rangeElem? t = some el := by
      cases hr : R.tc.rangeElem? t with
      | none => simp [Held.base, hr] at ranged
      | some _ => exact (rangeElem_eq hr).symm.trans elem
    simp only [Held.sel?, selFitsExcept, found]
    exact List.all_eq_true.mpr fun q hq => each q hq el (all q hq).fits (.inl (all q hq).typed)

/-- **What a reference parameter was passed is valid when the activation
returns**, and a place it names holds a value as the activation begins and at
its return, where no written place is above what the reference needs. -/
theorem Begun.returned {w : Ongoing R} {before store : Store} {args : List (String × Held)} {rt : Root → Option Ty}
    {evs : List RowEvent} {out : List Owned} (h : Begun w m₁ before args) (checked : Checked w before args rt)
    (path : RunDirectPath R w.call.strand w.call.depth m₁ n) (reach : R.Reached n)
    (run : R.Running n w.call.strand st f) (res : R.result n st f = .ok store evs (.ret out))
    (ours : f.act = w.call.act) {x : String} {t : Ty} {v : Held} (param : (x, t, BindMode.ref) ∈ w.body.params)
    (held : m₁.store.root? (.binding w.call.act x) = some v)
    (use : (0 < w.call.depth ∨ w.body.inRow x = true) ∨ ∀ q ∈ v.named, q.root.isFrozen = false)
    (apart : ∀ u ts, (entryName x, u) ∈ args → u.targets = some ts → ∀ c, w.chosen c →
      (∀ q ∈ ts, machineRel.properPrefix c q = false) ∧ ∀ q ∈ u.support.places, c.covers q = false) :
    refValid (n.afterRow w.call.strand store evs).trace (.binding f.act (entryName x)) = true ∧
      ∀ q ks, v = .ref q ks → (m₁.store.get? q).isSome = true ∧ (store.get? q).isSome = true := by
  obtain ⟨u, one, two, refers⟩ := entry_pair checked.bind.names checked.bind.copies param
  obtain rfl : u = v := Option.some.inj ((h.root one).symm.trans held)
  obtain ⟨ts, ht⟩ := Option.isSome_iff_exists.mp refers
  have clear := apart u ts two ht
  have live := h.supported checked param two use
  refine ⟨?_, fun q ks eq => ?_⟩
  · rw [ours]
    exact (h.kept path reach run res two ht live (fun c hc => (clear c hc).1) fun c hc => (clear c hc).2).2
  obtain ⟨first, last⟩ := h.fits checked path reach run res ours param two ht live (fun c hc => (clear c hc).1)
  obtain ⟨y₁, g₁, run₁, act₁⟩ := h.running
  have older := (h.under.passed_old h.reached run₁ act₁ (h.root two) ht).1
  subst eq
  cases ht
  simp only [Held.sel?, selFitsExcept] at first last
  obtain ⟨a, there⟩ := EntriesTyped.occupied first
  obtain ⟨b, after⟩ := EntriesTyped.occupied last
  have same : m₁.store.root? q.root = before.root? q.root := by
    rw [h.stored]
    refine bindArgs_other _ _ _ _ fun z eq => ?_
    have old := older q (List.mem_singleton_self q)
    rw [eq] at old
    exact Ongoing.young (w := w) (a := w.call.act) (x := z) (Nat.le_refl _) (old.resolve_left (by simp [Root.isFrozen]))
  rw [FrameStep.get?_of_root same, there, after]
  exact ⟨rfl, rfl⟩

/-- A parameter that holds a reference as the activation begins is a reference
parameter. -/
theorem Begun.reference {w : Ongoing R} {before : Store} {args : List (String × Held)} {rt : Root → Option Ty}
    (h : Begun w m₁ before args) (checked : Checked w before args rt) {x : String} {t : Ty} {mode : BindMode}
    (param : (x, t, mode) ∈ w.body.params) {v : Held} (held : m₁.store.root? (.binding w.call.act x) = some v)
    (refers : ∀ a, v ≠ .owned a) : mode = .ref := by
  cases mode with
  | ref => rfl
  | own =>
    obtain ⟨a, mem, _⟩ := checked.values.owned x t param
    exact absurd (Option.some.inj (held.symm.trans (h.root mem))) (refers a)

/-- Empty destinations are apart from every reference argument, even
those through which the contract reads nothing. The call check supplies
the actual argument index also for an update with an owned first parameter. -/
theorem call_checked_with_destinations {callers : List (Frame P)} {fn' j' : Nat} {store₀ : Store} {evs₀ : List RowEvent}
    {entry resume : P} {args : List (String × Held)} {dests : List Place} {b' b : Body Ty}
    {node' : Node Ty} {e : Ev Ty} {callee : Nat} {writes : List (RPlace Ty)}
    (made : R.StepFrom m₀ s st₀ m₁) (after : R.Reached m₁) (pending : st₀.pending = []) (mode : st₀.mode = .run)
    (stack : st₀.frames = g₀ :: callers)
    (row : R.result m₀ st₀ g₀ = .ok store₀ evs₀ (.call entry args dests resume))
    (point : R.nodeOf g₀.point = some (fn', j')) (caller : R.prog[fn']? = some b')
    (node : b'.nodes[j']? = some node') (last : node'.evs.getLast? = some e)
    (called : e.callee = some (callee, writes)) (body : R.prog[callee]? = some b) :
    ∃ pos : 0 < (m₀.counts g₀.origin).acts,
      Begun (calling R m₀ s st₀ g₀ callers store₀ resume args writes callee b pos) m₁ store₀ args ∧
      Checked (calling R m₀ s st₀ g₀ callers store₀ resume args writes callee b pos) store₀ args
        (R.rootTy st₀.frames store₀) ∧
      (∀ x t, (x, t, BindMode.ref) ∈ b.params → ∀ v ts, (entryName x, v) ∈ args →
        v.targets = some ts → ∀ dest ∈ dests, store₀.get? dest = none → ∀ q ∈ ts, dest.overlaps q = false) ∧
      ∀ {j : Nat} {x : String} {t : Ty} {v : Held} {ts : List Place}, b.params[j + callOffset e]? = some (x, t, .ref) →
        (entryName x, v) ∈ args → v.targets = some ts →
        (∀ a, R.stateAt fn' j' = some a →
          ReadApart (ctxAt R.tc (R.pr fn') b' j') (stateBeforeLast (ctxAt R.tc (R.pr fn') b' j') a node'.evs) b
            (callActuals e) (callOffset e) j) →
        (∀ dest ∈ dests, store₀.get? dest = none → ∀ q ∈ ts, dest.overlaps q = false) ∧
          ∀ c, (calling R m₀ s st₀ g₀ callers store₀ resume args writes callee b pos).chosen c →
            (∀ q ∈ ts, machineRel.properPrefix c q = false) ∧ ∀ q ∈ v.support.places, c.covers q = false := by
  have run₀ := SharesKept.running_of made pending mode stack
  -- The calling row as chapter 7 reads it.
  obtain ⟨fn, i, b₁, n₁, a, left, at'⟩ := SharesKept.at_of_outside made.1 run₀ row
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans at'.point))
  obtain rfl := Option.some.inj (caller.symm.trans at'.body)
  obtain rfl := Option.some.inj (node.symm.trans at'.atNode)
  let d : RowDone C P Ty := SharesKept.contextOf made.1 made.2.2.2.2.2.1 run₀ stack row at'
  have outside : StackOrder.ArgumentsOutside (g₀.origin, (m₀.counts g₀.origin).acts) args :=
    StackOrder.arguments d.toRowWhole
  have fresh : ∀ y u, (Root.binding (g₀.origin, (m₀.counts g₀.origin).acts) y, u) ∉ store₀.roots := by
    intro y u old
    have none : store₀.root? (.binding (g₀.origin, (m₀.counts g₀.origin).acts) y) = none :=
      StatementBindings.fresh_root made.1 row (fun inside =>
        Nat.lt_irrefl _ (made.1.2.2.1.placed.2.2.number _ inside)) y
    unfold Store.root? at none
    have no := List.find?_eq_none.mp (Option.map_eq_none_iff.mp none) _ old
    simp at no
  obtain ⟨enter, bind, whole, apart⟩ : R.nodeOf entry = some (callee, 0) ∧
      EntryBindings b store₀ (g₀.origin, (m₀.counts g₀.origin).acts) args ∧ _ ∧ _ :=
    call_parts d rfl last called body fresh
  have values : ArgumentValues R.tc store₀ (R.rootTy st₀.frames store₀) b args
      (LiveSupport R.lent store₀) :=
    callValues_of_obligations rowEventsAgreeShared otherStrandsAgree rowBoundarySelected made pending mode stack row
      enter body
  obtain ⟨pos, begun⟩ := call_begun made after pending mode stack row point caller node last called body
  have clear : ∀ x t, (x, t, BindMode.ref) ∈ b.params → ∀ v ts, (entryName x, v) ∈ args →
      v.targets = some ts → ∀ dest ∈ dests, store₀.get? dest = none → ∀ q ∈ ts, dest.overlaps q = false := by
    intro x t member v ts passed ht dest mem gone
    obtain ⟨k, atIndex⟩ := List.mem_iff_getElem?.mp member
    obtain ⟨_, _, j, _, position, _⟩ := (d.checkedCall rfl last called body).2.atParam bind atIndex
    rw [position] at atIndex
    obtain ⟨u, one, two, _⟩ := entry_pair bind.names bind.copies member
    obtain rfl : v = u := Option.some.inj ((bind.lookup passed).symm.trans (bind.lookup two))
    have filled := occupied_of (values.reference x t member v one).1 ht
    exact dest_apart d rfl last called body fresh atIndex passed ht filled mem gone
  refine ⟨pos, begun, ⟨bind, whole, apart,
    ⟨values.owned, values.reference, fun x t p v a => .inl (values.selectors x t p v a), values.parts⟩,
    d.calleeKeysApart rfl enter body fresh outside, ?_⟩, clear, ?_⟩
  · rintro c ⟨_, _, _, f', inRow, cat, h, copied, hc⟩
    exact ⟨f', inRow, cat, h, copied, hc⟩
  intro j x t v ts param passed ht read
  exact ⟨clear x t (List.mem_of_getElem? param) v ts passed ht,
    passed_apart d rfl last called body fresh outside param passed ht (read a at'.state)⟩

/-- **What a call's row checked holds of the activation it begins**: `m₀` makes
the call and `m₁` is the machine after it. Of a reference passed to a parameter
the callee's contract reads through (`ReadApart`), no place the call may write
is above what the reference needs, nor is a destination the row left empty. -/
theorem call_checked {callers : List (Frame P)} {fn' j' : Nat} {store₀ : Store} {evs₀ : List RowEvent}
    {entry resume : P} {args : List (String × Held)} {dests : List Place} {b' b : Body Ty}
    {node' : Node Ty} {e : Ev Ty} {callee : Nat} {writes : List (RPlace Ty)}
    (made : R.StepFrom m₀ s st₀ m₁) (after : R.Reached m₁) (pending : st₀.pending = []) (mode : st₀.mode = .run)
    (stack : st₀.frames = g₀ :: callers)
    (row : R.result m₀ st₀ g₀ = .ok store₀ evs₀ (.call entry args dests resume))
    (point : R.nodeOf g₀.point = some (fn', j')) (caller : R.prog[fn']? = some b')
    (node : b'.nodes[j']? = some node') (last : node'.evs.getLast? = some e)
    (called : e.callee = some (callee, writes)) (body : R.prog[callee]? = some b) :
    ∃ pos : 0 < (m₀.counts g₀.origin).acts,
      Begun (calling R m₀ s st₀ g₀ callers store₀ resume args writes callee b pos) m₁ store₀ args ∧
      Checked (calling R m₀ s st₀ g₀ callers store₀ resume args writes callee b pos) store₀ args
        (R.rootTy st₀.frames store₀) ∧
      ∀ {j : Nat} {x : String} {t : Ty} {v : Held} {ts : List Place}, b.params[j + callOffset e]? = some (x, t, .ref) →
        (entryName x, v) ∈ args → v.targets = some ts →
        (∀ a, R.stateAt fn' j' = some a →
          ReadApart (ctxAt R.tc (R.pr fn') b' j') (stateBeforeLast (ctxAt R.tc (R.pr fn') b' j') a node'.evs) b
            (callActuals e) (callOffset e) j) →
        (∀ dest ∈ dests, store₀.get? dest = none → ∀ q ∈ ts, dest.overlaps q = false) ∧
          ∀ c, (calling R m₀ s st₀ g₀ callers store₀ resume args writes callee b pos).chosen c →
            (∀ q ∈ ts, machineRel.properPrefix c q = false) ∧ ∀ q ∈ v.support.places, c.covers q = false := by
  obtain ⟨pos, begun, checked, _, rest⟩ :=
    call_checked_with_destinations made after pending mode stack row point caller node last called body
  exact ⟨pos, begun, checked, rest⟩

/-- A call has a live source for every reference it binds, even if
the callee's row omits the parameter. Recover the formal from the
argument list, without consulting saved copies in earlier frames. -/
theorem Begun.call_live {w : Ongoing R} {before : Store} {args : List (String × Held)} {rt : Root → Option Ty}
    (h : Begun w m₁ before args) (checked : Checked w before args rt) (called : 0 < w.call.depth)
    {name : String} {v : Held} {ts : List Place} (arg : (name, v) ∈ args) (ht : v.targets = some ts) :
    selectorRootsLive R.lent m₁.store v = true := by
  obtain ⟨x, t, param, direct⟩ := checked.bind.reference_arg checked.values
    (checked.bind.lookup arg) (by rw [ht]; rfl)
  rw [h.stored]
  exact bindArgs_live args checked.bind.fresh (checked.live param direct (.inl called))

/-- `Begun.kept` of the activation a call makes: `m₀` makes the call
and `m₁` is the machine after it; `n` is the machine whose row is the callee's
last, with no return of the call between. The entry binding of a reference the
call passes is the one the call made, and valid, once that row has run. -/
theorem passed_valid {callers : List (Frame P)} {fn' j' : Nat} {store₀ store : Store} {evs₀ evs : List RowEvent}
    {ctl : Control P} {entry resume : P} {args : List (String × Held)} {dests : List Place} {b' b : Body Ty}
    {node' : Node Ty} {e : Ev Ty} {callee : Nat} {writes : List (RPlace Ty)}
    (made : R.StepFrom m₀ s st₀ m₁) (pending : st₀.pending = []) (mode : st₀.mode = .run)
    (stack : st₀.frames = g₀ :: callers)
    (row : R.result m₀ st₀ g₀ = .ok store₀ evs₀ (.call entry args dests resume))
    (point : R.nodeOf g₀.point = some (fn', j')) (caller : R.prog[fn']? = some b')
    (node : b'.nodes[j']? = some node') (last : node'.evs.getLast? = some e)
    (called : e.callee = some (callee, writes)) (body : R.prog[callee]? = some b)
    (path : RunDirectPath R s st₀.frames.length m₁ n) (reach : R.Reached n)
    (run : R.Running n s st f) (res : R.result n st f = .ok store evs ctl)
    {x : String} {v : Held} {ts : List Place} (passed : (entryName x, v) ∈ args) (ht : v.targets = some ts)
    (targets : ∀ c, CallScope.CallWritten R.tc (R.val m₀ g₀) store₀ g₀.act args writes b c → ∀ q ∈ ts,
      machineRel.properPrefix c q = false)
    (support : ∀ c, CallScope.CallWritten R.tc (R.val m₀ g₀) store₀ g₀.act args writes b c → ∀ q ∈ v.support.places,
      c.covers q = false) :
    (∃ i, lastBind (n.afterRow s store evs).trace
        (.binding (g₀.origin, (m₀.counts g₀.origin).acts) (entryName x)) = some (i, ts, v.support)) ∧
      refValid (n.afterRow s store evs).trace
        (.binding (g₀.origin, (m₀.counts g₀.origin).acts) (entryName x)) = true := by
  have after := reach.earlier made.next_reached.2.2.1 (CallScope.reaches_of_above path.above)
  obtain ⟨_, begun, checked, _⟩ :=
    call_checked made after pending mode stack row point caller node last called body
  exact begun.kept path reach run res passed ht (begun.call_live checked (call_depth stack) passed ht)
    targets support

/-- **A reference the callee's contract reads through is valid at its return**
(`passed_valid`), from the comparison the call made (`ReadApart`). -/
theorem passed_kept {callers : List (Frame P)} {fn' j' : Nat} {store₀ store : Store} {evs₀ evs : List RowEvent}
    {ctl : Control P} {entry resume : P} {args : List (String × Held)} {dests : List Place} {b' b : Body Ty}
    {node' : Node Ty} {e : Ev Ty} {callee : Nat} {writes : List (RPlace Ty)}
    (made : R.StepFrom m₀ s st₀ m₁) (pending : st₀.pending = []) (mode : st₀.mode = .run)
    (stack : st₀.frames = g₀ :: callers)
    (row : R.result m₀ st₀ g₀ = .ok store₀ evs₀ (.call entry args dests resume))
    (point : R.nodeOf g₀.point = some (fn', j')) (caller : R.prog[fn']? = some b')
    (node : b'.nodes[j']? = some node') (last : node'.evs.getLast? = some e)
    (called : e.callee = some (callee, writes)) (body : R.prog[callee]? = some b)
    (path : RunDirectPath R s st₀.frames.length m₁ n) (reach : R.Reached n)
    (run : R.Running n s st f) (res : R.result n st f = .ok store evs ctl)
    {j : Nat} {x : String} {t : Ty} {v : Held} {ts : List Place}
    (param : b.params[j + callOffset e]? = some (x, t, .ref)) (passed : (entryName x, v) ∈ args)
    (ht : v.targets = some ts)
    (read : ∀ a, R.stateAt fn' j' = some a →
      ReadApart (ctxAt R.tc (R.pr fn') b' j') (stateBeforeLast (ctxAt R.tc (R.pr fn') b' j') a node'.evs) b
        (callActuals e) (callOffset e) j) :
    (∃ i, lastBind (n.afterRow s store evs).trace
        (.binding (g₀.origin, (m₀.counts g₀.origin).acts) (entryName x)) = some (i, ts, v.support)) ∧
      refValid (n.afterRow s store evs).trace
        (.binding (g₀.origin, (m₀.counts g₀.origin).acts) (entryName x)) = true := by
  have after := reach.earlier made.next_reached.2.2.1 (CallScope.reaches_of_above path.above)
  obtain ⟨_, begun, checked, clear⟩ :=
    call_checked made after pending mode stack row point caller node last called body
  have apart := (clear param passed ht read).2
  exact begun.kept path reach run res passed ht (begun.call_live checked (call_depth stack) passed ht)
    (fun c hc => (apart c hc).1) fun c hc => (apart c hc).2

/-- `Begun.fits` of the activation a call makes: `m₀` makes the call and `n` is
the machine whose row is the callee's last. The machine `m₁` in which the callee
begins binds the reference. -/
theorem passed_fits {callers : List (Frame P)} {fn' j' : Nat} {store₀ store : Store} {evs₀ evs : List RowEvent}
    {out : List Owned} {entry resume : P} {args : List (String × Held)} {dests : List Place} {b' b : Body Ty}
    {node' : Node Ty} {e : Ev Ty} {callee : Nat} {writes : List (RPlace Ty)}
    (made : R.StepFrom m₀ s st₀ m₁) (pending : st₀.pending = []) (mode : st₀.mode = .run)
    (stack : st₀.frames = g₀ :: callers)
    (row : R.result m₀ st₀ g₀ = .ok store₀ evs₀ (.call entry args dests resume))
    (point : R.nodeOf g₀.point = some (fn', j')) (caller : R.prog[fn']? = some b')
    (node : b'.nodes[j']? = some node') (last : node'.evs.getLast? = some e)
    (called : e.callee = some (callee, writes)) (body : R.prog[callee]? = some b)
    (path : RunDirectPath R s st₀.frames.length m₁ n) (reach : R.Reached n)
    (run : R.Running n s st f) (res : R.result n st f = .ok store evs (.ret out))
    (ours : f.act = (g₀.origin, (m₀.counts g₀.origin).acts))
    {j : Nat} {x : String} {t : Ty} {v : Held} {ts : List Place}
    (param : b.params[j + callOffset e]? = some (x, t, .ref)) (passed : (entryName x, v) ∈ args)
    (ht : v.targets = some ts)
    (read : ∀ a, R.stateAt fn' j' = some a →
      ReadApart (ctxAt R.tc (R.pr fn') b' j') (stateBeforeLast (ctxAt R.tc (R.pr fn') b' j') a node'.evs) b
        (callActuals e) (callOffset e) j) :
    (∃ r, m₁.store.root? r = some v) ∧ FitsAcross R.tc store₀ store dests t v ts := by
  have after := reach.earlier made.next_reached.2.2.1 (CallScope.reaches_of_above path.above)
  obtain ⟨pos, begun, checked, clear⟩ := call_checked made after pending mode stack row point caller node last called body
  obtain ⟨taken, targets⟩ := clear param passed ht read
  have fits := begun.fits checked path reach run res ours (List.mem_of_getElem? param) passed ht
    (begun.call_live checked (call_depth stack) passed ht) fun c hc => (targets c hc).1
  exact ⟨⟨_, begun.root passed⟩, taken, ⟨.binding g₀.act x, checked.whole _ passed _⟩, fits.1, fits.2⟩

end CallWrites
end Kernel
