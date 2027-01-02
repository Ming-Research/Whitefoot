module

public import Whitefoot.OwnProofs.TailArguments

/-!
# What the parameters of a self-tail transfer receive

Each reference a self-tail transfer passes selects, where the row ends, a part
of its parameter's type that holds a fitting value, or a descriptor word where
the row does not write through the parameter (`RowDone.tailValues`). The
argument's own store checks its formation (`eventSources`). What it selects
lies outside the activation (`tail_outside`), and the operands of the call
change nothing there (`RowOperands.Agree`), so the formation selects the same
before the call's event, where the holder it starts from is known to fit
(`RowBoundarySelected`), and at the row's end.
-/

@[expose] public section


namespace Kernel

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- A place under no binding of an activation lies outside it. -/
theorem outsideAct_of_free {act : ActId} {q : Place} (h : ∀ y, q.root ≠ .binding act y) :
    outsideAct act q = true := by
  unfold outsideAct
  split
  · rename_i a y eq
    refine bne_iff_ne.mpr ?_
    rintro rfl
    exact h y eq
  · rfl

/-! ## What a place holds under an unchanged root -/

section SameRoot
variable {tc : TypeCells Ty} {s u : Store} {rt : Root → Option Ty} {t : Ty} {q : Place}

omit [DecidableEq Ty] in
private theorem present_of_fit (bound : FrameStep.Bound u) {w : Owned} (get : u.get? q = some (.owned w)) :
    u.placeExists q = true := by
  refine (rel_placeExists_of_get ?_ get).1
  intro r hr
  cases r with
  | binding act name => exact List.contains_iff_mem.mpr (bound act name hr)
  | _ => rfl

theorem TargetAt.sameRoot (h : TargetAt tc s rt t q) (bound : FrameStep.Bound u)
    (same : u.root? q.root = s.root? q.root) : TargetAt tc u rt t q := by
  have get : u.get? q = s.get? q := StateProof.get?_of_same_root q same
  have fits : holdsFitExcept tc u t q [] = true := (holdsFitExcept_same get).trans h.fits
  obtain ⟨_, value⟩ := FirstEvent.owned_fit fits
  exact ⟨present_of_fit bound value, fits, (CallFill.typed_root same).trans h.typed⟩

theorem WordAt.sameRoot (h : WordAt tc s rt t q) (bound : FrameStep.Bound u)
    (same : u.root? q.root = s.root? q.root) : WordAt tc u rt t q := by
  have get : u.get? q = s.get? q := StateProof.get?_of_same_root q same
  have fits : holdsFitExcept tc u t q [] = true := (holdsFitExcept_same get).trans h.fits
  obtain ⟨_, value⟩ := FirstEvent.owned_fit fits
  exact ⟨present_of_fit bound value, fits,
    (wordTyped_congr rfl (StateProof.get?_of_same_root (⟨q.root, []⟩ : Place) same)).trans h.word⟩

theorem PlacedAt.sameRoot {sel : Sel} {r : Root} (h : PlacedAt tc s rt t sel) (under : RowOperands.under r sel)
    (bound : FrameStep.Bound u) (same : u.root? r = s.root? r) : PlacedAt tc u rt t sel := by
  rcases h with part | ⟨q, rfl, word⟩
  · left
    cases sel with
    | one q =>
      have root : q.root = r := under
      exact TargetAt.sameRoot part bound (by rw [root]; exact same)
    | elems b es =>
      obtain ⟨ok, e, elem, all⟩ := part
      exact ⟨ok, e, elem, fun q hq => (all q hq).sameRoot bound (by rw [under.2 q hq]; exact same)⟩
  · have root : q.root = r := under
    exact .inr ⟨q, rfl, word.sameRoot bound (by rw [root]; exact same)⟩

theorem ReferenceAt.sameRoot {v : Held} {sel : Sel} {r : Root} (h : ReferenceAt tc s rt t v)
    (picked : v.sel? = some sel) (under : RowOperands.under r sel) (bound : FrameStep.Bound u)
    (same : u.root? r = s.root? r) : ReferenceAt tc u rt t v := by
  cases v with
  | owned => cases picked
  | ref q =>
    obtain rfl : Sel.one q = sel := Option.some.inj picked
    have root : q.root = r := under
    have here : u.root? q.root = s.root? q.root := by rw [root]; exact same
    rcases h with part | word
    · exact Or.inl (part.sameRoot bound here)
    · exact Or.inr (word.sameRoot bound here)
  | range b es =>
    obtain rfl : Sel.elems b es = sel := Option.some.inj picked
    obtain ⟨ok, e, elem, all⟩ := h
    exact ⟨ok, e, elem, fun q hq => (all q hq).sameRoot bound (by rw [under.2 q hq]; exact same)⟩

omit [DecidableEq Ty] in
/-- A reference a store holds selects under one root. -/
theorem Held.selects_under (ranges : rangesWellFormed s = true) {r : Root} {v : Held} {sel : Sel}
    (held : s.root? r = some v) (picked : v.sel? = some sel) :
    RowOperands.under (RowOperands.anchor sel).root sel := by
  cases v with
  | owned => cases picked
  | ref q =>
    obtain rfl : Sel.one q = sel := Option.some.inj picked
    exact rfl
  | range b es =>
    obtain rfl : Sel.elems b es = sel := Option.some.inj picked
    refine ⟨rfl, fun e he => ?_⟩
    obtain ⟨k, rfl⟩ := (ov_root_range ranges held).1 e he
    rfl

end SameRoot

/-! ## Where a passed reference is formed -/

section Formation
open RowOperands
variable {d : RowDone C P Ty} {sa : AState Ty} {p : RPlace Ty} {z : Sel}

/-- What a passed reference that selects outside the activation starts at. -/
inductive OuterStart (d : RowDone C P Ty) (sa : AState Ty) : RPlace Ty → Prop where
  | constant (x : String) (xs : List (StepR Ty)) (nd : .deref ∉ xs) : OuterStart d sa ⟨.constant x, xs⟩
  | holder (g : Holder Ty) (t : Ty) (xs : List (StepR Ty)) (mem : g ∈ sa.holders) (valid : g.invalid = none)
      (decl : d.b.decl? g.name = some (t, .ref)) (nd : .deref ∉ xs) :
      OuterStart d sa ⟨.binding g.name, .deref :: xs⟩

/-- No such reference is formed from a binding of the activation. -/
theorem ArgumentOrigin.outer (origin : ArgumentOrigin d.b sa p)
    (formed : resolveFormation d.context (d.R.val d.m d.f) d.store d.f.act [] p = some z)
    (away : ∀ y, (anchor z).root ≠ .binding d.f.act y) : OuterStart d sa p := by
  cases origin with
  | own x t xs _ _ nd =>
    exfalso
    unfold resolveFormation at formed
    rw [RowBinding.direct_resolution (p := ⟨.binding x, xs⟩) nd] at formed
    exact away x (under_anchor (fold_under (R := .binding d.f.act x) xs (.one (Place.binding d.f.act x)) z rfl nd
      formed))
  | constant x _ xs _ nd => exact .constant x xs nd
  | holder g t xs decl mem valid nd _ => exact .holder g t xs mem valid decl nd

/-- The activation's operands leave its reference variables as they are. -/
private theorem reference_kept {u w : Store} (agree : Agree d.b d.f.act u w) {name : String} {t : Ty}
    (decl : d.b.decl? name = some (t, .ref)) :
    u.root? (.binding d.f.act name) = w.root? (.binding d.f.act name) :=
  agree _ fun y written eq => ref_not_written decl (by
    obtain ⟨_, rfl⟩ := Root.binding.inj eq
    exact written)

omit [Code C P] [DecidableEq Ty] in
private theorem isRef_of_decl {b : Body Ty} {name : String} {t : Ty} (decl : b.decl? name = some (t, .ref)) :
    b.isRef name = true := by
  simp [Body.isRef, decl]

/-- What the holder a passed reference starts from selects at the row's end,
from which the formation goes on under the same root. -/
theorem holderStart {g : Holder Ty} {t : Ty} {xs : List (StepR Ty)} (decl : d.b.decl? g.name = some (t, .ref))
    (nd : .deref ∉ xs)
    (formed : resolveFormation d.context (d.R.val d.m d.f) d.store d.f.act [] ⟨.binding g.name, .deref :: xs⟩ =
      some z) :
    ∃ v x, d.store.root? (.binding d.f.act g.name) = some v ∧ v.sel? = some x ∧
      stepsFrom d.R.tc (d.R.val d.m d.f) d.store x xs = some z ∧
      under (anchor z).root x := by
  have hr : d.context.body.isRef g.name = true := isRef_of_decl decl
  simp only [resolveFormation, resolvePlaceWith, hr, ↓reduceIte, List.lookup] at formed
  cases he : (d.store.root? (.binding d.f.act g.name)).bind Held.sel? with
  | none =>
    rw [he, ov_formation_none] at formed
    contradiction
  | some x =>
    rw [he] at formed
    obtain ⟨v, held, picked⟩ := Option.bind_eq_some_iff.mp he
    have ranges := (Bool.and_eq_true_iff.mp (rowHeldWellFormed C P Ty d.toRowContext)).2
    have here := Held.selects_under ranges held picked
    have last := under_anchor (fold_under xs x z here nd formed)
    exact ⟨v, x, held, picked, formed, by rw [last]; exact here⟩

/-- Where the stores agree, the reference is formed the same. -/
theorem OuterStart.formedAt (start : OuterStart d sa p) {u : Store} (agree : Agree d.b d.f.act u d.store)
    (formed : resolveFormation d.context (d.R.val d.m d.f) d.store d.f.act [] p = some z)
    (away : ∀ y, (anchor z).root ≠ .binding d.f.act y) :
    resolveFormation d.context (d.R.val d.m d.f) u d.f.act [] p = some z := by
  have root := (agree _ fun y _ => away y).symm
  cases start with
  | constant x xs nd =>
    unfold resolveFormation at formed ⊢
    rw [RowBinding.direct_resolution (p := ⟨.constant x, xs⟩) nd] at formed ⊢
    exact fold_congr xs (.one ⟨.constant x, []⟩) z nd formed root
  | holder g t xs _ _ decl nd =>
    obtain ⟨v, x, held, picked, steps, _⟩ := holderStart decl nd formed
    have hr : d.context.body.isRef g.name = true := isRef_of_decl decl
    have before : (u.root? (.binding d.f.act g.name)).bind Held.sel? = some x := by
      rw [reference_kept agree decl, held]
      exact picked
    simp only [resolveFormation, resolvePlaceWith, hr, ↓reduceIte, List.lookup, before]
    exact fold_congr xs x z nd steps root

/-- The argument's own check in the store `now` selects what is passed, and
each step it takes from there is checked in that store. -/
theorem OuterStart.checkedAt (start : OuterStart d sa p) {pre : List (Ev Ty)} {s now : Store}
    {prior : List RowEvent} {y : Sel} {rt : Root → Option Ty} (cut : d.boundary pre s prior)
    (early : Agree d.b d.f.act s d.store) (late : Agree d.b d.f.act now d.store)
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store now rt d.f.act (d.captures pre).refs p = some y)
    (formed : resolveFormation d.context (d.R.val d.m d.f) d.store d.f.act [] p = some z)
    (away : ∀ y, (anchor z).root ≠ .binding d.f.act y) :
    y = z ∧ CallReplay.Checked d.R.tc (d.R.val d.m d.f) now rt d.f.act p z := by
  have root := (late _ fun y _ => away y).symm
  have path {xs : List (StepR Ty)} {x : Sel} (nd : .deref ∉ xs)
      (steps : stepsFrom d.R.tc (d.R.val d.m d.f) d.store x xs = some z)
      (checked : xs.foldl (fun (o : Option Sel) a => o.bind fun w =>
        RowEdit.freshStep d.R.tc (d.R.val d.m d.f) now rt w a) (some x) = some y) :
      y = z ∧ CallReplay.Walk d.R.tc (d.R.val d.m d.f) now rt x xs z := by
    have walk := CallReplay.Walk.of_fresh checked
    have here : stepsFrom d.R.tc (d.R.val d.m d.f) now x xs = some z :=
      fold_congr xs x z nd steps root
    obtain rfl := Option.some.inj (walk.steps.symm.trans here)
    exact ⟨rfl, walk⟩
  cases start with
  | constant x xs nd =>
    unfold resolveFormation at formed
    unfold RowEdit.fresh at fresh
    rw [RowBinding.direct_resolution (p := ⟨.constant x, xs⟩) nd] at formed fresh
    obtain ⟨eq, walk⟩ := path (x := .one ⟨.constant x, []⟩) nd formed fresh
    exact ⟨eq, walk.checked (p := ⟨.constant x, []⟩) ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ no => by cases no⟩⟩
  | holder g t xs _ _ decl nd =>
    obtain ⟨v, x, held, picked, steps, _⟩ := holderStart decl nd formed
    have hr : d.context.body.isRef g.name = true := isRef_of_decl decl
    have at_ {u : Store} (agree : Agree d.b d.f.act u d.store) :
        (u.root? (.binding d.f.act g.name)).bind Held.sel? = some x := by
      rw [reference_kept agree decl, held]
      exact picked
    have middle := at_ late
    have checked : xs.foldl (fun (o : Option Sel) a => o.bind fun w =>
        RowEdit.freshStep d.R.tc (d.R.val d.m d.f) now rt w a) (some x) = some y := by
      rcases RowBinding.boundary_lookup (d := d.toRowContext.toInput) cut (at_ early) with absent | captured
      · simp only [RowEdit.fresh, resolvePlaceWith, formationStore, hr, ↓reduceIte, absent, middle] at fresh
        exact fresh
      · simp only [RowEdit.fresh, resolvePlaceWith, hr, ↓reduceIte, captured] at fresh
        exact fresh
    obtain ⟨eq, walk⟩ := path nd steps checked
    exact ⟨eq, walk.checked (CallReplay.held_start d.R.tc (d.R.val d.m d.f) rt d.f.act middle)⟩

end Formation

/-! ## The holders at a boundary -/

/-- A valid holder whose selection lies outside the activation selects, at an
event boundary, what its declared type says, holding a fitting value. -/
theorem RowDone.heldPlaced (d : RowDone C P Ty) (selected : RowBoundarySelected) {pre : List (Ev Ty)}
    {before : Store} {prior : List RowEvent} (cut : d.boundary pre before prior)
    (waits : d.ctl.waitingBinder d.node = []) (none_ : d.ctl.pendingDest = [])
    (agree : RowOperands.Agree d.b d.f.act before d.store) {g : Holder Ty}
    (mem : g ∈ (d.captures pre).input.holders) (valid : g.invalid = none) :
    ∃ v x t, before.root? (.binding d.f.act g.name) = some v ∧ v.sel? = some x ∧
      d.b.decl? g.name = some (t, .ref) ∧ ((∀ q ∈ x.places, outsideAct d.f.act q = true) →
        PlacedAt d.R.tc before (d.R.rootTy d.st.frames before) t x) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, law⟩ := d.reached.1
  obtain ⟨w, sel, _⟩ := (selected C P Ty d _ _ _ cut).2 g mem valid
  obtain ⟨t, x, decl, picked, placed⟩ := qualified_placed sel.2.1
  have lookup : (before.root? (.binding d.f.act g.name)).bind Held.sel? = some x := by
    rw [sel.root]
    exact picked
  have ranges : rangesWellFormed before = true := (d.comparisonAt cut).1.ranges
  have values := d.holderReady selected cut law ranges waits
    (fun E hole out => d.entryTarget (fun H hH => by rw [none_] at hH; cases hH) hole out
      (RowOperands.rootTy_agree d.toRowContext.toInput agree.symm) (agree _ fun y _ => outside_root out y).symm)
    (fun H hH => by rw [none_] at hH; cases hH) mem valid lookup
  obtain ⟨_, path, _⟩ := cut.2.2
  have bound := path.boundAt (d.running.1.1.inv).bound
  refine ⟨w.held, x, t, sel.root, picked, decl, fun out => ?_⟩
  by_cases typed : RowEdit.selectionTyped d.R.tc before (d.R.rootTy d.st.frames before) t x = true
  · refine Or.inl (SelectionAt.of_fit bound typed ?_)
    intro q target u addr
    have evidence := (values q target).1 u addr
    cases constant : q.root.isConstant with
    | true =>
      rw [constant, ite_eq_right (by simp)] at evidence
      exact (RowDone.constantTarget (d := d) cut law constant addr
        (slotsReady_of_exists evidence.1 evidence.2)).1.fits
    | false =>
      rw [constant, out q target, ite_eq_left (by simp)] at evidence
      exact evidence
  -- a descriptor word fits as the storage it belongs to
  cases x with
  | elems base es =>
    rw [selectionPlaced_elems] at placed
    exact absurd placed typed
  | one q =>
    rcases selectionPlaced_one.mp placed with addr | ⟨ty, word⟩
    · exact absurd (by simp [RowEdit.selectionTyped, addr]) typed
    subst ty
    obtain ⟨there, outer⟩ := (values q List.mem_cons_self).2 word
    refine PlacedAt.of_word word there ?_
    have outq := out q List.mem_cons_self
    obtain ⟨z, ws, T, rfl, path, addr⟩ := wordPos_iff.mp word
    cases constant : z.root.isConstant with
    | true =>
      exact RowHeldFit.word_fit law path
        (RowDone.constantTarget (d := d) cut law constant addr (slotsReady_parent (wordPath_ne path) there)).1.fits
    | false => exact outer outq constant

/-! ## What the parameters receive -/

/-- What a self-tail transfer passes lies outside the activation it replaces:
the root its selection is anchored at is none of its bindings. -/
theorem RowDone.tailAway (d : RowDone C P Ty) {entry : P} {bindings : List (String × Held)}
    {rel : List (Place × (Owned → List ObjId))} (ctl : d.ctl = .tail entry bindings rel) {n : String} {v : Held}
    (mem : (n, v) ∈ bindings) {z : Sel} (picked : v.sel? = some z) :
    ∀ y, (RowOperands.anchor z).root ≠ .binding d.f.act y := by
  have outside := StackOrder.tail_outside d.toRowWhole ctl (n, v) mem
  cases v with
  | owned => cases picked
  | ref q ks =>
    obtain rfl : Sel.one q = z := Option.some.inj picked
    exact outside_root (List.all_eq_true.mp (outside [q] rfl).1 q List.mem_cons_self)
  | range b es ks =>
    obtain rfl : Sel.elems b es = z := Option.some.inj picked
    exact outside_root (List.all_eq_true.mp (outside es rfl).2 b.toPlace List.mem_cons_self)

/-- What each reference parameter of a self-tail transfer receives, where the
row ends: a reference that selects what the parameter may receive, holding a
fitting value, and a run that is counted (`RunPassed`). -/
theorem RowDone.tailReferences (d : RowDone C P Ty) (selected : RowBoundarySelected) {entry : P}
    {bindings : List (String × Held)} {rel : List (Place × (Owned → List ObjId))}
    (ctl : d.ctl = .tail entry bindings rel) :
    ∀ x t, (x, t, BindMode.ref) ∈ d.b.params → ∀ v, (x, v) ∈ bindings →
      ReferenceAt d.R.tc d.store (d.R.rootTy d.st.frames d.store) t v ∧
      (v.base.isNone || (d.R.tc.rangeElem? t).isSome) = true ∧
      (∃ z, v.sel? = some z ∧ argPlaced d.R.tc d.store (d.R.rootTy d.st.frames d.store) d.b x t z = true) ∧
      ∀ z, v.sel? = some z → d.RunPassed z := by
  obtain ⟨pre, post, ws, dest, eargs, events, exits, ⟨_, bind⟩, call, _⟩ := d.checkedTail ctl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, law⟩ := d.reached.1
  obtain ⟨s, prior, cut⟩ := d.toRowRun.boundary_exists pre ⟨_, events.symm⟩
  have early := d.tailAgree events exits cut
  have mem : Ev.call d.fn eargs ws dest true ∈ d.node.evs := by rw [events]; simp
  have total := RowOperands.tail_total d.toRowContext.toInput events exits
  have start := (d.toRowRun.position_of_boundary _ _ _ cut).2.2.2.1
  have final := RowPrefixReferencesProof.final_snapshot d.toRowContext.toInput
  have sources : argumentSources d.context (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames) d.f.act
      d.snapshot (d.captures pre) (d.captures pre).accesses (paramTys d.R.prog d.fn) eargs = true :=
    d.event_source_checks events
  intro x t param v hv
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp param
  obtain ⟨w, hw, i, p, eq, actual, typed, arg, kind⟩ := call.atParam bind hk
  obtain rfl := Option.some.inj ((bind.lookup hw).symm.trans (bind.lookup hv))
  obtain rfl : k = i := eq
  obtain ⟨z, picked, _⟩ := arg.walk.concrete
  have away := d.tailAway ctl hw picked
  have formed := arg.formed.trans picked
  have outer := (call.origin actual typed arg).outer formed away
  -- the argument's own check
  have tyAt : (paramTys d.R.prog d.fn)[k]? = some t := by simp [paramTys, d.body, hk]
  obtain ⟨now, atNow, typedNow⟩ :=
    any_witness (RowOperands.argument_at eargs _ _ k p t sources actual tyAt)
  replace atNow : d.snapshot ((d.captures pre).accesses +
      ((eargs.take k).flatMap (RowOperands.argAccesses d.widths d.context (d.captures pre).input)).length) =
        some now := atNow
  have takeLe := RowOperands.flatMap_take_le (RowOperands.argAccesses d.widths d.context (d.captures pre).input) eargs k
  have limit : (d.captures pre).accesses +
      ((eargs.take k).flatMap (RowOperands.argAccesses d.widths d.context (d.captures pre).input)).length ≤
        (RowEvent.accesses d.events).length := by
    rw [total, RowOperands.call_accesses]
    exact Nat.add_le_add_left takeLe _
  have first := RowOperands.agree_between d.toRowContext.toInput events total (Nat.le_refl _) (Nat.le_add_right _ _) limit
    start atNow
  have late := RowOperands.agree_between d.toRowContext.toInput events total (Nat.le_add_right _ _) limit (Nat.le_refl _)
    atNow final
  obtain ⟨y, fresh, source⟩ := any_witness typedNow
  have placed := placed_of_source source
  obtain ⟨rfl, checked⟩ := outer.checkedAt cut early late fresh formed away
  -- the reference it forms, in that store
  obtain ⟨u, taken, row, count, path, _⟩ := d.toRowRun.cut _ limit
  obtain rfl : u = now := by
    have here := path.storeBefore (point := d.f.point)
    rw [count] at here
    exact Option.some.inj (here.symm.trans atNow)
  have bounded := d.running.1.1.inv
  have bound := path.boundAt bounded.bound
  obtain ⟨_, whole, _⟩ := d.finalBoundary.2.2
  have boundEnd := whole.boundAt bounded.bound
  have typesNow := RowOperands.rootTy_agree d.toRowContext.toInput first
  have typesEnd := RowOperands.rootTy_agree d.toRowContext.toInput late
  have roots : ArgumentRoots d.context u (d.R.rootTy d.st.frames u) d.f.act (d.captures pre).input
      [.ref p] := by
    have only {j : Nat} {q : RPlace Ty} (h : [Arg.ref p][j]? = some (.ref q)) : p = q := by
      cases j with
      | zero => exact Arg.ref.inj (Option.some.inj h)
      | succ => cases h
    constructor
    · intro j n _ xs here _ _ nd
      obtain rfl := only here
      cases outer with
      | holder => exact absurd List.mem_cons_self nd
    · intro j g u' xs here decl gm valid nd
      obtain rfl := only here
      obtain ⟨held, sel, atEnd, pick, _, under⟩ := holderStart decl nd formed
      obtain ⟨held', sel', t', atCut, pick', decl', ready⟩ :=
        d.heldPlaced selected cut (by simp [ctl, Control.waitingBinder]) (by simp [ctl, Control.pendingDest])
          early gm valid
      have kept : ∀ {a b : Store}, RowOperands.Agree d.b d.f.act a b →
          a.root? (.binding d.f.act g.name) = b.root? (.binding d.f.act g.name) :=
        fun agree => agree _ fun y written eq => RowOperands.ref_not_written decl (by
          obtain ⟨_, rfl⟩ := Root.binding.inj eq
          exact written)
      obtain rfl : held' = held := Option.some.inj (atCut.symm.trans ((kept early).trans atEnd))
      obtain rfl : sel' = sel := Option.some.inj (pick'.symm.trans pick)
      obtain rfl : t' = u' := congrArg Prod.fst (Option.some.inj (decl'.symm.trans decl))
      refine ⟨held', sel', (kept late).trans atEnd, pick, ?_⟩
      have before := ready fun q hq => outsideAct_of_free fun y => by
        rw [RowOperands.under_places under hq]
        exact away y
      rw [← typesNow]
      exact before.sameRoot under bound (first _ fun y _ => away y).symm
  have constants : constantsHeld d.R.tc [d.b] u = true :=
    constantsHeld_same (fun n => (first _ fun _ _ no => by cases no).symm)
      (RowDone.constantsBefore (d := d) cut (List.mem_of_getElem? d.body))
  obtain ⟨ref, run⟩ := call.reference law roots constants (j := 0) actual rfl typed arg
    (ArgumentWalk.of_checked checked picked) (LengthsPlaced.of_held (d := d) bound checked.lengths)
  have ref : ReferenceAt d.R.tc u (d.R.rootTy d.st.frames u) t w := ref
  have under : RowOperands.under (RowOperands.anchor y).root y := by
    cases y with
    | one => exact rfl
    | elems b es =>
      refine ⟨rfl, fun e he => ?_⟩
      cases w with
      | range b' es' =>
        have whole := ref
        unfold ReferenceAt at whole
        obtain ⟨rfl, rfl⟩ := Sel.elems.inj (Option.some.inj picked)
        obtain ⟨n, rfl⟩ := (ov_range_ok whole.1).1 e he
        rfl
      | _ => simp [Held.sel?] at picked
  refine ⟨?_, kind, ⟨y, picked, ?_⟩, fun z hz => ⟨_, u, limit, atNow, run z hz⟩⟩
  · rw [← typesEnd]
    exact ref.sameRoot picked under boundEnd (late _ fun n _ => away n).symm
  -- a written parameter receives no descriptor word
  have atNow' : argPlaced d.R.tc u (d.R.rootTy d.st.frames u) d.b x t y = true := by
    cases written : d.b.writesParam x with
    | false => exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨by simp [written], placed⟩))
    | true =>
      refine Bool.or_eq_true_iff.mpr (.inl ?_)
      cases y with
      | elems b es => rwa [selectionPlaced_elems] at placed
      | one q =>
        rcases selectionPlaced_one.mp placed with addr | ⟨_, word⟩
        · exact beq_iff_eq.mpr addr
        exfalso
        have strict := d.argument_strict events (.inl ⟨d.fn, ws, dest, true, rfl, rfl, d.body⟩) actual hk
          written cut (RowOperands.holder_valid d.toRowContext.toInput events (List.mem_of_getElem? actual)) limit atNow
          fresh (outer.formedAt early formed away) fun word => by
            rw [typesNow]
            exact (wordPos_root (show s.root? q.root = u.root? q.root from first _ fun n _ => away n)).trans word
        cases strict.symm.trans word
  have same := late _ fun n _ => away n
  unfold argPlaced at atNow' ⊢
  rw [← typesEnd, ← RowOperands.typed_congr same, ← RowOperands.placed_congr same]
  exact atNow'

/-- What each parameter of a self-tail transfer receives, where the row ends:
an owned value of its type's shape, or a reference that selects what the
parameter may receive, holding a fitting value, with its key sets live. -/
theorem RowDone.tailValues (d : RowDone C P Ty) (selected : RowBoundarySelected) {entry : P}
    {bindings : List (String × Held)} {rel : List (Place × (Owned → List ObjId))}
    (ctl : d.ctl = .tail entry bindings rel) :
    ArgumentValues d.R.tc d.store (d.R.rootTy d.st.frames d.store) d.b bindings ∧
      ∀ x t, (x, t, BindMode.ref) ∈ d.b.params → ∀ v, (x, v) ∈ bindings → ∃ z, v.sel? = some z ∧
        argPlaced d.R.tc d.store (d.R.rootTy d.st.frames d.store) d.b x t z = true := by
  obtain ⟨_, _, _, _, _, _, _, ⟨_, bind⟩, call, _⟩ := d.checkedTail ctl
  have known := d.tailReferences selected ctl
  refine ⟨⟨?_, fun x t param v hv => ⟨(known x t param v hv).1, (known x t param v hv).2.1⟩, ?_, ?_⟩,
    fun x t param v hv => (known x t param v hv).2.2.1⟩
  · intro x t param
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp param
    obtain ⟨_, hw, w, rfl, fits⟩ := call.atParam bind hk
    exact ⟨w, hw, fits⟩
  · intro x t _ v hv
    refine d.tailKeys ctl (fun pre before prior _ cut g hg valid => ?_) x v hv
    obtain ⟨w, sel, _, _, live⟩ := (selected C P Ty d _ _ _ cut).2 g hg valid
    exact ⟨w, sel, live⟩
  · intro x t param written q ks hv
    obtain ⟨ref, _, ⟨z, picked, placed⟩, _⟩ := known x t param _ hv
    rcases ref with part | word
    · exact part
    by_cases const : ∃ c, q.root = .constant c
    · obtain ⟨c, root⟩ := const
      exact ⟨word.present, word.fits, by simp [typedAt, root]⟩
    obtain rfl : Sel.one q = z := Option.some.inj picked
    have none := RowEdit.wordPos_untyped
      (RowHeldFit.wordPos_of_typed (fun c root => const ⟨c, root⟩) word.word)
    simp [argPlaced, written, RowEdit.selectionTyped, none] at placed

/-- Each run a self-tail transfer passes is counted, in an entry copy too. -/
theorem RowDone.tailRuns (d : RowDone C P Ty) (selected : RowBoundarySelected) {entry : P}
    {bindings : List (String × Held)} {rel : List (Place × (Owned → List ObjId))}
    (ctl : d.ctl = .tail entry bindings rel) :
    ∀ n v, (n, v) ∈ bindings → ∀ z, v.sel? = some z → d.RunPassed z := by
  obtain ⟨_, _, _, _, _, _, _, ⟨_, bind⟩, call, _⟩ := d.checkedTail ctl
  exact call.passed bind (Q := fun v => ∀ z, v.sel? = some z → d.RunPassed z) (fun _ _ no => by cases no)
    fun _ x _ v t mem _ param _ _ => (d.tailReferences selected ctl x t (List.mem_of_getElem? param) v mem).2.2.2

end Kernel
