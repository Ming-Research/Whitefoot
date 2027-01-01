module

public import Whitefoot.Prelude.LinkedWindows
public import Whitefoot.OwnProofs.MemberTails
public import Whitefoot.OwnProofs.RowPrefixPositions

/-! # The linked operation at a running point, before any assumption about its outcome -/

@[expose] public section

namespace Kernel.Prelude

variable {C T : Type} [Code C SourcePt] {R : Realized C SourcePt T}
  {inv : Inventory} {inputs : Inputs} {apps : List Application}
  {m : Machine SourcePt} {st : Strand SourcePt} {f : Frame SourcePt} {name : String}

/-- The execution table and the point must select the very row the machine runs.
The name here is the instance name, not the spelling shared by specializations. -/
structure LinkedTurn (inv : Inventory) (inputs : Inputs) (apps : List Application)
    (R : Realized C SourcePt T) (f : Frame SourcePt) (name : String) : Prop where
  dispatch : ∃ defs row, sourceDefinitions inv inputs apps = some defs ∧
    suppliedRow? defs f.point = some (name, row) ∧ Code.rowAt R.code f.point f.act = row f.act

namespace LinkedTurn

theorem of_sites {S : Realized LinkedSites SourcePt T}
    (linked : sourceDefinitions inv inputs apps = some S.code.definitions)
    {row : ActId → Row SourcePt} (found : suppliedRow? S.code.definitions f.point = some (name, row)) :
    LinkedTurn inv inputs apps S f name :=
  ⟨⟨_, row, linked, found, LinkedSites.rowAt_supplied (c := S.code) found f.act⟩⟩

theorem operation (h : LinkedTurn inv inputs apps R f name) :
    ∃ i app sel orig, apps[i]? = some app ∧ app.id = name ∧
      specializationOf app.name app.types app.consts inv = some sel ∧
      supply (executionCells inv inputs) inputs sel.fn app.types sel.consts
        (suppliedPt i) (resumePt i) = some orig ∧ orig.fn = sel.fn ∧
      ((f.point = suppliedPt i ∧ Code.rowAt R.code f.point f.act = orig.first f.act) ∨
        (f.point = resumePt i ∧ ∃ row, orig.after = some row ∧ Code.rowAt R.code f.point f.act = row f.act)) := by
  obtain ⟨defs, row, linked, found, eq⟩ := h.dispatch
  obtain ⟨i, app, sel, orig, index, chosen, built, _, named, same, _, phase⟩ :=
    sourceDefinition_at linked found
  refine ⟨i, app, sel, orig, index, named.symm, chosen, built, same, ?_⟩
  rcases phase with ⟨pt, rfl⟩ | ⟨pt, after⟩
  · exact .inl ⟨pt, eq⟩
  · exact .inr ⟨pt, _, after, eq⟩

theorem action (h : LinkedTurn inv inputs apps R f name) {u es ctl}
    (ok : R.result m st f = .ok u es ctl) :
    SuppliedAction f.act ctl ∨ ∃ v, ctl = .ret [v] := by
  obtain ⟨defs, row, linked, found, eq⟩ := h.dispatch
  unfold Realized.result at ok
  rw [eq] at ok
  exact suppliedRow_action linked found ok

/-- Cuts refer to the selected entry or continuation, including equal accesses
at distinct ordinals, and to the original machine's pre-access store. -/
theorem instruction (h : LinkedTurn inv inputs apps R f name) {u es ctl i a}
    (ok : R.result m st f = .ok u es ctl) (at_ : (RowEvent.accesses es)[i]? = some a) :
    ∃ defs row, sourceDefinitions inv inputs apps = some defs ∧
      suppliedRow? defs f.point = some (name, row) ∧
      ∃ x : RowInstruction st.reach (row f.act) m.store u es ctl i a,
        rowStoreBefore R.code m st f i = some x.before ∧
        rowStoreBefore R.code m st f (i + 1) = some x.after := by
  obtain ⟨defs, row, linked, found, eq⟩ := h.dispatch
  unfold Realized.result at ok
  rw [eq] at ok
  obtain ⟨x⟩ := RowInstruction.at_index ok at_
  refine ⟨defs, row, linked, found, x, ?_⟩
  change (Code.rowAt R.code f.point f.act).storeBefore st.reach f.point m.store i = some x.before ∧
    (Code.rowAt R.code f.point f.act).storeBefore st.reach f.point m.store (i + 1) = some x.after
  rw [eq]
  exact x.stores f.point

/-- A private continuation has an executable row at the resume point
of the same table slot. In particular a resume cannot start a second one. -/
theorem continuation (h : LinkedTurn inv inputs apps R f name) {u es ctl n}
    (ok : R.result m st f = .ok u es ctl) (edge : n ∈ ctl.continuations) :
    ∃ defs i after, sourceDefinitions inv inputs apps = some defs ∧
      f.point = suppliedPt i ∧ n = resumePt i ∧ suppliedRow? defs n = some (name, after) := by
  obtain ⟨defs, row, linked, found, eq⟩ := h.dispatch
  have ran : execRow st.reach (linkedRow defs (Code.rowAt R.code) f.point f.act) m.store [] =
      .ok u es ctl := by
    rw [linkedRow_at found, ← eq]
    exact ok
  rcases linkedRow_control linked found ran with ⟨v, rfl⟩ | ⟨_, _, i, after, pt, hit, edges⟩
  · simp [Control.continuations] at edge
  · obtain rfl := edges n edge
    exact ⟨defs, i, after, linked, pt, rfl, hit⟩

/-- The ownership map supplies the marks for each installed pair of points.
The executed control determines which pair the frame follows. -/
theorem stays (h : LinkedTurn inv inputs apps R f name)
    (marks : ∀ defs i after, sourceDefinitions inv inputs apps = some defs →
      suppliedRow? defs (resumePt i) = some (name, after) →
      ∃ a b, R.nodeOf (suppliedPt i) = none ∧ R.nodeOf (resumePt i) = none ∧
        R.nodeOf.supplied (suppliedPt i) = some a ∧ R.nodeOf.supplied (resumePt i) = some b ∧
        a.fn = b.fn) {u es ctl n}
    (ok : R.result m st f = .ok u es ctl) (edge : n ∈ ctl.continuations) :
    R.nodeOf n = none ∧ R.nodeOf.functionAt n = R.nodeOf.functionAt f.point := by
  obtain ⟨defs, i, after, linked, pt, rfl, hit⟩ := h.continuation ok edge
  obtain ⟨a, b, first, last, entry, resume, same⟩ := marks defs i after linked hit
  exact ⟨last, by simp [NodeMap.functionAt, pt, first, last, entry, resume, same]⟩

theorem noLaunch (h : LinkedTurn inv inputs apps R f name) (m : Machine SourcePt) (st : Strand SourcePt) :
    ∀ u es members cells next, R.result m st f ≠ .ok u es (.overlap members cells next) := by
  intro u es members cells next ok
  rcases h.action ok with impossible | ⟨_, eq⟩
  · exact impossible
  · cases eq

theorem readsOwn (h : LinkedTurn inv inputs apps R f name) : f.readAct = f.act := by
  obtain ⟨_, _, _, _, _, _, _, _, _, phase⟩ := h.operation
  unfold Frame.readAct
  rcases phase with ⟨pt, _⟩ | ⟨pt, _⟩ <;> rw [pt] <;> rfl

/-- Both projections used for an ordered row hold even on a failed attempt.
Only a successful private control can lead to a continuation. -/
theorem ordered (h : LinkedTurn inv inputs apps R f name) (m : Machine SourcePt) (st : Strand SourcePt) :
    PointsStay f (R.result m st f) ∧ joinsTakeUnboundStarts m f (R.result m st f) = true := by
  cases ok : R.result m st f with
  | stuck => exact ⟨True.intro, rfl⟩
  | ok u es ctl =>
    have allowed : EntryReadsOwn ctl ∧ joinsTakeUnboundStarts m f (.ok u es ctl) = true := by
      rcases h.action ok with act | ⟨_, rfl⟩
      · cases ctl <;> first | exact ⟨True.intro, rfl⟩ | exact False.elim act
      · exact ⟨True.intro, rfl⟩
    refine ⟨⟨allowed.1, ?_⟩, allowed.2⟩
    intro _ p mem
    obtain ⟨_, _, _, _, _, rfl, _⟩ := h.continuation ok mem
    rfl

theorem memberTurn (h : LinkedTurn inv inputs apps R f name)
    (m : Machine SourcePt) (st : Strand SourcePt)
    (absent : R.nodeOf f.point = none) (mark : ∃ a, R.nodeOf.supplied f.point = some a)
    : InOrder.SuppliedTurn R m st f := by
  refine ⟨absent, mark, h.readsOwn, ?_⟩
  intro u es ctl ok
  refine ⟨?_, fun members cells next eq => h.noLaunch m st u es members cells next (eq ▸ ok)⟩
  rcases h.action ok with privateAction | ⟨v, ret⟩
  · exact .inl privateAction.own
  · exact .inr ⟨[v], ret⟩

/-- The argument and result bindings are local even when the operation
shares an existing object. A scope exit also owns every release place. -/
theorem controls (h : LinkedTurn inv inputs apps R f name) {u es ctl}
    (ok : R.result m st f = .ok u es ctl) (events : es.all RowEvent.suppliedOk = true) :
    suppliedRowOk f.act es ctl = true := by
  rcases h.action ok with act | ⟨v, rfl⟩
  · cases ctl <;> simp only [SuppliedAction] at act <;> try contradiction
    all_goals
      simp [suppliedRowOk, Control.suppliedRow, events, Control.pendingDest, Control.closedPlaces,
        Control.exitReleases]
    all_goals first
      | obtain ⟨⟨x, rfl⟩, rfl⟩ := act
        simp [resultPlace, Place.ownBinding, Place.binding]
      | rw [act]
        simp [resultPlace, Place.ownBinding, Place.binding]
      | intro p handles mem
        obtain ⟨x, eq⟩ := act (p, handles) mem
        change p = Place.binding f.act x at eq
        simp [eq, Place.ownBinding, Place.binding]
  · simp [suppliedRowOk, Control.suppliedRow, events, Control.pendingDest, Control.closedPlaces,
      Control.exitReleases]

end LinkedTurn
end Kernel.Prelude

namespace Kernel.Prelude

variable {c : LinkedSites} {i : Nat} {f g : Frame SourcePt} {st : Strand SourcePt}
  {before : Store} {op : WinOp} {places : List Place}

theorem LinkedSites.entry_window {d : Definition SourcePt} (hit : c.definitions[i]? = some d)
    (caller : SourcePt) :
    Code.windowEntry c (suppliedPt i) caller = d.windowEntry (!c.indirect caller) := by
  change (do
    let (j, true) ← suppliedPoint? (suppliedPt i) | none
    let defn ← c.definitions[j]?
    defn.windowEntry (!c.indirect caller)) = _
  simp [suppliedPoint?, suppliedPt, hit]

/-- The continuation can deliver prior changes, but cannot apply the operation twice. -/
theorem LinkedSites.resume_window (c : LinkedSites) (i : Nat) (caller : SourcePt) :
    Code.windowEntry c (resumePt i) caller = none := by
  change (do
    let (j, true) ← suppliedPoint? (resumePt i) | none
    let defn ← c.definitions[j]?
    defn.windowEntry (!c.indirect caller)) = _
  simp [suppliedPoint?, resumePt, suppliedPt]

/-- Lookup, execution and operand resolution use the same unrenamed definition.
The direct flag is read at the caller, even for two calls to the same instance. -/
theorem LinkedSites.window_turn {inv : Inventory} {inputs : Inputs} {apps : List Application}
    (linked : sourceDefinitions inv inputs apps = some c.definitions)
    {name : String} {row : ActId → Row SourcePt}
    (found : suppliedRow? c.definitions f.point = some (name, row))
    {direct : Bool} (applied : windowApplication c before st f g = some (op, places, direct)) :
    ∃ k app sel orig names, apps[k]? = some app ∧ app.id = name ∧
      specializationOf app.name app.types app.consts inv = some sel ∧
      supply (executionCells inv inputs) inputs sel.fn app.types sel.consts
        (suppliedPt k) (resumePt k) = some orig ∧ orig.fn = sel.fn ∧
      f.point = suppliedPt k ∧ Code.rowAt c f.point f.act = orig.first f.act ∧
      orig.windowEntry direct = some (op, names, direct) ∧ direct = (!c.indirect g.point) ∧
      names.mapM (windowOperand before st f.act op) = some places := by
  obtain ⟨k, app, sel, orig, idx, chosen, built, hit, named, same, _, phase⟩ :=
    sourceDefinition_at linked found
  unfold windowApplication at applied
  rcases phase with ⟨pt, rfl⟩ | ⟨pt, _⟩
  · rw [pt, LinkedSites.entry_window hit] at applied
    change (do
      let (kind, names, flag) ← orig.windowEntry (!c.indirect g.point)
      let operands ← names.mapM (windowOperand before st f.act kind)
      return (kind, operands, flag)) = _ at applied
    obtain ⟨⟨kind, names, flag⟩, entry, rest⟩ := Option.bind_eq_some_iff.mp applied
    obtain ⟨ps, resolved, eq⟩ := Option.bind_eq_some_iff.mp rest
    change some (kind, ps, flag) = some (op, places, direct) at eq
    obtain ⟨kindEq, pairEq⟩ := Prod.mk.inj (Option.some.inj eq)
    obtain ⟨placesEq, directEq⟩ := Prod.mk.inj pairEq
    subst op places direct
    have flagEq : flag = (!c.indirect g.point) := by
      obtain ⟨_, _, sameEntry⟩ := Option.map_eq_some_iff.mp entry
      exact (congrArg (fun x : WinOp × List String × Bool => x.2.2) sameEntry).symm
    exact ⟨k, app, sel, orig, names, idx, named.symm, chosen, built, same, pt,
      LinkedSites.rowAt_supplied (c := c) found f.act, by simpa only [flagEq] using entry,
      flagEq, resolved⟩
  · simp [pt, LinkedSites.resume_window] at applied

/-- At either kind of completion the immediate caller gets exactly the
operation and the ordered places resolved before the row. Prior changes
may affect the extents, never the selection of this operation. -/
theorem LinkedSites.application_boundary {direct : Bool}
    (applied : windowApplication c before st f g = some (op, places, direct))
    (origin : f.origin = g.origin) (after : Store) (rest : List (Frame SourcePt))
    {ctl : Control SourcePt}
    (finish : (∃ vs, ctl = .ret vs) ∨ ∃ ends rel next, ctl = .scopeExit ends rel next) :
    ∃ b, windowBoundary c before after st f (g :: rest) ctl = some b ∧
      b.caller = g.act ∧ b.operation = some op ∧ b.operands = places ∧ b.direct = direct := by
  have same : (f.origin == g.origin) = true := beq_iff_eq.mpr origin
  rcases finish with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
  all_goals
    unfold windowBoundary
    dsimp only
    rw [applied, same]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

end Kernel.Prelude

namespace Kernel.Prelude

/-- The supplied alternative at a non-member-end point. The declaration
map is the reader's map from instance names to ownership bodies. -/
structure LinkedStatement {C T : Type} [Code C SourcePt] (inv : Inventory) (inputs : Inputs) (apps : List Application)
    (decl : String → Option Nat) (R : Realized C SourcePt T) (sites : LinkedSites)
    (f : Frame SourcePt) (mark : SuppliedPoint T) : Prop where
  absent : R.nodeOf f.point = none
  notMemberEnd : R.nodeOf.memberEnd f.point = none
  marked : R.nodeOf.supplied f.point = some mark
  phase : suppliedPoint? f.point = some (mark.instanceIndex, mark.entry)
  body : (R.prog[mark.fn]?).isSome = true
  dispatch : Code.rowAt R.code f.point f.act = Code.rowAt sites f.point f.act
  windows : Code.windowEntry R.code f.point = Code.windowEntry sites f.point
  linked : sourceDefinitions inv inputs apps = some sites.definitions
  lookup : ∃ name row, suppliedRow? sites.definitions f.point = some (name, row) ∧
    decl name = some mark.fn

namespace LinkedStatement

variable {C T : Type} [Code C SourcePt] {sites : LinkedSites} {inv : Inventory} {inputs : Inputs} {apps : List Application}
  {decl : String → Option Nat} {R : Realized C SourcePt T}
  {f : Frame SourcePt} {mark : SuppliedPoint T}

/-- A started linked program inherits both dispatches definitionally.
Other readers owe both equalities at the actual running frame. -/
theorem of_started {S : Realized (Started LinkedSites) SourcePt T}
    (absent : S.nodeOf f.point = none) (notEnd : S.nodeOf.memberEnd f.point = none)
    (marked : S.nodeOf.supplied f.point = some mark)
    (phase : suppliedPoint? f.point = some (mark.instanceIndex, mark.entry))
    (body : (S.prog[mark.fn]?).isSome = true)
    (linked : sourceDefinitions inv inputs apps = some S.code.code.definitions)
    (lookup : ∃ name row, suppliedRow? S.code.code.definitions f.point = some (name, row) ∧
      decl name = some mark.fn) :
    LinkedStatement inv inputs apps decl S S.code.code f mark :=
  ⟨absent, notEnd, marked, phase, body, rfl, rfl, linked, lookup⟩

/-- The same machine, frame, callers and post-row store give the same
local and published records. No comparison across histories is involved. -/
theorem stamp (h : LinkedStatement inv inputs apps decl R sites f mark)
    (m : Machine SourcePt) (after : Store) (st : Strand SourcePt)
    (rest : List (Frame SourcePt)) (ctl : Control SourcePt) :
    rowStamp R.code m after st f rest ctl = rowStamp sites m after st f rest ctl := by
  have raw : windowBoundary R.code m.store after st f rest ctl =
      windowBoundary sites m.store after st f rest ctl := by
    cases rest with
    | nil => cases ctl <;> rfl
    | cons g gs =>
      have app : windowApplication R.code m.store st f g = windowApplication sites m.store st f g := by
        unfold windowApplication
        rw [h.windows]
      cases ctl <;> first | rfl | (unfold windowBoundary; dsimp only; rw [app])
  unfold rowStamp
  rw [raw]

theorem turn (h : LinkedStatement inv inputs apps decl R sites f mark) :
    ∃ name, decl name = some mark.fn ∧ LinkedTurn inv inputs apps R f name := by
  obtain ⟨name, row, found, fn⟩ := h.lookup
  exact ⟨name, fn, ⟨⟨_, row, h.linked, found, h.dispatch.trans (LinkedSites.rowAt_supplied (c := sites) found f.act)⟩⟩⟩

theorem ordered (h : LinkedStatement inv inputs apps decl R sites f mark)
    (m : Machine SourcePt) (st : Strand SourcePt) :
    InOrder.SuppliedTurn R m st f ∧ PointsStay f (R.result m st f) ∧
      joinsTakeUnboundStarts m f (R.result m st f) = true := by
  obtain ⟨_, _, linked⟩ := h.turn
  exact ⟨linked.memberTurn m st h.absent ⟨mark, h.marked⟩, linked.ordered m st⟩

theorem resume (h : LinkedStatement inv inputs apps decl R sites f mark) (later : mark.entry = false)
    (rest : List (Frame SourcePt)) : appliesNoWindow R.code f rest = true := by
  have pt := suppliedPoint?_eq.mp h.phase
  rw [later] at pt
  change f.point = resumePt mark.instanceIndex at pt
  cases rest with
  | nil => rfl
  | cons g gs =>
    change (Code.windowEntry R.code f.point g.point).isNone = true
    rw [h.windows, pt, LinkedSites.resume_window]
    rfl

/-- At the marked entry the instance number is forced by dispatch, even
when multiple instantiations have the same original function name. -/
theorem selected (h : LinkedStatement inv inputs apps decl R sites f mark) (first : mark.entry = true) :
    f.point = suppliedPt mark.instanceIndex ∧
    ∃ app sel, apps[mark.instanceIndex]? = some app ∧ decl app.id = some mark.fn ∧
      specializationOf app.name app.types app.consts inv = some sel := by
  have pt := suppliedPoint?_eq.mp h.phase
  rw [first] at pt
  change f.point = suppliedPt mark.instanceIndex at pt
  obtain ⟨name, row, found, fn⟩ := h.lookup
  rw [pt, suppliedRow?_entry] at found
  obtain ⟨d, hit, eq⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨app, sel, orig, idx, chosen, _, rfl⟩ := linkDefinitions_at h.linked hit
  have same : app.id = name := (Prod.mk.inj eq).1
  exact ⟨pt, app, sel, idx, by rw [same]; exact fn, chosen⟩

/-- The same lookup fixes the recorded operation and the physical row.
Only operand resolution reads the pre-row store. -/
theorem window (h : LinkedStatement inv inputs apps decl R sites f mark) (first : mark.entry = true)
    {app : Application} {sel : Specialization} {row : WindowRow}
    (index : apps[mark.instanceIndex]? = some app)
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (lookup : windowRows.find? (·.op.spelling == sel.fn.name) = some row)
    (g : Frame SourcePt) :
    Code.windowEntry R.code f.point g.point = some (row.op,
      sel.fn.boundary.params.filterMap (fun p =>
        if p.mode == .ref || row.op == .freeEmpty then some p.name else none),
      !sites.indirect g.point) := by
  obtain ⟨orig, built, hit⟩ := linkDefinitions_selected h.linked index chosen
  rw [h.windows, (h.selected first).1]
  rw [LinkedSites.entry_window hit]
  simp [Definition.windowEntry, window_tag lookup built, supply_declaration built]

/-- The actual run and the linked lookup agree on the store, control,
all row events, and the events with deferred consumptions and boundary. -/
theorem events (h : LinkedStatement inv inputs apps decl R sites f mark)
    {m : Machine SourcePt} {st : Strand SourcePt} {rest : List (Frame SourcePt)}
    (frames : st.frames = f :: rest) {t es ctl}
    (ran : R.result m st f = .ok t es ctl) :
    execRow st.reach (Code.rowAt sites f.point f.act) m.store [] = .ok t es ctl ∧
    (rowStamp R.code m t st f st.frames.tail ctl).kinds es =
      (rowStamp sites m t st f rest ctl).kinds es := by
  unfold Realized.result at ran
  rw [h.dispatch] at ran
  exact ⟨ran, by rw [frames, List.tail_cons, h.stamp]⟩

/-- A code that always omits window records cannot witness an entry
selected from the window table, even if its row function agrees. -/
theorem window_requires_records (h : LinkedStatement inv inputs apps decl R sites f mark)
    (first : mark.entry = true) {app : Application} {sel : Specialization} {row : WindowRow}
    (index : apps[mark.instanceIndex]? = some app)
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (lookup : windowRows.find? (·.op.spelling == sel.fn.name) = some row) :
    ¬ RecordFree C SourcePt := by
  intro free
  have entry := h.window first index chosen lookup f
  rw [free.none R.code f.point f.point] at entry
  cases entry

theorem retained (h : LinkedStatement inv inputs apps decl R sites f mark) (first : mark.entry = true)
    {app : Application} {sel : Specialization} {row : WindowRow}
    (index : apps[mark.instanceIndex]? = some app)
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (lookup : windowRows.find? (·.op.spelling == sel.fn.name) = some row)
    (kept : row.consumes = false)
    {m : Machine SourcePt} {st : Strand SourcePt} {t events ctl}
    (ran : R.result m st f = .ok t events ctl) :
    ∃ hs es u, ArgumentSteps (executionCells inv inputs) f.act st.reach m.store sel.fn.boundary.params hs es u ∧
      ∃ words edit vs writes result v fs gs,
      WindowRun (executionCells inv inputs) row (sel.fn.boundary.params.map (·.type)) f.act hs
        (resumePt mark.instanceIndex) st.reach u ([] ++ es) t events ctl words edit vs writes result v fs gs := by
  unfold Realized.result at ran
  rw [h.dispatch, (h.selected first).1] at ran
  exact (LinkedSites.window_entry (c := sites) (a := f.act) (reach := st.reach) (s := m.store)
    h.linked index chosen lookup kept ran).2

end LinkedStatement
end Kernel.Prelude
