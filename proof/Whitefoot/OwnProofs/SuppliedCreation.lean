module

public import Whitefoot.CreationFlow
public import Whitefoot.OwnProofs.MemberRows
public import Whitefoot.OwnProofs.RowNext
public import Whitefoot.OwnProofs.TypedHandles
public import Whitefoot.OwnProofs.WalkOrder
public import Whitefoot.Prelude.Linked

/-!
# Creation by linked decision cell, shared and frozen definitions

The release walk belongs to the row even if no transition is scheduled.
Only a taken step contributes an object to the execution's history.
-/

@[expose] public section


namespace Kernel

/-- Check the ownership marks at the two points of an actual linked
constructor. The linked row supplies the index and the continuation. -/
def NodeMap.creationResume {P T : Type} (points : NodeMap P T) (i : Nat) (entry next : P) : Bool :=
  match points.node entry, points.node next, points.supplied entry, points.supplied next with
  | none, none, some a, some b =>
    a.entry && !b.entry && a.instanceIndex == i && b.instanceIndex == i &&
      b.creation.isNone && b.fn == a.fn
  | _, _, _, _ => false

theorem NodeMap.creationResume_function {P T : Type} {points : NodeMap P T} {i : Nat} {entry next : P}
    (ok : points.creationResume i entry next = true) :
    points.functionAt next = points.functionAt entry ∧ points.entryFunction next = none := by
  unfold NodeMap.creationResume at ok
  cases first : points.node entry with
  | some => simp [first] at ok
  | none =>
    cases last : points.node next with
    | some => simp [first, last] at ok
    | none =>
      cases left : points.supplied entry with
      | none => simp [first, last, left] at ok
      | some a =>
        cases right : points.supplied next with
        | none => simp [first, last, left, right] at ok
        | some b =>
          simp only [first, last, left, right, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ok
          obtain ⟨⟨⟨⟨⟨_, phase⟩, _⟩, _⟩, _⟩, same⟩ := ok
          simp [NodeMap.functionAt, NodeMap.entryFunction, first, last, left, right, same, phase]

/-- The caller keeps the selected edge and result positions as the
constructor advances. Store changes are handled before this point change. -/
theorem creationResume_waiting {C P T : Type} [DecidableEq T] {R : SeqRun C P T}
    {i : Nat} {m : Machine P} {f g : Frame P} {rest : List (Frame P)} {holes : List Place}
    {edge : Option WaitEdge} {next : P} (ok : R.nodeOf.creationResume i f.point next = true)
    (held : R.WaitsHeldAt m g f edge) (ready : R.PendingHeld m g rest holes f) :
    R.WaitsHeldAt m g { f with point := next } edge ∧
      R.PendingHeld m g rest holes { f with point := next } := by
  have same := (NodeMap.creationResume_function ok).1
  exact ⟨(waitsHeldAt_point same).mpr held, (pendingHeld_point same).mpr ready⟩

end Kernel

namespace Kernel.SuppliedCreation
open Prelude

abbrev content := Ty.prelude "DecisionState" []
abbrev initial := Owned.agg false 0 .nil

variable {P : Type} {c : LinkedCode P} {env : Env} {tc : TypeCells Ty}
  {m n : Machine (CallPoint P)} {s : StrandId} {st : Strand (CallPoint P)} {f : Frame (CallPoint P)}

/-- Linkage after specialization and the linker's renaming of the instance. -/
def Entry (c : LinkedCode P) (tc : TypeCells Ty) (p : CallPoint P) : Prop :=
  ∃ (i : Nat) (inputs : Inputs) (selected : Specialization) (d : Definition (CallPoint P)) (name : String),
    p = .enter i ∧ selected.fn.name = "decision_cell_new" ∧
    supplyNamed tc inputs selected.fn (.enter i : CallPoint P) (.resume i) = some d ∧
    c.definitions[i]? = some { d with fn := { d.fn with name }, selected := some selected }

/-- Recover the private creation row from the selected signature and
the actual instance table, even when several instances share a name stem. -/
theorem linked {inv : Inventory} {inputs : Inputs} {start : P} {apps : List Application}
    {source : List (Definition (CallPoint P)) → P → ActId → Row (CallPoint P)}
    {i : Nat} {d : Definition (CallPoint P)} {app : Application} {selected : Specialization}
    (built : LinkedCode.ofInstances inv inputs start apps source = some c)
    (found : c.definitions[i]? = some d) (index : apps[i]? = some app)
    (spec : specializationOf app.name app.types app.consts inv = some selected)
    (op : selected.fn.name = "decision_cell_new") (empty : selected.fn.boundary.params = []) :
    Entry c { L3.actualCells inv L3.segmentsLengths with entryOrder := inputs.maps.releases } (.enter i) := by
  obtain ⟨a, b, orig, ha, hb, supply, rename⟩ := linkedDefinition built found
  cases Option.some.inj (ha.symm.trans index)
  cases Option.some.inj (hb.symm.trans spec)
  refine ⟨i, inputs, selected, orig, app.id, rfl, op, ?_, found.trans (congrArg some rename)⟩
  unfold Prelude.supply at supply
  split at supply
  · have noWindow : windowRows.find? (fun r => r.op.spelling == "decision_cell_new") = none := by rfl
    simp only [empty, op, noWindow] at supply
    obtain ⟨result, _, supply⟩ := Option.bind_eq_some_iff.mp supply
    exact supply
  · cases supply

theorem Entry.rows {i : Nat} (link : Entry c tc (.enter i)) :
    (∀ a, Code.rowAt c (.enter i) a = .finish (.create .word (releaseWalk tc content)
      initial (resultPlace a) (.resume i))) ∧
    ∀ a, Code.rowAt c (.resume i) a = takeResult a := by
  obtain ⟨j, inputs, sel, d, name, pt, op, supply, linked⟩ := link
  have same := CallPoint.enter.inj pt
  subst j
  simp only [supplyNamed, op] at supply
  cases supply
  constructor
  · intro a
    change (match c.definitions[i]? with
      | some x => x.first a
      | none => .outside "unknown prelude entry") = _
    rw [linked]
    rfl
  · intro a
    change (match c.definitions[i]?.bind (·.after) with
      | some r => r a
      | none => .outside "unknown prelude continuation") = _
    rw [linked]
    rfl

theorem entryRow (link : Entry c tc f.point) (reach : StrandReach) (store : Store) :
    ∃ i, f.point = .enter i ∧
      execRow reach (Code.rowAt c f.point f.act) store [] =
        .ok store [] (.create .word (releaseWalk tc content) initial (resultPlace f.act) (.resume i)) := by
  have copy := link
  obtain ⟨i, _, _, _, _, pt, _⟩ := copy
  refine ⟨i, pt, ?_⟩
  rw [pt] at link ⊢
  rw [link.rows.1]
  rfl

/-- Row evidence for the walk judgment. There is no step premise. -/
theorem row {store : Store} {events : List RowEvent} {kind : ObjKind} {walk : Owned → List ObjId}
    {value : Owned} {dest : Place} {next : CallPoint P} (link : Entry c tc f.point)
    (ran : execRow st.reach (Code.rowAt c f.point f.act) m.store [] =
      .ok store events (.create kind walk value dest next)) :
    store = m.store ∧ events = [] ∧ kind = .word ∧ walk = releaseWalk tc content ∧
    value = initial ∧ dest = resultPlace f.act ∧ ∃ i, f.point = .enter i ∧ next = .resume i := by
  obtain ⟨i, entry, result⟩ := entryRow link st.reach m.store
  rw [result] at ran
  cases ran
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, i, entry, rfl⟩

/-- A successful creation and the actual suffix from its successor. -/
def Created (c : LinkedCode P) (env : Env) (tc : TypeCells Ty) (atMachine : Machine (CallPoint P))
    (o : ObjId) : Prop :=
  ∃ before after s st f, RunningFrame c env before s st f ∧ Entry c tc f.point ∧
    o = (f.origin, (before.counts f.origin).creations) ∧ stepBy c env before s = some after ∧
    Reaches c env after atMachine

theorem Created.later {src : StepSource} {o : ObjId} (created : Created c env tc m o)
    (step : stepAt c env m src = some n) : Created c env tc n o := by
  obtain ⟨a, b, y, x, g, run, entry, key, made, suffix⟩ := created
  exact ⟨a, b, y, x, g, run, entry, key, made, suffix.tail step⟩

theorem taken (link : Entry c tc f.point) (run : RunningFrame c env m s st f)
    (step : stepBy c env m s = some n) :
    let o := (f.origin, (m.counts f.origin).creations)
    Created c env tc n o ∧ (n.counts f.origin).creations = o.2 + 1 ∧
    n.walks = m.walks ++ [(o, releaseWalk tc content)] ∧
    (m.store.setRoot (.word o) (some (.owned initial))).put (st.reached (resultPlace f.act))
      (some (.owned (.handle o))) = some n.store := by
  refine ⟨⟨m, n, s, st, f, run, link, rfl, step, .refl _⟩, ?_⟩
  obtain ⟨_, live, found, pending, mode, callers, frames⟩ := run
  obtain ⟨i, _, ran⟩ := entryRow link st.reach m.store
  obtain ⟨out, effects, ss⟩ := stepBy_next step
  unfold stepBy at step
  simp only [ss] at step
  split at step
  · cases step
    obtain ⟨_, ⟨x, hx, going⟩, fuel⟩ := stepStrand_next_shape ss
    rw [Option.some.inj (hx.symm.trans found)] at going
    rw [stepStrand_row live found going fuel pending mode] at ss
    unfold rowStep at ss
    have same : ({ st with steps := st.steps + 1 } : Strand (CallPoint P)).reach = st.reach := rfl
    rw [same] at ss
    simp only [frames, ran, applyControl] at ss
    split at ss
    · rename_i mc made
      cases ss
      have put := create_ok_store made
      have walks := WalkOrder.create_walks made
      simp only [RowEvent.accesses, List.filterMap_nil, List.map_nil, Machine.noteClaims, List.foldl_nil,
        Machine.emit_store, WalkOrder.emit_walks, Machine.counts, Machine.emit_origins] at put walks
      refine ⟨?_, walks, put⟩
      simp [commit, Machine.counts, Machine.setStrand, Machine.setCounts, Machine.noteClaims,
        RowEvent.accesses, Machine.emit_origins]
    · cases ss
  · cases step

variable {points : NodeMap (CallPoint P) Ty} {prog : OwnProgram Ty}

/-- The ownership reading places the creating declaration at this instance's
entry. Its continuation carries no second creation. -/
def Mapped (points : NodeMap (CallPoint P) Ty) (p : CallPoint P) : Prop :=
  ∃ i fn, p = .enter i ∧ points.node p = none ∧
    points.supplied p = some ⟨fn, i, true, some ("decision_cell_new", content)⟩

theorem Mapped.lookup {p : CallPoint P} (h : Mapped points p) :
    points.creationType prog p .word = some content := by
  obtain ⟨i, fn, _, node, mark⟩ := h
  unfold NodeMap.creationType
  rw [node, mark]
  rfl

/-- The parameter of the selected object constructor determines the
content type. Keep the original declaration and its renamed table entry. -/
def ObjectEntry (c : LinkedCode P) (tc : TypeCells Ty) (points : NodeMap (CallPoint P) Ty)
    (pt : CallPoint P) : Prop :=
  ∃ i id, ∃ sel : Specialization, ∃ name param kind,
    pt = .enter i ∧ points.node pt = none ∧ sel.fn.boundary.params = [param] ∧
    sel.fn.name = ObjKind.creatorName kind ∧
    objectOp sel.fn.name (releaseWalk tc param.type) = some (.create kind (releaseWalk tc param.type)) ∧
    c.definitions[i]? = some { objectDefinition tc { sel.fn with name } param
      (.create kind (releaseWalk tc param.type)) (.enter i) (.resume i) with selected := some sel } ∧
    points.supplied pt = some ⟨id, i, true, some (sel.fn.name, param.type)⟩

private theorem objectArgument {reach : StrandReach} {a : ActId} {param : BoundaryParam Ty}
    {k kind : ObjKind} {w walk : Owned → List ObjId} {value : Owned} {dest : Place}
    {next resume : CallPoint P} {store out : Store} {events : List RowEvent}
    (ran : execRow reach (takeArg tc a param (fun h =>
      (ObjectOp.create k w).apply h (resultPlace a) resume)) store [] =
      .ok out events (.create kind walk value dest next)) :
    kind = k ∧ walk = w ∧ dest = resultPlace a ∧ next = resume ∧
    store.get? ((Place.binding a param.name).redirectBy reach.redirect) = some (.owned value) := by
  have arg : ∃ h u es, store.get? ((Place.binding a param.name).redirectBy reach.redirect) = some h ∧
      execRow reach ((ObjectOp.create k w).apply h (resultPlace a) resume) u es =
        .ok out events (.create kind walk value dest next) := by
    unfold takeArg at ran
    dsimp only at ran
    split at ran <;> rw [execRow] at ran <;> dsimp only at ran <;> split at ran
    all_goals first | exact ⟨_, _, _, by assumption, ran⟩ | cases ran
  obtain ⟨h, u, es, get, done⟩ := arg
  cases h <;> simp only [ObjectOp.apply, execRow] at done <;> cases done
  exact ⟨rfl, rfl, rfl, rfl, get⟩

/-- Both reading and consuming the argument must yield the value used by
the creation control. Neither branch needs the step to have succeeded. -/
theorem ObjectEntry.argument {store : Store} {events : List RowEvent} {kind : ObjKind}
    {walk : Owned → List ObjId} {value : Owned} {dest : Place} {next : CallPoint P}
    (link : ObjectEntry c tc points f.point)
    (ran : execRow st.reach (Code.rowAt c f.point f.act) m.store [] =
      .ok store events (.create kind walk value dest next)) :
    ∃ (i : Nat) (sel : Specialization) (param : BoundaryParam Ty),
      f.point = .enter i ∧ next = .resume i ∧ (c.definitions[i]?.bind (·.selected)) = some sel ∧
      sel.fn.boundary.params = [param] ∧ points.creationType prog f.point kind = some param.type ∧
      walk = releaseWalk tc param.type ∧ dest = resultPlace f.act ∧
      m.store.get? ((Place.binding f.act param.name).redirectBy st.reach.redirect) = some (.owned value) := by
  obtain ⟨i, id, sel, name, param, k, pt, node, params, op, _, linked, mark⟩ := link
  rw [pt] at ran
  change execRow st.reach (match c.definitions[i]? with
    | some x => x.first f.act
    | none => .outside "unknown prelude entry") m.store [] = _ at ran
  rw [linked] at ran
  obtain ⟨kindEq, eq, dst, end_, arg⟩ := objectArgument (tc := tc) (param := param)
    (a := f.act) (k := k) (w := releaseWalk tc param.type) (resume := .resume i) ran
  refine ⟨i, sel, param, pt, end_, ?_, params, ?_, eq, dst, arg⟩
  · simp [linked]
  unfold NodeMap.creationType
  rw [node, mark, op, kindEq]
  cases k <;> rfl

/-- Forget the selection only after identifying the parameter read. -/
theorem ObjectEntry.row {store : Store} {events : List RowEvent} {kind : ObjKind}
    {walk : Owned → List ObjId} {value : Owned} {dest : Place} {next : CallPoint P}
    (link : ObjectEntry c tc points f.point)
    (ran : execRow st.reach (Code.rowAt c f.point f.act) m.store [] =
      .ok store events (.create kind walk value dest next)) :
    ∃ t, points.creationType prog f.point kind = some t ∧ walk = releaseWalk tc t ∧
      dest = resultPlace f.act ∧ (∃ i, f.point = .enter i ∧ next = .resume i) ∧
      ∃ x, m.store.get? ((Place.binding f.act x).redirectBy st.reach.redirect) = some (.owned value) := by
  obtain ⟨i, _, param, pt, resume, _, _, mapped, eq, dst, got⟩ :=
    link.argument (prog := prog) (m := m) (st := st) (f := f) ran
  exact ⟨param.type, mapped, eq, dst, ⟨i, pt, resume⟩, param.name, got⟩

/-- The value consumed or copied by a constructor fits the content type
when the selected parameter is present and typed before the row. -/
theorem ObjectEntry.fits {store : Store} {events : List RowEvent} {kind : ObjKind}
    {walk : Owned → List ObjId} {value : Owned} {dest : Place} {next : CallPoint P}
    (link : ObjectEntry c tc points f.point)
    (input : ∀ (i : Nat) (sel : Specialization) (param : BoundaryParam Ty), f.point = .enter i →
      (c.definitions[i]?.bind (·.selected)) = some sel → sel.fn.boundary.params = [param] →
      holdsFitExcept tc m.store param.type ((Place.binding f.act param.name).redirectBy st.reach.redirect) [] = true)
    (ran : execRow st.reach (Code.rowAt c f.point f.act) m.store [] =
      .ok store events (.create kind walk value dest next)) :
    ∃ ty, points.creationType prog f.point kind = some ty ∧ walk = releaseWalk tc ty ∧
      fitsTy tc ty value = true := by
  obtain ⟨i, sel, param, pt, _, selected, params, mapped, eq, _, got⟩ :=
    link.argument (prog := prog) (m := m) (st := st) (f := f) ran
  refine ⟨param.type, mapped, eq, ?_⟩
  simpa [holdsFitExcept, exemptUnder, got, fitsTyExcept, fitsTy] using input i sel param pt selected params

/-- No previously created object is needed to build the initial word. -/
theorem initial_handed {H : List (ObjId × ObjKind × Ty)} :
    HandleTypes.GoodHeld tc H content (.owned initial) := by
  intro o u mem
  change (o, u) ∈ ([] : List (ObjId × ObjKind × Ty)) at mem
  cases mem

/-- Each handle in the new state came from the selected argument before
the row. Use the type at the creating point, even after consumption. -/
theorem ObjectEntry.handed {store : Store} {events : List RowEvent} {kind : ObjKind}
    {walk : Owned → List ObjId} {value : Owned} {dest : Place} {next : CallPoint P}
    {ty : Ty} {H : List (ObjId × ObjKind × Ty)}
    (link : ObjectEntry c tc points f.point)
    (input : ∀ (i : Nat) (sel : Specialization) (param : BoundaryParam Ty), f.point = .enter i →
      (c.definitions[i]?.bind (·.selected)) = some sel → sel.fn.boundary.params = [param] →
      ∀ o u, HandleTypes.HeldAt tc m.store ((Place.binding f.act param.name).redirectBy st.reach.redirect)
        param.type o u → (o, u) ∈ H)
    (ran : execRow st.reach (Code.rowAt c f.point f.act) m.store [] =
      .ok store events (.create kind walk value dest next))
    (mapped : points.creationType prog f.point kind = some ty) :
    HandleTypes.GoodHeld tc H ty (.owned value) := by
  obtain ⟨i, sel, param, pt, _, selected, params, actual, _, _, got⟩ :=
    link.argument (prog := prog) (m := m) (st := st) (f := f) ran
  rw [Option.some.inj (mapped.symm.trans actual)]
  intro o u mem
  exact input i sel param pt selected params o u ((HandleTypes.heldAt_value got).mpr mem)

/-- Identify the two rows from the same definition that executed the
creation. The conclusion also constrains later uses of either row. -/
theorem ObjectEntry.flow {pt next : CallPoint P} {reach : StrandReach} {act : ActId}
    {store out : Store} {events : List RowEvent} {kind : ObjKind}
    {walk : Owned → List ObjId} {value : Owned} {dest : Place}
    (link : ObjectEntry c tc points pt)
    (ran : execRow reach (Code.rowAt c pt act) store [] =
      .ok out events (.create kind walk value dest next)) :
    CreationFlow c pt next kind walk := by
  obtain ⟨i, _, sel, name, param, k, rfl, _, _, _, _, linked, _⟩ := link
  have first : ∀ a, Code.rowAt c (.enter i) a = takeArg tc a param fun h =>
      (ObjectOp.create k (releaseWalk tc param.type)).apply h (resultPlace a) (.resume i) := by
    intro a
    change (match c.definitions[i]? with
      | some x => x.first a
      | none => .outside "unknown prelude entry") = _
    rw [linked]
    rfl
  rw [first] at ran
  obtain ⟨rfl, rfl, _, rfl, _⟩ := objectArgument (tc := tc) (param := param)
    (a := act) (k := k) (w := releaseWalk tc param.type) (resume := .resume i) ran
  refine CreationFlow.of_rows (by intro eq; cases eq) first ?_
  intro a
  change (match c.definitions[i]?.bind (·.after) with
    | some row => row a
    | none => .outside "unknown prelude continuation") = _
  rw [linked]
  rfl

/-- The same successful step that introduced the object fixes its identity
and type throughout the suffix. The value comes from the constructor's
argument before any consumption by the row. -/
theorem ObjectEntry.createdAs {later : Machine (CallPoint P)} {store : Store}
    {events : List RowEvent} {kind : ObjKind} {walk : Owned → List ObjId}
    {value : Owned} {dest : Place} {next : CallPoint P}
    (link : ObjectEntry c tc points f.point) (run : RunningFrame c env m s st f)
    (ran : execRow st.reach (Code.rowAt c f.point f.act) m.store [] =
      .ok store events (.create kind walk value dest next))
    (step : stepBy c env m s = some n) (path : Reaches c env n later) :
    ∃ t, CreatedAs c env prog points later (f.origin, (m.counts f.origin).creations) t ∧
      walk = releaseWalk tc t ∧ dest = resultPlace f.act ∧
      (∃ i, f.point = .enter i ∧ next = .resume i) ∧
      ∃ x, m.store.get? ((Place.binding f.act x).redirectBy st.reach.redirect) = some (.owned value) := by
  obtain ⟨t, lookup, facts⟩ := link.row (prog := prog) (m := m) (st := st) (f := f) ran
  exact ⟨t, .inr ⟨m, n, s, st, f, store, events, kind, walk, value, dest, next,
    run, ran, lookup, rfl, step, path⟩, facts⟩

/-- The remaining classification obligation on the linker (#2301) includes
resumptions. No step or resource availability is needed to classify a row. -/
def Classified (c : LinkedCode P) (tc : TypeCells Ty) (points : NodeMap (CallPoint P) Ty) : Prop :=
  ∀ (p : CallPoint P) act reach store out events kind walk value dest next,
    points.node p = none →
    execRow reach (Code.rowAt c p act) store [] = .ok out events (.create kind walk value dest next) →
    (Entry c tc p ∧ Mapped points p) ∨ ObjectEntry c tc points p

/-- The actual continuation is the result consumer in the very table
entry that created the object. It is fixed before the next scheduling
decision, regardless of which strand runs next. -/
theorem Classified.resumeRow {out : Store} {events : List RowEvent} {kind : ObjKind}
    {walk : Owned → List ObjId} {value : Owned} {dest : Place} {next : CallPoint P}
    (classified : Classified c tc points) (absent : points.node f.point = none)
    (ran : execRow st.reach (Code.rowAt c f.point f.act) m.store [] =
      .ok out events (.create kind walk value dest next)) :
    dest = resultPlace f.act ∧ ∀ a, Code.rowAt c next a = takeResult a := by
  rcases classified _ _ _ _ _ _ _ _ _ _ _ absent ran with ⟨link, _⟩ | object
  · obtain ⟨_, _, _, _, _, dst, i, pt, rfl⟩ := row (m := m) (st := st) (f := f) link ran
    rw [pt] at link
    exact ⟨dst, link.rows.2⟩
  obtain ⟨_, _, _, dst, ⟨i, pt, rfl⟩, _⟩ :=
    object.row (prog := []) (m := m) (st := st) (f := f) ran
  obtain ⟨j, _, _, _, _, _, entry, _, _, _, _, linked, _⟩ := object
  have same := CallPoint.enter.inj (pt.symm.trans entry)
  subst j
  refine ⟨dst, ?_⟩
  intro a
  change (match c.definitions[i]?.bind (·.after) with
    | some r => r a
    | none => .outside "unknown prelude continuation") = _
  rw [linked]
  rfl

/-- A successful private result row takes exactly the current owned
value from the redirected result place and records this consumption. -/
theorem consume_result {a : ActId} {reach : StrandReach} {store out : Store}
    {events : List RowEvent} {ctl : Control P}
    (ran : execRow reach (takeResult a) store [] = .ok out events ctl) :
    let q := (resultPlace a).redirectBy reach.redirect
    ∃ v, store.get? q = some (.owned v) ∧ store.put q none = some out ∧
      events = [.access { kind := .consume, place := q } none] ∧ ctl = .ret [v] := by
  rw [takeResult, execRow] at ran
  dsimp only at ran ⊢
  split at ran
  · rename_i h t _ got put
    cases h <;> simp only [ret, execRow] at ran <;> cases ran
    exact ⟨_, got, put, rfl, rfl⟩
  · cases ran

theorem Entry.flow {i : Nat} (link : Entry c tc (.enter i)) :
    CreationFlow c (.enter i) (.resume i) .word (releaseWalk tc content) := by
  refine ⟨?_, ?_, ?_⟩
  · intro eq
    cases eq
  · intro a reach store out events ctl ran
    rw [link.rows.1, execRow] at ran
    cases ran
    exact ⟨initial, rfl⟩
  · intro a reach store out events ctl ran
    rw [link.rows.2] at ran
    obtain ⟨v, _, _, _, eq⟩ := consume_result ran
    exact ⟨v, eq⟩

/-- Recover the inputs to the handle count from the same private row.
The cell starts with Open. A shared or frozen value comes from the
pre-row store and retains the types of all its handles. -/
theorem Classified.contents {store : Store} {events : List RowEvent} {kind : ObjKind}
    {walk : Owned → List ObjId} {value : Owned} {dest : Place} {next : CallPoint P}
    {eligible : List (ObjId × ObjKind × Ty) → Prop}
    (classified : Classified c tc points) (absent : points.node f.point = none)
    (ran : execRow st.reach (Code.rowAt c f.point f.act) m.store [] =
      .ok store events (.create kind walk value dest next))
    (word : Entry c tc f.point → fitsTy tc content initial = true)
    (input : ObjectEntry c tc points f.point →
      ∀ (i : Nat) (sel : Specialization) (param : BoundaryParam Ty), f.point = .enter i →
        (c.definitions[i]?.bind (·.selected)) = some sel → sel.fn.boundary.params = [param] →
        let q := (Place.binding f.act param.name).redirectBy st.reach.redirect
        holdsFitExcept tc m.store param.type q [] = true ∧
        ∀ H, eligible H → ∀ o u, HandleTypes.HeldAt tc m.store q param.type o u → (o, u) ∈ H) :
    ∃ ty, points.creationType prog f.point kind = some ty ∧ walk = releaseWalk tc ty ∧
      fitsTy tc ty value = true ∧ ∀ H, eligible H → HandleTypes.GoodHeld tc H ty (.owned value) := by
  rcases classified _ _ _ _ _ _ _ _ _ _ _ absent ran with ⟨link, mapped⟩ | object
  · obtain ⟨_, _, rfl, eq, rfl, _⟩ := row (m := m) (st := st) (f := f) link ran
    exact ⟨content, mapped.lookup, eq, word link, fun _ _ => initial_handed⟩
  obtain ⟨ty, mapped, eq, fit⟩ := object.fits (prog := prog) (m := m) (st := st) (f := f)
    (fun i sel p pt selected params => (input object i sel p pt selected params).1) ran
  exact ⟨ty, mapped, eq, fit, fun H h => object.handed (m := m) (st := st) (f := f)
    (fun i sel p pt selected params => (input object i sel p pt selected params).2 H h) ran mapped⟩

/-- Source nodes keep their event-based walk. The private case follows
from the actual linked row, even when there is no successor machine. -/
theorem walks (classified : Classified c tc points)
    (source : ∀ s st f store events kind walk value dest next,
      RunningFrame c env m s st f → points.node f.point ≠ none →
      execRow st.reach (Code.rowAt c f.point f.act) m.store [] =
        .ok store events (.create kind walk value dest next) →
      ∃ t, points.creationType prog f.point kind = some t ∧ walk = releaseWalk tc t) :
    CreationsWalkAt c env tc prog points m := by
  intro s st f store events kind walk value dest next run ran
  by_cases node : points.node f.point = none
  · rcases classified _ _ _ _ _ _ _ _ _ _ _ node ran with ⟨link, mapped⟩ | object
    · obtain ⟨_, _, rfl, eq, _⟩ := row (m := m) (st := st) (f := f) link ran
      exact ⟨content, mapped.lookup, eq⟩
    obtain ⟨t, lookup, eq, _⟩ := object.row (prog := prog) (m := m) (st := st) (f := f) ran
    exact ⟨t, lookup, eq⟩
  exact source _ _ _ _ _ _ _ _ _ _ run.1 node ran

/-- Carry the successful creation along the actual path, with the origin
and creation counter of the machine that took the step. -/
theorem createdAs {later : Machine (CallPoint P)} (link : Entry c tc f.point)
    (mapped : Mapped points f.point) (run : RunningFrame c env m s st f)
    (step : stepBy c env m s = some n) (path : Reaches c env n later) :
    let o := (f.origin, (m.counts f.origin).creations)
    CreatedAs c env prog points later o content ∧
      n.walks = m.walks ++ [(o, releaseWalk tc content)] := by
  obtain ⟨_, _, walk, _⟩ := taken link run step
  obtain ⟨i, _, ran⟩ := entryRow (f := f) link st.reach m.store
  exact ⟨.inr ⟨m, n, s, st, f, _, _, _, _, _, _, _, run, ran, mapped.lookup, rfl, step, path⟩, walk⟩

end Kernel.SuppliedCreation

namespace Kernel.InOrder

theorem creation_resume {P T : Type} (points : NodeMap P T) (i : Nat) (entry next : P) :
    (nodes points).creationResume i (.own entry) (.own next) = points.creationResume i entry next := rfl

variable {C P : Type} [Code C P] {code : C}

/-- The row of an ordinary activation in the member projection has the
same store and events. Only the points in its control have been lifted. -/
private theorem own_result {p : P} {a : ActId} {reach : StrandReach} {store out : Store}
    {events : List RowEvent} {ctl : Control (Point P)}
    (ran : execRow reach (Code.rowAt (Program.mk code) (Point.own p) a) store [] =
      .ok out events ctl) :
    ∃ raw, execRow reach (Code.rowAt code p a) store [] = .ok out events raw ∧
      ctl = control p none raw := by
  change execRow reach (row (control p none) (Code.rowAt code p a)) store [] = _ at ran
  rw [exec] at ran
  cases eq : execRow reach (Code.rowAt code p a) store [] with
  | stuck => rw [eq] at ran; cases ran
  | ok _ _ raw =>
    rw [eq] at ran
    cases ran
    exact ⟨raw, rfl, rfl⟩

/-- A private continuation above a member still executes the same
consumer. Neither the activation nor the caller's result is remapped. -/
theorem takeResult_row {p : P} {a : ActId} (resume : Code.rowAt code p a = Prelude.takeResult a) :
    Code.rowAt (Program.mk code) (Point.own p) a = Prelude.takeResult a := by
  change row (control p none) (Code.rowAt code p a) = _
  rw [resume]
  unfold Prelude.takeResult
  rw [row]
  congr 1
  funext h
  cases h <;> rfl

/-- Projection preserves the exact value removed from the result
place and the event that took it, including its redirection. -/
theorem creation_return {p : P} {a : ActId} {reach : StrandReach} {store out : Store}
    {events : List RowEvent} {ctl : Control (Point P)}
    (resume : Code.rowAt code p a = Prelude.takeResult a)
    (ran : execRow reach (Code.rowAt (Program.mk code) (Point.own p) a) store [] =
      .ok out events ctl) :
    let q := (Prelude.resultPlace a).redirectBy reach.redirect
    ∃ v, store.get? q = some (.owned v) ∧ store.put q none = some out ∧
      events = [.access { kind := .consume, place := q } none] ∧ ctl = .ret [v] := by
  rw [takeResult_row resume] at ran
  exact SuppliedCreation.consume_result ran

/-- A supplied constructor entered above a member keeps its creation and
private return controls, independently of the caller's saved stack. -/
theorem creation_flow {entry next : P} {kind : ObjKind} {walk : Owned → List ObjId}
    (flow : CreationFlow code entry next kind walk) :
    CreationFlow (Program.mk code) (Point.own entry) (Point.own next) kind walk := by
  refine ⟨fun eq => flow.distinct (Point.own.inj eq), ?_, ?_⟩
  · intro a reach store out events ctl ran
    obtain ⟨raw, done, rfl⟩ := own_result ran
    obtain ⟨value, rfl⟩ := flow.first a reach store out events raw done
    exact ⟨value, rfl⟩
  · intro a reach store out events ctl ran
    obtain ⟨raw, done, rfl⟩ := own_result ran
    obtain ⟨value, rfl⟩ := flow.after a reach store out events raw done
    exact ⟨value, rfl⟩

end Kernel.InOrder
