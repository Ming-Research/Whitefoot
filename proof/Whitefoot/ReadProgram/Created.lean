module

public import Whitefoot.ReadProgram.Started

/-! # Creation controls and their private returns on the started reader -/

@[expose] public section

namespace Kernel.ReadProgram.Parallel
open Prelude

private theorem creatorName {name : String} {walk : Owned → List ObjId} {kind : ObjKind}
    (op : objectOp name walk = some (.create kind walk)) :
    name = kind.creatorName ∧ kind ≠ .word := by
  cases hf : function? name with
  | none => simp [objectOp, hf] at op
  | some f =>
    simp [objectOp, hf] at op
    unfold function? at hf
    have hit := List.find?_some hf
    have same : f.name = name := eq_of_beq hit
    split at op <;> cases op
    all_goals
      constructor
      · rw [← same]
        assumption
      · intro h; cases h

variable {r : Parallel} {S : Realized (Started LinkedSites) SourcePt Ty}
  {base : NodeMap SourcePt Ty} {f : Frame SourcePt} {mark : SuppliedPoint Ty}
  {app : Application} {sel : Specialization} {m : Machine SourcePt} {st : Strand SourcePt}
  {out : Store} {es : List RowEvent} {kind : ObjKind} {walk : Owned → List ObjId}
  {value : Owned} {dest : Place} {next : SourcePt}

local notation "runCells" => executionCells r.built.parts.inv S.env.inputs

/-- A row that continues names a continuation, so the running frame must be
at the entry. This argument uses no reachability or later return. -/
theorem continuingEntry {ctl : Control SourcePt}
    (statement : LinkedStatement r.built.parts.inv S.env.inputs (r.outer.apps.map Prod.fst)
      r.declarationIndex S S.code.code f mark)
    (ran : S.result m st f = .ok out es ctl) (edge : next ∈ ctl.continuations) :
    mark.entry = true := by
  obtain ⟨_, _, turn⟩ := statement.turn
  obtain ⟨_, i, _, _, pt, _⟩ := turn.continuation ran edge
  have phase := statement.phase
  rw [pt] at phase
  change some (i, true) = some (mark.instanceIndex, mark.entry) at phase
  exact (Prod.mk.inj (Option.some.inj phase)).2.symm

theorem creationEntry
    (statement : LinkedStatement r.built.parts.inv S.env.inputs (r.outer.apps.map Prod.fst)
      r.declarationIndex S S.code.code f mark)
    (ran : S.result m st f = .ok out es (.create kind walk value dest next)) :
    mark.entry = true :=
  continuingEntry statement ran (next := next) (by simp [Control.continuations])

/-- The argument is read before the row consumes it. The same linked table
fixes the walk and the return point even if no next step is scheduled. -/
theorem objectCreated (nodes : S.nodeOf = r.linkedNodes S.code.code base)
    (statement : LinkedStatement r.built.parts.inv S.env.inputs (r.outer.apps.map Prod.fst)
      r.declarationIndex S S.code.code f mark)
    (index : (r.outer.apps.map Prod.fst)[mark.instanceIndex]? = some app)
    (chosen : specializationOf app.name app.types app.consts r.built.parts.inv = some sel)
    {param : BoundaryParam Ty} {k : ObjKind} (params : sel.fn.boundary.params = [param])
    (creator : objectOp sel.fn.name (releaseWalk runCells param.type) =
      some (.create k (releaseWalk runCells param.type)))
    (ran : S.result m st f = .ok out es (.create kind walk value dest next)) :
    kind = k ∧ sel.fn.name = kind.creatorName ∧
    S.nodeOf.creationType S.prog f.point kind = some param.type ∧
    walk = releaseWalk runCells param.type ∧ dest = resultPlace f.act ∧
    next = resumePt mark.instanceIndex ∧
    m.store.get? ((Place.binding f.act param.name).redirectBy st.reach.redirect) = some (.owned value) ∧
    S.nodeOf.creationResume mark.instanceIndex f.point next = true ∧
    CreationFlow S.code f.point next kind walk := by
  have first := creationEntry statement ran
  have resumed := (continuation nodes statement ran (n := next) (by simp [Control.continuations])).2.2
  have pt := (statement.selected first).1
  obtain ⟨enter, after⟩ := LinkedSites.object_rows (c := S.code.code) statement.linked index chosen params creator
  unfold Realized.result at ran
  rw [statement.dispatch, pt, enter] at ran
  obtain ⟨kindEq, walkEq, destination, nextEq, stored⟩ := SuppliedCreation.objectArgument
    (tc := runCells) (param := param) (a := f.act) (k := k) (w := releaseWalk runCells param.type)
    (resume := resumePt mark.instanceIndex) ran
  subst kind walk next
  obtain ⟨name, notWord⟩ := creatorName creator
  refine ⟨rfl, name, creationAt nodes statement first index chosen name ?_, rfl, destination, rfl,
    stored, resumed, ?_⟩
  · cases k with
    | word => exact False.elim (notWord rfl)
    | shared | frozen => exact ⟨param, params, rfl⟩
  · rw [pt]
    exact CreationFlow.at_source (code := S.code) (i := mark.instanceIndex)
      (tc := runCells) (param := param) enter after

theorem decisionCreated (nodes : S.nodeOf = r.linkedNodes S.code.code base)
    (statement : LinkedStatement r.built.parts.inv S.env.inputs (r.outer.apps.map Prod.fst)
      r.declarationIndex S S.code.code f mark)
    (index : (r.outer.apps.map Prod.fst)[mark.instanceIndex]? = some app)
    (chosen : specializationOf app.name app.types app.consts r.built.parts.inv = some sel)
    (name : sel.fn.name = "decision_cell_new") (params : sel.fn.boundary.params = [])
    (ran : S.result m st f = .ok out es (.create kind walk value dest next)) :
    kind = .word ∧ value = SuppliedCreation.initial ∧
    S.nodeOf.creationType S.prog f.point kind = some SuppliedCreation.content ∧
    walk = releaseWalk runCells SuppliedCreation.content ∧ dest = resultPlace f.act ∧
    next = resumePt mark.instanceIndex ∧ S.nodeOf.creationResume mark.instanceIndex f.point next = true ∧
    CreationFlow S.code f.point next kind walk := by
  have first := creationEntry statement ran
  have resumed := (continuation nodes statement ran (n := next) (by simp [Control.continuations])).2.2
  have pt := (statement.selected first).1
  obtain ⟨enter, after⟩ := LinkedSites.decision_rows (c := S.code.code) statement.linked index chosen name params
  unfold Realized.result at ran
  rw [statement.dispatch, pt, enter, execRow] at ran
  cases ran
  refine ⟨rfl, rfl, creationAt nodes statement first index chosen (kind := .word) name rfl,
    rfl, rfl, rfl, resumed, ?_⟩
  rw [pt]
  refine ⟨?_, ?_, ?_⟩
  · intro eq
    have bad : (0 : Nat) = 1 := congrArg SourcePt.phase eq
    cases bad
  · intro a reach store result events ctl ok
    change execRow reach (Code.rowAt S.code.code (suppliedPt mark.instanceIndex) a) store [] = _ at ok
    rw [enter, execRow] at ok
    cases ok
    exact ⟨_, rfl⟩
  · intro a reach store result events ctl ok
    change execRow reach (Code.rowAt S.code.code (resumePt mark.instanceIndex) a) store [] = _ at ok
    rw [after] at ok
    obtain ⟨v, eq, _⟩ := takeResult_ran ok
    exact ⟨v, eq⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem decisionArity :
    (function? "decision_cell_new").map (fun f => f.header.params.length) = some 0 := by
  decide +kernel

theorem originalName
    (chosen : specializationOf app.name app.types app.consts r.built.parts.inv = some sel)
    : sel.fn.name = app.name ∧ (sel.fn.name = "decision_cell_new" → sel.fn.boundary.params = []) := by
  unfold specializationOf at chosen
  obtain ⟨fn, source, built⟩ := Option.bind_eq_some_iff.mp chosen
  unfold Function.instantiate Function.instantiateIn at built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨ps, read, built⟩ := Option.bind_eq_some_iff.mp built
  split at built <;> try contradiction
  iterate 4
    obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  cases Option.some.inj built
  have equal := source
  unfold function? at equal
  have hit := List.find?_some equal
  have original : fn.name = app.name := eq_of_beq hit
  refine ⟨original, ?_⟩
  intro name
  change fn.name = "decision_cell_new" at name
  rw [← original, name] at source
  have arity := decisionArity
  rw [source] at arity
  have empty : fn.header.params = [] := List.length_eq_zero_iff.mp (Option.some.inj arity)
  simp only [empty, List.mapM_nil] at read
  change some [] = some ps at read
  change ps = []
  exact (Option.some.inj read).symm

/-- The row at this index uses the selected declaration even though the
linked function is stored under its application name. -/
theorem entryOrigin {ctl : Control SourcePt}
    (statement : LinkedStatement r.built.parts.inv S.env.inputs (r.outer.apps.map Prod.fst)
      r.declarationIndex S S.code.code f mark)
    (first : mark.entry = true)
    (index : (r.outer.apps.map Prod.fst)[mark.instanceIndex]? = some app)
    (chosen : specializationOf app.name app.types app.consts r.built.parts.inv = some sel)
    (ran : S.result m st f = .ok out es ctl) :
    ObjectOrigin runCells sel.fn ctl := by
  obtain ⟨orig, built, hit⟩ := linkDefinitions_selected statement.linked index chosen
  have row : Code.rowAt S.code.code f.point f.act = orig.first f.act := by
    rw [(statement.selected first).1]
    change linkedRow S.code.code.definitions S.code.code.sites.rowAt (suppliedPt mark.instanceIndex) f.act = _
    rw [linkedRow, suppliedRow?_entry, hit]
    rfl
  unfold Realized.result at ran
  rw [statement.dispatch, row] at ran
  exact supply_objectOrigin built ran

/-- Share and close also select the declaration on the entry step itself. -/
theorem continuingOrigin {ctl : Control SourcePt}
    (statement : LinkedStatement r.built.parts.inv S.env.inputs (r.outer.apps.map Prod.fst)
      r.declarationIndex S S.code.code f mark)
    (ran : S.result m st f = .ok out es ctl) (edge : next ∈ ctl.continuations) :
    mark.entry = true ∧ ∃ app sel, (r.outer.apps.map Prod.fst)[mark.instanceIndex]? = some app ∧
      r.declarationIndex app.id = some mark.fn ∧
      specializationOf app.name app.types app.consts r.built.parts.inv = some sel ∧
      ObjectOrigin runCells sel.fn ctl := by
  have first := continuingEntry statement ran edge
  obtain ⟨_, a, spec, idx, decl, chosen⟩ := statement.selected first
  exact ⟨first, a, spec, idx, decl, chosen, entryOrigin statement first idx chosen ran⟩

/-- Classification needs neither a supplied name hypothesis nor a return step. -/
theorem created (nodes : S.nodeOf = r.linkedNodes S.code.code base)
    (statement : LinkedStatement r.built.parts.inv S.env.inputs (r.outer.apps.map Prod.fst)
      r.declarationIndex S S.code.code f mark)
    (ran : S.result m st f = .ok out es (.create kind walk value dest next)) :
    mark.entry = true ∧ dest = resultPlace f.act ∧ next = resumePt mark.instanceIndex ∧
    S.nodeOf.creationResume mark.instanceIndex f.point next = true ∧
    CreationFlow S.code f.point next kind walk ∧
    ∃ app sel ty, (r.outer.apps.map Prod.fst)[mark.instanceIndex]? = some app ∧
      r.declarationIndex app.id = some mark.fn ∧
      specializationOf app.name app.types app.consts r.built.parts.inv = some sel ∧
      sel.fn.name = kind.creatorName ∧ S.nodeOf.creationType S.prog f.point kind = some ty ∧
      walk = releaseWalk runCells ty ∧
      ((kind = .word ∧ ty = SuppliedCreation.content ∧ value = SuppliedCreation.initial) ∨
       (kind ≠ .word ∧ ∃ p, sel.fn.boundary.params = [p] ∧ ty = p.type ∧
        m.store.get? ((Place.binding f.act p.name).redirectBy st.reach.redirect) = some (.owned value))) := by
  obtain ⟨first, a, spec, idx, decl, chosen, origin⟩ :=
    continuingOrigin statement ran (next := next) (by simp [Control.continuations])
  unfold ObjectOrigin at origin
  rcases origin with name | ⟨p, params, walkEq, op⟩
  · obtain ⟨word, initial, typed, released, slot, point, resume, flow⟩ :=
      decisionCreated nodes statement idx chosen name ((originalName chosen).2 name) ran
    subst kind
    exact ⟨first, slot, point, resume, flow, a, spec, _, idx, decl, chosen, name,
      typed, released, Or.inl ⟨rfl, rfl, initial⟩⟩
  · rw [walkEq] at op
    obtain ⟨_, name, typed, released, slot, point, stored, resume, flow⟩ :=
      objectCreated nodes statement idx chosen params op ran
    exact ⟨first, slot, point, resume, flow, a, spec, _, idx, decl, chosen, name,
      typed, released, Or.inr ⟨(creatorName op).2, p, params, rfl, stored⟩⟩

/-- The close entry initializes the private receiver before the handle
is retired. Only the continuation can return the receiver's later value. -/
theorem closeEntry {handle : Place}
    (statement : LinkedStatement r.built.parts.inv S.env.inputs (r.outer.apps.map Prod.fst)
      r.declarationIndex S S.code.code f mark)
    (ran : S.result m st f = .ok out es (.close handle dest next)) :
    mark.entry = true ∧ dest = resultPlace f.act ∧ next = resumePt mark.instanceIndex ∧
    out.get? (dest.redirectBy st.reach.redirect) = some (.owned (.agg false 0 .nil)) ∧
    (∀ a, Code.rowAt S.code next a = takeResult a) ∧
    ∃ app sel p, (r.outer.apps.map Prod.fst)[mark.instanceIndex]? = some app ∧
      r.declarationIndex app.id = some mark.fn ∧
      specializationOf app.name app.types app.consts r.built.parts.inv = some sel ∧
      sel.fn.name = "shared_close" ∧ sel.fn.boundary.params = [p] ∧
      handle = Place.binding f.act p.name := by
  obtain ⟨first, a, spec, idx, decl, chosen, origin⟩ :=
    continuingOrigin statement ran (next := next) (by simp [Control.continuations])
  unfold ObjectOrigin at origin
  obtain ⟨name, p, params⟩ := origin
  obtain ⟨enter, after⟩ := LinkedSites.close_rows (c := S.code.code) statement.linked idx chosen name params
  unfold Realized.result at ran
  rw [statement.dispatch, (statement.selected first).1, enter] at ran
  simp only [execRow] at ran
  split at ran
  · rename_i u _ put
    cases ran
    exact ⟨first, rfl, rfl, StateProof.get?_put_self put, after, a, spec, p, idx, decl, chosen,
      name, params, rfl⟩
  · cases ran

#print axioms closeEntry
#print axioms created

end Kernel.ReadProgram.Parallel
