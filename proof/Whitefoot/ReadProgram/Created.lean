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

/-- A creation row names a continuation, so the running frame must be
at the entry. This argument uses no reachability or later return. -/
theorem creationEntry
    (statement : LinkedStatement r.built.parts.inv S.env.inputs (r.outer.apps.map Prod.fst)
      r.declarationIndex S S.code.code f mark)
    (ran : S.result m st f = .ok out es (.create kind walk value dest next)) :
    mark.entry = true := by
  obtain ⟨_, _, turn⟩ := statement.turn
  obtain ⟨_, i, _, _, pt, _⟩ := turn.continuation ran (n := next) (by simp [Control.continuations])
  have phase := statement.phase
  rw [pt] at phase
  change some (i, true) = some (mark.instanceIndex, mark.entry) at phase
  exact (Prod.mk.inj (Option.some.inj phase)).2.symm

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

end Kernel.ReadProgram.Parallel
