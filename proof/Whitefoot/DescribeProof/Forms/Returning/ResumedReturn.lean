module

public import Whitefoot.DescribeProof.Forms.Returning.ResumedOutcome

/-!
# The source of a resumed return (#2124)

An in-place call takes a return edge immediately. Only an entered call
or a handle operation gives the single result to the phase 1 row.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof

def ResumesReturn {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source)
    (name : String) (s : Tree) : Prop :=
  ∃ e, s.kids.filter (·.prod == "expr") = [e] ∧
    ((∃ dc, declaredCall? prm sp src name e = some dc ∧ dc.endsRow = true) ∨ (objectOf prm src e).isSome = true)

open DescribeProof.RootTypes (AimsOff Off off_mk off_phase)
open DescribeProof.Formed (To to_nil to_flat)

set_option maxHeartbeats 1000000 in
theorem return_origin {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
    {pt : SourcePt} {s : Tree} {f : SourceFn} {rd : ActReads σ} {fuel : Nat}
    (zero : pt.phase = 0) (kind : s.prod = "return_stmt")
    {e : SymEdge σ} (mem : e ∈ stmtEdges prm sp src f pt s rd fuel)
    (live : e.exit = none) (same : e.dst.pos = pt.pos) (one : e.dst.phase = 1) :
    ResumesReturn prm sp src f.name s := by
  apply Classical.byContradiction
  intro bad
  suffices To (Off pt) (stmtEdges prm sp src f pt s rd fuel) from this e mem live ⟨same, one⟩
  have test : testKind? s = none := by simp [testKind?, valueForm?, kind]
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values tag targets binders guard
  have hEdge : ∀ (k : Nat) q acts call owns, AimsOff pt q → To (Off pt) (edge k q acts call owns) :=
    fun _ _ _ _ _ h => off_mk h
  have hWith : ∀ est (k : Nat) q dc after, AimsOff pt q → To (Off pt) (callEdgeWith est k q dc after) := by
    intro est k q dc after h
    simp only [callEdgeWith]
    split
    · exact off_mk h
    · exact to_nil
  have hCall : ∀ (k : Nat) q dc after, AimsOff pt q → To (Off pt) (callEdge k q dc after) :=
    fun k q dc after h => hWith [] k q dc after h
  have hReturned : ∀ x ∈ returned, AimsOff pt (some x.1) := by
    intro x hx a e
    cases e
    simp only [returned, List.mem_map, Option.mem_toList] at hx
    obtain ⟨p, via, rfl⟩ := hx
    rcases Formed.leavesVia_cases via with h | h | h | h | h <;> subst h
    · exact off_phase (show (13 : Nat) ≠ 1 by decide)
    · exact off_phase (show (14 : Nat) ≠ 1 by decide)
    · exact off_phase (show (9 : Nat) ≠ 1 by decide)
    · exact off_phase (show (4 : Nat) ≠ 1 by decide)
    · exact off_phase (show (12 : Nat) ≠ 1 by decide)
  have hEnding : ∀ (k : Nat) acts call, To (Off pt) (ending k acts call) := by
    intro k acts call e he none1
    simp only [ending, List.mem_map] at he
    obtain ⟨x, _, rfl⟩ := he
    cases none1
  have hReturning : ∀ (k : Nat) acts, To (Off pt) (returning k acts) := by
    intro k acts
    simp only [returning]
    split
    · exact hEnding _ _ _
    · exact to_flat fun x hx => hEdge _ _ _ _ _ (hReturned x hx)
  have hReturningCall : ∀ (k : Nat) dc after, To (Off pt) (returningCall k dc after) := by
    intro k dc after
    simp only [returningCall]
    split
    · split
      · exact hEnding _ _ _
      · exact to_nil
    · exact to_flat fun x hx => hCall _ _ _ _ (hReturned x hx)
  simp only [zero, Formed.early0, test, Option.getD_none, kind, ↓reduceIte]
  split
  · next expr single =>
    split
    · split
      · exact to_nil
      · split
        · exact hEdge _ _ _ _ _ fun a e => by
            cases e
            exact off_phase (show (16 : Nat) ≠ 1 by decide)
        · exact hReturningCall _ _ _
    cases declared : declaredCall? prm sp src f.name expr with
    | some dc =>
      dsimp only
      split
      · next enters => exact (bad ⟨expr, single, .inl ⟨dc, declared, enters⟩⟩).elim
      · exact hReturningCall _ _ _
    | none =>
      cases made : objectOf prm src expr with
      | some obj => exact (bad ⟨expr, single, .inr (Option.isSome_iff_exists.2 ⟨obj, made⟩)⟩).elim
      | none =>
        dsimp only
        split
        · exact hReturning _ _
        · exact to_nil
  · split
    · exact hReturning _ _
    · exact to_nil

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop}

theorem Here.resumed_return (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (expressions : ExpressionsTake R src env start m prior) (writes : WritesTake R src env start m prior)
    {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
    (read : ReadAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written)
    (statement : RootTypes.rowStmt fn f.point.pos s0 = pi.stmt)
    (one : f.point.phase = 1) (kind : pi.stmt.prod = "return_stmt")
    (origin : ResumesReturn (R.params src) (R.stateParams src) (R.source src) fn.name pi.stmt)
    (jumps : PlainJump R src m f strand) : ReturningStep R src m prior s f strand fn st0 inputs := by
  obtain ⟨e, single, made⟩ := origin
  have named : ((declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e).isSome ||
      (objectOf (R.params src) (R.source src) e).isSome) = true := by
    rcases made with ⟨dc, declared, _⟩ | object
    · simp [declared]
    · simp [object]
  have taken : takenNames (R.params src) (R.source src) fn.name pi.stmt f.point.pos =
      [hiddenName "result" f.point.pos] := by
    rcases made with ⟨dc, declared, enters⟩ | object
    · simp [takenNames, rowExprs, kind, single, entered_call declared enters]
    · simp [takenNames, rowExprs, kind, single, object]
  refine h.returning_statement premises free ex expressions writes read (.inl statement) one (.inr (.inl rfl))
    (.inl (read.kind.symm.trans kind)) jumps fun source ret row begun => ?_
  obtain ⟨copy, steps⟩ := after_row (prm := R.params src) (src := R.source src) (fn := fn)
    (name := fn.name) (pos := f.point.pos) (caller := none) (act := f.readAct) kind
  cases copy with
  | none =>
    rw [steps]
    exact does_outside fun owner => absurd owner (by decide +kernel)
  | some copy =>
    have point : f.point = ⟨fn.name, f.point.pos, 1, none⟩ :=
      RootTypes.source_same h.named rfl one h.caller
    have actual := source.trans (read.row f.act)
    have same : stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo f.point f.act fn pi =
        stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo
          ⟨fn.name, f.point.pos, 1, none⟩ f.readAct fn pi := by rw [← h.own, point]
    have slot := result_slot_listed (sp := R.stateParams src) (pt := f.point) (prm := R.params src) (source := R.source src)
      (c := R.symbolic src) (act := f.readAct) (row := Code.rowAt (R.code src) f.point f.act)
      (copy := copy) ((actual.trans same).trans steps)
    rw [result_slot_name] at slot
    exact returns_after ret row kind single named taken
      (return_slot_free premises (reached_plain premises free (newest_reached ex))
        (Kept.reserved (pos := f.point.pos) (.inr (.inl rfl))))
      (fun _ got => h.slot_content slot got) begun

end Kernel.FormsProof
