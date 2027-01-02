module

public import Whitefoot.DescribeProof.Forms.Returning.OutcomeNames
public import Whitefoot.DescribeProof.Forms.Returning.Ordinary

/-!
# Propagating the result of a call (#2124)

Only a call that enters a function reaches phase 1. A declared operation
executed in place has its two outgoing edges at the first row instead.
The resumed row takes the result slot before testing its variant.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof

theorem entered_call {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
    {source : Source} {name : String} {dc : DeclaredCall σ} {e : Tree}
    (declared : declaredCall? prm sp source name e = some dc) (enters : dc.endsRow = true) :
    callsFunction prm source name e = true := by
  unfold callsFunction
  cases call : callOf prm source e with
  | some c => rfl
  | none =>
    cases instance_ : instanceOf? prm source name none e with
    | some _ => rfl
    | none =>
      unfold declaredCall? at declared
      rw [call, instance_] at declared
      dsimp only at declared
      split at declared
      · split at declared
        · cases declared
        · split at declared
          · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 declared
            cases enters
          · cases declared
      · cases declared

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop}

theorem Here.outcome_spared (h : Here R src m prior s f strand fn s0 st0 inputs)
    (others : OthersKeep R src env m prior) (plain : m.Plain) :
    Spares st0 f.readAct (R.reading src m prior s f) (outcomeName f.point.pos) := by
  intro r mem q at_ value got refers
  have placed := others.placed s f h.ready st0 h.state r mem q at_ (.inr ⟨value, got, refers⟩)
  refine ⟨congrArg Place.root placed, fun p inside => ?_⟩
  exact open_root (Kept.reserved (pos := f.point.pos) (.inr (.inr (.inl rfl))))
    (plain.store.get (p := q) got p (List.mem_append.2 inside))

theorem result_slot_name (pos : SPos) : s!"{pos}.0 result" = RootTypes.takenName pos := by
  change toString pos ++ ".0 result" = (toString pos ++ ".0 ") ++ "result"
  rw [String.append_assoc, show ".0 " ++ "result" = ".0 result" by decide +kernel]

theorem Here.resumed_outcome (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (others : OthersKeep R src env m prior)
    (expressions : ExpressionsTake R src env start m prior) (writes : WritesTake R src env start m prior)
    {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
    (read : ReadAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written)
    (statement : RootTypes.rowStmt fn f.point.pos s0 = pi.stmt)
    (one : f.point.phase = 1) (prop : (propagated? pi.stmt).isSome = true)
    (jumps : PlainJump R src m f strand) : ReturningStep R src m prior s f strand fn st0 inputs := by
  have original := row_propagation premises.reads h.mem h.stands (by rw [statement]; exact prop)
  have kind := read.kind.trans original.1
  obtain ⟨e, passed⟩ := Option.isSome_iff_exists.1 prop
  obtain ⟨k, x, o, rhs, shape, right, _, form, noValue, binds, exprs, fresh⟩ :=
    propagation_shape premises.reads h.mem h.stands statement passed
  obtain ⟨dc, declared, enters, typed, outcome⟩ :=
    h.outcome_type premises.accepts premises.reads premises.laws one statement kind noValue passed
  have taken : takenNames (R.params src) (R.source src) fn.name pi.stmt f.point.pos =
      [hiddenName "result" f.point.pos] := by
    simp [takenNames, exprs, entered_call declared enters]
  have taking : RootTypes.Taking (RootTypes.rowStmt fn f.point.pos s0) := by
    rw [statement]
    exact .inl ⟨by simp [testKind?, noValue, kind], .inl ⟨e, passed⟩⟩
  have kids : pi.stmt.kids = [.leaf k, .leaf x, .leaf o, rhs] := by rw [shape]; rfl
  have ordinary : [Tree.leaf k, .leaf x, .leaf o, rhs].find? (·.prod == "ordinary_let_rhs") = none := by
    obtain ⟨_, eq⟩ := RootTypes.node_of right (by decide)
    rw [eq]
    rfl
  have found : [Tree.leaf k, .leaf x, .leaf o, rhs].find? (·.prod == "propagate_let_rhs") = some rhs := by
    obtain ⟨_, eq⟩ := RootTypes.node_of right (by decide)
    rw [eq]
    rfl
  refine h.returning_statement premises free ex expressions writes read (.inl statement) one (.inr (.inl rfl))
    (.inr original) jumps fun source ret row begun => ?_
  obtain ⟨copy, steps⟩ := propagating_after_row (prm := R.params src) (src := R.source src) (fn := fn)
    (name := fn.name) (pos := f.point.pos) (caller := none) (act := f.readAct) kind form noValue kids ordinary found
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
    have plain := reached_plain premises free (newest_reached ex)
    refine propagates_after ret row kind form noValue kids ordinary found prop binds taken
      (return_slot_free premises plain (Kept.reserved (pos := f.point.pos) (.inr (.inl rfl))))
      (fun _ got => h.slot_content slot got)
      (fun _ got => h.taken_owned premises.accepts premises.reads premises.laws one taking slot got)
      typed (fun _ got => ?_) outcome (h.outcome_spared others plain)
      (machine_before premises.reads h.mem ⟨"%outcome", by decide, f.point.pos, rfl⟩) fresh begun
    exact h.slot_typed slot (h.slot_value_typed premises.accepts premises.reads premises.laws one
      (.inl taking) slot got) typed got

end Kernel.FormsProof
