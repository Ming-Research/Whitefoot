module

public import Whitefoot.SourceRowsRealize
public import Whitefoot.OwnProofs.CallCover
public import Whitefoot.ConcurrencyProof.ReplaySteps

/-! # From the selected target's operands to the installed frame

The two controls have different sources of activation numbers. Both
install the ordered arguments on the store left by the operand events.
Neither conclusion needs a node for the callee or a later return.
-/

@[expose] public section


namespace Kernel.TargetInstallation

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n : Machine P}
  {s : StrandId} {st : Strand P} {f : Frame P} {below : List (Frame P)}
  {mk : SourcePt → List Passed → P} {prm : RowParams} {src : Source}
  {scope : List (String × String)} {fuel : Nat} {t : CallTarget} {as : List Tree}
  {entry : SourcePt} {next : P} {out : Store} {events : List RowEvent} {ctl : Control P}

def bindings (t : CallTarget) (hs : List Held) : List (String × Held) :=
  boundArgs t.referenceParams ((t.params.map Prod.fst).zip hs)

theorem call {dest : Place} (kind : t.kind = .supplied entry)
    (selected : Code.rowAt c f.point f.act = targetRow mk prm src f.act scope fuel t as dest (some next))
    (step : stepBy c env m s = some n) (found : m.strand? s = some st)
    (empty : st.pending = []) (mode : st.mode = .run) (stack : st.frames = f :: below)
    (ran : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok out events ctl) :
    ∃ hs : List Held, hs.length = t.params.length ∧
      execRow st.reach (withAtoms prm src f.act scope fuel as fun vs => .finish (.goto vs))
        m.store [] = .ok out events (.goto hs) ∧
      ctl = .call (mk entry []) (bindings t hs) [dest] next ∧
      let a := (f.origin, (m.counts f.origin).acts)
      n.store = bindArgs out a (bindings t hs) ∧
      n.strands = Strands.setL m.strands { st with steps := st.steps + 1, frames :=
        { point := mk entry [], act := a, dests := [dest], origin := f.origin } ::
          { f with point := next } :: below } := by
  have given := ran
  rw [selected] at ran
  obtain ⟨hs, count, evaluated, _, rfl⟩ := targetRow_arguments kind ran
  obtain ⟨z, e, control, rfl⟩ := ReplaySteps.rowNextOfPlain step found empty mode stack given rfl
  refine ⟨hs, count, evaluated, rfl, ?_, ?_⟩
  · change z.store = _
    rw [call_store control, ReplaySteps.rowMachine_store, ReplaySteps.rowMachine_counts] <;> rfl
  · change z.strands = _
    rw [Strands.call_strands control, ReplaySteps.rowMachine_strands, ReplaySteps.rowMachine_counts] <;> rfl

theorem start {dest : Option Place} (kind : t.kind = .supplied entry)
    (selected : Code.rowAt c f.point f.act = startTargetRow mk prm src f.act scope fuel t as dest (some next))
    (step : stepBy c env m s = some n) (found : m.strand? s = some st)
    (empty : st.pending = []) (mode : st.mode = .run) (stack : st.frames = f :: below)
    (ran : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok out events ctl) :
    ∃ hs : List Held, hs.length = t.params.length ∧
      execRow st.reach (withAtoms prm src f.act scope fuel as fun vs => .finish (.goto vs))
        m.store [] = .ok out events (.goto hs) ∧
      (ownedAll ((bindings t hs).map Prod.snd)).isSome = true ∧
      let walk := if dest.isNone then some t.release else none
      let child := f.origin ++ [(m.counts f.origin).started]
      ctl = .start (mk entry []) (bindings t hs) dest next walk ∧
      n.store = bindArgs out (child, 0) (bindings t hs) ∧
      n.strands = Strands.setL (m.strands ++ [
        { id := child, frames := [{ point := mk entry [], act := (child, 0), origin := child }],
          resultTo := dest, resultRelease := walk }])
        { st with steps := st.steps + 1, frames :=
          { f with point := next, children := f.children ++ [child] } :: below } := by
  have given := ran
  rw [selected] at ran
  obtain ⟨hs, count, evaluated, _, owned, rfl⟩ := startTargetRow_arguments kind ran
  obtain ⟨z, e, control, rfl⟩ := ReplaySteps.rowNextOfPlain step found empty mode stack given rfl
  refine ⟨hs, count, evaluated, owned, rfl, ?_, ?_⟩
  · change z.store = _
    rw [start_store control, ReplaySteps.rowMachine_store, ReplaySteps.rowMachine_counts] <;> rfl
  · change z.strands = _
    simp only [applyControl] at control
    cases control
    rw [Strands.setStrand_strands, Machine.emit_strands, Strands.setCounts_strands]
    simp only [ReplaySteps.rowMachine_strands, ReplaySteps.rowMachine_counts] <;> rfl

end Kernel.TargetInstallation
