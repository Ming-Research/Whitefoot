module

public import Whitefoot.DescribeProof.Returns.SuppliedPending
public import Whitefoot.CallProof.CallWritten

/-! # One turn of the supplied activation before its return -/

@[expose] public section


namespace Kernel.DescribeProof.Returns.SuppliedInput

open ReadyArrivalsProof Prelude

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {b : BodyReturn R src m prior} {env : Env} {start : EntryStart} {sig : EntrySig (R.setting src)}
  {w : Witness R} {permits : HostPermits} {received : start.Formed}

/-- The top frame remains the supplied activation while its control
and pending work run. -/
def Active (b : BodyReturn R src m prior) (y : Strand SourcePt) : Prop :=
  y.mode = .run ∧ (∀ q ∈ y.pending, PrivatePending b.s y.holding b.k.act q) ∧
  ∃ f rest, y.frames = f :: rest ∧ f.act = b.k.act ∧ (R.layout src).supplied f.point = some b.info.callee

/-- The projection needed from the linked rows, independent of the
access comparison or the caller's state. -/
def Controls (R : Reader) (src : SourceProgram) : Prop :=
  ∀ pt fn a reach store out events ctl, (R.layout src).supplied pt = some fn →
    execRow reach (Code.rowAt (R.code src) pt a) store [] = .ok out events ctl →
    (∃ next, PrivateControl a next ctl ∧ (R.layout src).supplied next = some fn) ∨
      ∃ rs, ctl = .ret rs

/-- The code and point layout use the same instance. Only a definition
with a second phase has to identify a continuation in the layout. -/
def RowsFromSupply (R : Reader) (src : SourceProgram) : Prop :=
  ∀ pt name, (R.layout src).supplied pt = some name →
    ∃ tc inputs fn types consts entry next d row,
      supply tc inputs fn types consts entry next = some (d : Definition SourcePt) ∧
      (row = d.first ∨ d.after = some row) ∧
      (∀ a, Code.rowAt (R.code src) pt a = row a) ∧
      (d.after.isSome = true → (R.layout src).supplied next = some name)

theorem RowsFromSupply.controls (rows : RowsFromSupply R src) : Controls R src := by
  intro pt name a reach store out events ctl marked ran
  obtain ⟨_, _, _, _, _, _, next, _, _, built, which, same, resume⟩ := rows pt name marked
  rw [same a] at ran
  rcases supply_control built which ran with ⟨privateCtl, more⟩ | ⟨v, ret⟩
  · exact .inl ⟨next, privateCtl, resume more⟩
  · exact .inr ⟨[v], ret⟩

theorem advance (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (controls : Controls R src) (input : SuppliedInput b env start sig)
    {u v : Machine SourcePt} {l : List (Machine SourcePt)} {y z : Strand SourcePt}
    (since : (input.next :: b.made :: b.earlier) <:+ (u :: l))
    (before : (v :: u :: l) <:+ (input.last :: input.later))
    (found : u.strand? b.s = some y) (later : v.strand? b.s = some z)
    (live : v.ended = none) (changed : z ≠ y) (active : Active b y) :
    Active b z ∧ ∀ r, KeptRoot b.s b.under.holding b.k.act r → StrandLocal.Readable id b.s z.holding r →
      StrandLocal.Readable id b.s y.holding r ∧ FrameStep.Edits (WritesUnder.Under input.Edited) r u.store v.store := by
  have ex := (soFar_before so (before.trans input.returns.before)).execution
  have path := newest_reached ex
  obtain ⟨ownedV, _⟩ := (h.runsAt free path).owned
  obtain ⟨⟨source, step⟩, prev⟩ := execution_tail ex
  have reach := newest_reached prev
  obtain ⟨owned, _⟩ := (h.runsAt free reach).owned
  obtain ⟨mode, queue, f, rest, frames, act, marked⟩ := active
  have own := FrameLevels.run_step reach found mode step live (by
    rw [later, found]
    exact fun eq => changed (Option.some.inj eq))
  cases due : y.pending with
  | cons p ps =>
    obtain ⟨n, e, ran, rfl⟩ := ReplaySteps.pendingNext own found due
    rw [ExitOthers.commit_strand?] at later
    obtain ⟨stack, md, held, owes, same⟩ := pending_effect found later due queue ran
      (show n.statementsLive from ownedV.statementsLive)
    refine ⟨⟨md.trans mode, owes, f, rest, stack.trans frames, act, marked⟩, ?_⟩
    intro r kept read
    rw [held] at read
    exact ⟨read, .same .refl (same r ⟨read, kept.2⟩)⟩
  | nil =>
    have running : RunningFrom (R.code src) env (R.startOf src start) u b.s y f :=
      ⟨reaches_started.1 reach, running_of_stepAt step, found, due, mode, rest, frames⟩
    obtain ⟨store, events, ctl, n, e, row, ran, rfl⟩ := ReplaySteps.rowNext own found due mode frames
    rw [ExitOthers.commit_strand?] at later
    rcases controls _ _ _ _ _ _ _ _ marked row with ⟨next, control, point⟩ | ⟨rs, rfl⟩
    · have plain := ((reached_inv1 owned.1 owned.2.2.1).1.2.2 y (List.mem_of_find?_eq_some found)).redirect
      have look : (u.afterRow y.id store events).strand? b.s = some y := by
        rw [ExitOthers.afterRow_strand?]; exact found
      obtain ⟨stack, md, _, owes⟩ := private_queue control ran look later rfl plain due
      rw [act] at owes
      refine ⟨⟨md.trans mode, owes, _, rest, stack, act, point⟩, ?_⟩
      intro r kept read
      exact input.continuing (n := n) h free so since ((List.suffix_cons _ _).trans before)
        running act row control ran later kept read
    · obtain ⟨x, idX, popped, strands⟩ := CallProof.return_frames ran (show n.ended = none from live)
      rw [ReplaySteps.rowMachine_strands] at strands
      change Strands.strandAt n.strands b.s = some z at later
      rw [strands] at later
      have eq := Option.some.inj (later.symm.trans (Strands.strandAt_setL_self (st := x) found idX.symm))
      obtain ⟨t, mem, g, top, same⟩ := input.survives _ _ (since.trans (List.suffix_cons _ _)) before
      have sid := (ExitHistory.frame_ids owned (running_of_stepAt step) (List.mem_of_find?_eq_some found)
        f (by rw [frames]; exact List.mem_cons_self)).trans (ExitOthers.strand_id found)
      have idT := (ExitHistory.frame_ids ownedV live mem g top).symm.trans
        ((congrArg Prod.fst ((same.trans input.same).trans act.symm)).trans sid)
      have lookup := strand?_of_nodup (strandIds_nodup path) mem
      rw [idT, ExitOthers.commit_strand?] at lookup
      change Strands.strandAt n.strands b.s = some t at lookup
      rw [strands] at lookup
      obtain rfl := Option.some.inj (later.symm.trans lookup)
      rw [eq, popped] at top
      have order := StackOrder.activationOrder owned (List.mem_of_find?_eq_some found)
      rw [frames] at order
      have lt := ((List.pairwise_cons.mp order).1 g top).2
      rw [same, input.same, act] at lt
      exact (Nat.lt_irrefl _ lt).elim

end Kernel.DescribeProof.Returns.SuppliedInput
