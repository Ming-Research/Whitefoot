module

public import Whitefoot.ConcurrencyProof.ReplaySteps
public import Whitefoot.DescribeProof.Returns.SuppliedEdits
public import Whitefoot.Prelude.Linked
public import Whitefoot.OwnProofs.ExitControlSame
public import Whitefoot.OwnProofs.ExitHolding

/-! # A continuing supplied row leaves the caller's roots alone in its control

Creation also writes the new object's root. In the shared case the
object number is fresh, so no previously held state is that root.
Close and scope exit can queue work, dealt with on its own turn.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open Strands ControlSame Prelude

/-- Neither the release nor delivery to a receiver can use a kept root. -/
def PrivatePending (s : StrandId) (held : List ObjId) (a : ActId) : Pending → Prop
  | .release p _ => ¬ KeptRoot s held a p.root
  | .endOfLife _ (some d) => ¬ KeptRoot s held a d.root
  | .endOfLife _ none => True
  | .drop _ => False

private theorem close_queue {P : Type} {m u : Machine P} {s : StrandId} {a : ActId}
    {hs held : List ObjId} {handle : Place} {ps : List Pending}
    (closed : Kernel.close m s hs handle (resultPlace a) = .ok (u, ps)) :
    ∀ q ∈ ps, PrivatePending s held a q := by
  simp only [Kernel.close] at closed
  split at closed <;> try contradiction
  unfold endHandle at closed
  split at closed <;> try contradiction
  split at closed <;> try contradiction
  dsimp only at closed
  split at closed
  · cases closed
    intro q hq
    obtain rfl := List.mem_singleton.mp hq
    split
    · exact fun kept => kept.2 resultName rfl
    · trivial
  · cases closed
    simp

/-- The control installs a continuation of this frame and queues
only work on its private places. -/
theorem private_queue {P : Type} {env : Env} {m n : Machine P} {s : StrandId}
    {y st z : Strand P} {f : Frame P} {rest : List (Frame P)} {ctl : Control P}
    {next : P} {accs : List Access} {eff e : List Effect}
    (control : PrivateControl f.act next ctl)
    (ran : applyControl env m st f rest ctl accs eff = .next n e)
    (before : m.strand? s = some y) (after : n.strand? s = some z)
    (same : y.id = st.id) (plain : st.redirect = []) (empty : st.pending = []) :
    z.frames = { f with point := next } :: rest ∧ z.mode = st.mode ∧ z.holding = st.holding ∧
    ∀ q ∈ z.pending, PrivatePending s z.holding f.act q := by
  have updated : ∃ ps, n.strands = setL m.strands
      { st with frames := { f with point := next } :: rest, pending := ps } ∧
      ∀ q ∈ ps, PrivatePending s st.holding f.act q := by
    have none : ∀ q ∈ st.pending, PrivatePending s st.holding f.act q := by simp [empty]
    cases control with
    | create => exact ⟨st.pending, ctlCreate_strands ran, none⟩
    | share => exact ⟨st.pending, ctlShare_strands ran, none⟩
    | input => exact ⟨st.pending, ctlInput_strands ran, none⟩
    | close =>
      obtain ⟨_, ps, closed, _, eq⟩ := ctlClose_strands ran
      simp only [Strand.reached_nil plain] at closed
      refine ⟨ps ++ st.pending, eq, ?_⟩
      rw [empty, List.append_nil]
      have sid := same.symm.trans (ExitOthers.strand_id before)
      rw [sid] at closed
      exact close_queue closed
    | exit own =>
      refine ⟨_, ReplaySteps.scopeExit_exact ran, ?_⟩
      rw [empty, List.nil_append]
      intro q mem
      obtain ⟨_, hq, rfl⟩ := List.mem_map.mp mem
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      obtain ⟨x, place⟩ := own p hp
      dsimp only
      rw [Strand.reached_nil plain, place]
      exact fun kept => kept.2 x rfl
  obtain ⟨ps, eq, all⟩ := updated
  change strandAt n.strands s = some z at after
  rw [eq] at after
  have is := Option.some.inj (after.symm.trans (strandAt_setL_self
    (st := { st with frames := { f with point := next } :: rest, pending := ps }) before same))
  rw [is]
  exact ⟨rfl, rfl, rfl, all⟩

theorem private_effect {P : Type} {env : Env} {m n : Machine P} {s : StrandId}
    {y st z : Strand P} {f : Frame P} {rest : List (Frame P)} {ctl : Control P}
    {next : P} {accs : List Access} {eff e : List Effect}
    (control : PrivateControl f.act next ctl)
    (ran : applyControl env m st f rest ctl accs eff = .next n e)
    (before : m.strand? s = some y) (after : n.strand? s = some z)
    (same : y.id = st.id) (held : y.holding = st.holding) (plain : st.redirect = [])
    (empty : st.pending = [])
    (fresh : (f.origin, (m.counts f.origin).creations) ∉ y.holding) :
    z.holding = y.holding ∧ ∀ r, KeptRoot s y.holding f.act r → RootKept.Same r m.store n.store := by
  have queue := private_queue control ran before after same plain empty
  refine ⟨queue.2.2.1.trans held.symm, ?_⟩
  intro r kept
  have off : ∀ x, StoreSame.Spares m.store r (Place.binding f.act x) :=
    fun x => .other fun eq => kept.2 x eq.symm
  cases control with
  | @create kind walk v =>
    refine create_ctl_same ran ?_ plain (off _)
    intro eq
    have read := kept.1
    rw [eq] at read
    cases kind with
    | frozen => exact read
    | word => exact read
    | shared => exact fresh read
  | share => exact share_ctl_same ran plain (off _)
  | input => exact input_ctl_same ran plain (off _)
  | close => exact close_ctl_same ran plain (off _)
  | exit => exact .of_eq (scopeExit_store ran)

/-- Combine the accesses of the row with its private control. The
root is selected at return, and is known readable after this step. -/
theorem SuppliedInput.continuing {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {b : BodyReturn R src m prior} {w : Witness R}
    {env : Env} {start : EntryStart} {sig : EntrySig (R.setting src)}
    {permits : HostPermits} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (input : SuppliedInput b env start sig)
    {u n : Machine SourcePt} {l : List (Machine SourcePt)} {y z : Strand SourcePt}
    {f : Frame SourcePt} {rest : List (Frame SourcePt)} {ctl : Control SourcePt}
    {next : SourcePt} {accs : List Access} {eff e : List Effect} {store : Store}
    {events : List RowEvent} {r : Root}
    (since : (input.next :: b.made :: b.earlier) <:+ (u :: l))
    (before : (u :: l) <:+ (input.last :: input.later))
    (running : RunningFrom (R.code src) env (R.startOf src start) u b.s y f)
    (act : f.act = b.k.act)
    (row : execRow y.reach (Code.rowAt (R.code src) f.point f.act) u.store [] = .ok store events ctl)
    (control : PrivateControl f.act next ctl)
    (ran : applyControl env (u.afterRow y.id store events)
      { y with steps := y.steps + 1 } f rest ctl accs eff = .next n e)
    (after : n.strand? b.s = some z) (kept : KeptRoot b.s b.under.holding b.k.act r)
    (read : StrandLocal.Readable id b.s z.holding r) :
    StrandLocal.Readable id b.s y.holding r ∧ FrameStep.Edits (WritesUnder.Under input.Edited) r u.store n.store := by
  have reach := newest_reached (soFar_before so (before.trans input.returns.before)).execution
  obtain ⟨owned, _⟩ := (h.runsAt free reach).owned
  have found := running.2.2.1
  have plain := ((reached_inv1 owned.1 owned.2.2.1).1.2.2 y (List.mem_of_find?_eq_some found)).redirect
  obtain ⟨held, same⟩ := private_effect control ran (y := y)
    (by rw [ExitOthers.afterRow_strand?]; exact found) after rfl rfl plain running.2.2.2.1
    (by rw [Machine.afterRow_counts]; exact Hold.unheld owned found _)
  rw [held] at read
  have fixed := same r ⟨read, by rw [act]; exact kept.2⟩
  rw [Machine.afterRow_store] at fixed
  exact ⟨read, .same (input.running_edits h free so since before running act row r kept) fixed⟩

end Kernel.DescribeProof.Returns
