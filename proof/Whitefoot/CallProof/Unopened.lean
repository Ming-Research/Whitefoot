module

public import Whitefoot.OwnProofs.WholeRuns
public import Whitefoot.CallProof.ClosedStates
public import Whitefoot.CallProof.RowClimb
public import Whitefoot.CallRuns
public import Whitefoot.OwnProofs.PassedValid
public import Whitefoot.OwnProofs.WaitingAbove

/-!
# No state opened under a call made inside an atomic statement [WAIT-1]

A state among the old roots has an open statement in a frame below the
callee. Thus the callee cannot wait. Nor can any function it calls. This
rules out even the *name* of an open state at each of their nodes, including
a suspended caller's resume point. The store in which the binding is read
does not matter.
-/

@[expose] public section


namespace Kernel.CallProof

open CallWrites

variable {T Ty K C P : Type}

variable [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] [DecidableEq Ty]
  {R : Realized C P Ty} {w : Ongoing R.run} {prog : Prog T K} {r : Realization T P} {ms : Nat → Machine P} {p j e : Nat}

/-- At a turn at which the callee runs over the frames that wait for it, an
open statement below it excludes waiting by the callee. -/
theorem unopened_at {vm : ViewMap} {s : StrandId} {st : Strand P} {g : Frame P} {a k : Nat} {u : StrandId}
    {y : Strand P} {h : Frame P} {rest : List (Frame P)}
    (M : RowPremises prog R.code r R.env ms p) (agree : RunsAgree vm R.nodeOf.node r R.val)
    (waiting : WaitsDeclared R.prog prog vm) (opens : OpensOnlyWhereWaiting prog r)
    (starts : BeginsAt R.code R.env (ms j) s st g (ms (j + 1)) w.call.act) (lt : j < p) (ap : a ≤ p)
    (reached : R.run.Reached (ms a)) (active : R.run.Running (ms a) u y h) (is : h.act = w.call.act)
    (stack : y.frames = h :: rest) (below : ∀ x ∈ w.below, x ∈ rest)
    (point : R.nodeOf h.point = some (w.call.fn, k)) (le : e ≤ p) :
    ∀ o, w.Old (.state o) → ¬ OpenedUnder R.code R.env r ms p w.call.act e o := by
  intro o old
  obtain ⟨_, x, hx, opened⟩ : o ∈ w.held ∧ ∃ x ∈ w.below, StateHeld.Opened R.run x := old
  obtain ⟨waits, formed, declared⟩ := waiting
  have shut : WaitingAbove.Above R.run waits h.point rest :=
    WaitingAbove.at_top (WaitingAbove.waitingTracking formed _) reached active stack
  have first := (M.laid.began M.paths.selfTail (M.run.before ap) (Realized.run_running.mp active)
    (agree.site _ _ _ point)).1
  rw [is] at first
  refine DoesNotWait.unopened ?_ M opens le o
  intro t fn f bound began found
  obtain rfl := Began.same M.run starts lt began bound first ap
  cases waitsF : f.boundary.waits with
  | false => rfl
  | true =>
    have closed := shut _ _ point ((declared _ _ found).trans waitsF) x (below x hx)
    exact (StateHeld.closed_opened closed opened).elim

/-- At the first turn after a call, an open statement below the callee
excludes waiting by the callee. This suffices throughout the call, including
the stores before individual accesses within a row. -/
theorem unopened_of_begun {vm : ViewMap} {s : StrandId} {st : Strand P} {g : Frame P}
    {store : Store} {args : List (String × Held)}
    (M : RowPremises prog R.code r R.env ms p) (agree : RunsAgree vm R.nodeOf r R.val)
    (waiting : WaitsDeclared R.prog prog vm) (opens : OpensOnlyWhereWaiting prog r)
    (starts : BeginsAt R.code R.env (ms j) s st g (ms (j + 1)) w.call.act) (lt : j < p)
    (begun : CallWrites.Begun w (ms (j + 1)) store args) (le : e ≤ p) :
    ∀ o, w.Old (.state o) → ¬ OpenedUnder R.code R.env r ms p w.call.act e o := by
  obtain ⟨y, h, ready, is⟩ := begun.running
  obtain ⟨rest, stack⟩ := ready.2.2.2.2.2
  obtain ⟨above, fr, shape, act, ⟨k, point⟩, _⟩ := begun.under.parts ready.2.2.1
  have order := StackOrder.activationOrder begun.reached (List.mem_of_find?_eq_some ready.2.2.1)
  rw [stack] at shape order
  obtain ⟨below, _, _, only⟩ := front_order shape order
  have same : h = fr := (only (is.trans act.symm)).2
  subst fr
  have active : R.run.Running (ms (j + 1)) w.call.strand y h :=
    ⟨⟨ready.1, rfl, Realized.run_calm⟩, ready.2⟩
  exact unopened_at M agree waiting opens starts lt lt begun.reached active is stack below point le

end Kernel.CallProof
