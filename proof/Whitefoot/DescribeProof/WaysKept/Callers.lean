module

public import Whitefoot.OwnProofs.RowFormedStep
public import Whitefoot.DescribeProof.WaysKept.Heads
public import Whitefoot.DescribeProof.WaysKept.Stack
public import Whitefoot.DescribeProof.WaysKept.Waiting

/-! # What a call keeps for its caller's references

A reference the caller held when it called a function with a body, and that is
valid still when the call ends, was recorded before the call (`called_quiet`), so
no event of the callee ended it. The activations it can refer into are the
caller's and those below it, which are in the store still (`called_live`). So each
value above a place it refers to has the head it had: the variant and the number
of parts (`called_heads`), whichever places the callee wrote [REF-2]. The
same holds at and above each range base and selecting set. -/

@[expose] public section


namespace Kernel
namespace WaysKept

open DescribeProof Others FrameStep StepHeads

section Source

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits}

/-- An activation below one the counts have numbered is one they have numbered. -/
theorem allocated_below {P : Type} {m : Machine P} {a b : ActId} (h : Allocated m b) (same : a.1 = b.1)
    (le : a.2 ≤ b.2) : Allocated m a := by
  obtain ⟨count, reserved⟩ := h
  rw [← same] at count reserved
  exact ⟨Nat.lt_of_le_of_lt le count, reserved⟩

/-- A place at a binding of an activation the store does not have holds nothing. -/
theorem unbound_none {P : Type} {m : Machine P} (inv : Inv m) {q : Place} {a : ActId} {x : String}
    (root : q.root = .binding a x) (gone : a ∉ m.store.acts) : m.store.get? q = none := by
  have none_ : m.store.root? (.binding a x) = none := by
    cases h : m.store.root? (.binding a x) with
    | none => rfl
    | some v => exact absurd (inv.bound a x (by rw [h]; rfl)) gone
  obtain ⟨r, path⟩ := q
  dsimp only at root
  subst root
  cases path <;> simp [Store.get?, none_]

/-- A machine an execution passes takes steps to each later one. -/
theorem suffix_reaches {C P : Type} [Code C P] {c : C} {env : Env} {x : Machine P} {earlier : List (Machine P)} :
    ∀ (before : List (Machine P)) (y : Machine P), Execution c env (y :: before) →
      (x :: earlier) <:+ (y :: before) → Reaches c env x y := by
  intro before
  induction before with
  | nil =>
    intro y _ sub
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with same _
      rw [← same]
      exact .refl _
    · exact absurd (List.suffix_nil.mp shorter) (List.cons_ne_nil _ _)
  | cons y0 before ih =>
    intro y ex sub
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with same _
      rw [← same]
      exact .refl _
    · obtain ⟨⟨from_, step⟩, rest⟩ := execution_tail ex
      exact (ih y0 rest shorter).tail step

/-- The returning row still runs in the callee. It cannot rebind a
reference of the suspended caller. -/
theorem quiet_through_return (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {ms prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms)
    (sub : prior <:+ ms) {s : StrandId}
    {act : ActId} {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt}
    {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {entry resume : SourcePt}
    {passed : List (String × Held)} {dests : List Place}
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    {top : Frame SourcePt} {rs : List Owned} {atEnd : Machine SourcePt}
    (ends : CalleeEnds R src prior s act earlier top rs atEnd) :
    FrameSteps.Quiet act made.trace atEnd.trace ∧ Allocated made act := by
  obtain ⟨under, n, later, _, _, returned, after, _⟩ := ends.returns
  have before := returned.before
  have ready := returned.ready
  have running := returned.running
  obtain ⟨last, events', ran, rfl⟩ := returned.row
  have reachEnd := newest_reached (execution_suffix ms n later ex (before.trans sub))
  have reachedEnd := (h.runsAt free reachEnd).owned.1
  obtain ⟨quiet, allocated⟩ := called_quiet h free ex sub (c := .call entry passed dests resume) trivial row before after
  -- The last row of the call puts no reference into a binding of the caller.
  have other : act ≠ top.act := by
    intro eq
    refine row.last n later before after top ?_ ready
    rw [read_ready (h.runsAt free reachEnd).toLandsAt ready, eq]
  have closing : RunningFrame (R.started src start received) env n s under top := by
    obtain ⟨live, st, found, _, pending, mode, rest, stack⟩ := ready
    obtain rfl := Option.some.inj (running.symm.trans found)
    exact ⟨reachEnd, live, found, pending, mode, rest, stack⟩
  have quiet : FrameSteps.Quiet act made.trace (n.afterRow s last events').trace :=
    quiet.trans (FrameSteps.row_quiet (R := (w.realized src env start received).run) reachedEnd (Realized.run_running.mpr closing) ran s other)
  exact ⟨quiet, allocated⟩

/-- The caller's own activations survive a wait. An already absent
activation below the caller cannot be allocated again. -/
theorem waiting_heads {made atEnd : Machine SourcePt} {act : ActId} {x : String} {i : Nat}
    {ts : List Place} {held : Held}
    (invMade : Inv made) (invAfter : Inv atEnd) (path : StepHeads.Path made atEnd)
    (allocated : Allocated made act)
    (stays : ∀ {a : ActId}, a.1 = act.1 → a ∈ made.store.acts → a ∈ atEnd.store.acts)
    (roots : ExitFacts.rootsOf ts held.support (ExitFacts.accessible .machine act))
    (valid : refValid atEnd.trace (.binding act x) = true)
    (initial : lastBind made.trace (.binding act x) = some (i, ts, held.support))
    (bound : lastBind atEnd.trace (.binding act x) = some (i, ts, held.support))
    {z q : Place} (above : q.covers z = true)
    (mem : (z ∈ ts ∧ q.path.length < z.path.length) ∨ z ∈ held.support.places) :
    RowKept.SameHead (made.store.get? q) (atEnd.store.get? q) := by
  have reaches := mem.elim (fun h => roots.1 z h.1) (roots.2 z)
  have same : q.root = z.root := (ov_covers_iff.mp above).1.symm
  by_cases live : StepHeads.Alive made atEnd z
  · rcases mem with ⟨target, lt⟩ | support
    · exact path.valid valid bound (OtherSteps.last_below initial) target live above lt
    · exact path.support valid bound (OtherSteps.last_below initial) support live above
  · -- The activation has ended before the call, and neither store has its bindings.
    obtain ⟨a, name, at_, gone⟩ : ∃ a name, z.root = .binding a name ∧
        ¬ (a ∈ made.store.acts ∧ a ∈ atEnd.store.acts) := by
      apply Classical.byContradiction
      intro none_
      exact live fun a name at_ => Classical.byContradiction fun no => none_ ⟨a, name, at_, no⟩
    rw [at_] at reaches
    have on : a.1 = act.1 := reaches.1
    have le : a.2 ≤ act.2 := reaches.le
    have ended : a ∉ made.store.acts := fun old => gone ⟨old, stays on old⟩
    have ended' : a ∉ atEnd.store.acts := fun now =>
      (path.numbered a now).elim ended fun fresh => fresh (allocated_below allocated on le)
    rw [unbound_none invMade (same.trans at_) ended, unbound_none invAfter (same.trans at_) ended']
    exact .same _

/-- From the machine `made` in which an activation called a function with a body
to the machine `atEnd` in which the call ended, each value strictly above a place
to which a reference the activation held refers keeps its head, where the
reference is valid at the end. -/
theorem called_heads (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {ms prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms)
    (sub : prior <:+ ms) {s : StrandId}
    {act : ActId} {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt}
    {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {entry resume : SourcePt}
    {passed : List (String × Held)} {dests : List Place}
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    {top : Frame SourcePt} {rs : List Owned} {atEnd : Machine SourcePt}
    (ends : CalleeEnds R src prior s act earlier top rs atEnd) {x : String} {held : Held} {ts : List Place}
    (root : made.store.root? (.binding act x) = some held) (refers : held.targets = some ts)
    (valid : refValid atEnd.trace (.binding act x) = true) {z q : Place}
    (above : q.covers z = true) (mem : (z ∈ ts ∧ q.path.length < z.path.length) ∨ z ∈ held.support.places) :
    RowKept.SameHead (made.store.get? q) (atEnd.store.get? q) := by
  obtain ⟨quiet, allocated⟩ := quiet_through_return h free ex sub row ends
  obtain ⟨under, n, later, _, _, returned, after, _⟩ := ends.returns
  obtain ⟨last, events', ran, rfl⟩ := returned.row
  have before := returned.before
  have ready := returned.ready
  have within := before.trans sub
  have reachMade := newest_reached (execution_suffix ms made earlier ex (row.before.trans sub))
  have reachEnd := newest_reached (execution_suffix ms n later ex within)
  have reachedMade := (h.runsAt free reachMade).owned.1
  have invMade : Inv made := inv_reaches reachMade (inv_start (R.started src start received))
  have invEnd : Inv n := inv_reaches reachEnd (inv_start (R.started src start received))
  -- The execution takes one machine to the other.
  have path : StepHeads.Path made n := by
    refine StepHeads.reaches_path (suffix_reaches (earlier := earlier) later n (execution_suffix ms n later ex within) ?_) invMade
    refine List.suffix_of_suffix_length_le row.before before ?_
    simp only [List.length_cons]
    omega
  have path := path.row invMade invEnd ran s
  have invAfter : Inv (n.afterRow s last events') := ((FrameStep.Rel.refl (s := s) invEnd).plainRow (y := s) ran).now
  have acts : (n.afterRow s last events').store.acts = n.store.acts := by
    rw [Machine.afterRow_store]
    exact RowFormedStep.row_acts ran
  obtain ⟨i, _, bound, _⟩ := ExitHistory.recordedAt reachedMade _ _ _ root refers
  refine waiting_heads (held := held) invMade invAfter path allocated (fun {_} on old => ?_)
    (StackOrder.targetsAt reachedMade root refers) valid bound ((quiet x).trans bound) above mem
  rw [acts]
  exact called_live h free ex sub row trivial before after ready.1 on old

end Source

end WaysKept
end Kernel
