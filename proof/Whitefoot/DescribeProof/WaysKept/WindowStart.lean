module

public import Whitefoot.DescribeProof.WaysKept.CallWords
public import Whitefoot.DescribeProof.WaysKept.Occupancy

/-!
# Where a caller's window starts after a call (#2136)

A caller's reference that a call leaves valid passes through a window at a slot
the window's start and capacity place [WIN-1]. The call may write in the window
through what it was passed, its length included, but it leaves the two words
that place the slots (`body_word`): the events that could change them would have
ended the reference [REF-2].
-/

@[expose] public section


namespace Kernel.WaysKept

open DescribeProof DescribeProof.Formed StateProof.Extend

section Machines

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m' : Machine P}
  {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store}
  {evs : List RowEvent} {p : Place} {T : Ty}

/-- A storage in a root a call's arguments leave as it was has, at the machine
the call enters, the type the calling row left it, read by the frames that now
wait. -/
theorem calling_storage {entry resume : P} {args : List (String × Held)} {dests : List Place}
    (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: callers)
    (hr : R.result m st f = .ok store evs (.call entry args dests resume))
    (same : m'.store.root? p.root = store.root? p.root)
    (storage : RowEdit.storageAt R.tc store (R.rootTy st.frames store) p = some T) :
    RowEdit.storageAt R.tc m'.store (R.rootTy ({ f with point := resume } :: callers) m'.store) p = some T := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, point, _, _, _, again, _⟩ :=
    h.callResume rowEventsAgreeShared hp hm hs hr
  obtain ⟨_, stored, _, _⟩ := h.callControl hp hm hs hr
  have older := (h.rowBound hp hm hs hr).2
  have types : R.rootTy ({ f with point := resume } :: callers) m'.store p.root = R.rootTy st.frames store p.root := by
    have low : R.rootTy ({ f with point := resume } :: callers) = R.rootTy st.frames := by
      rw [hs]
      exact stackRootTy_point (prog := R.prog) point again
    rw [low, stored]
    exact (BelowView.bind (rank := R.order.rank) store (f.origin, ((m.afterRow st.id store evs).counts f.origin).acts) args).rootTy_eq (R := R) older p.root
  exact (RowOperands.storageAt_congr (q := p) same types).trans storage

end Machines

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed}

/-- **A call to a function with a body leaves the words that place a window's
slots**, where a reference of the caller into the window, or to a range of it,
is valid at the return. The window lies in a root of what the call passed, as
any the call writes in does. -/
theorem body_word (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    (direct : ∀ k l, (k :: l) <:+ prior → CallWrites.Direct (R.started src start received) env k)
    {s : StrandId} {act : ActId}
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {entry resume : SourcePt} {passed : List (String × Held)}
    {dests : List Place}
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    {k : Frame SourcePt} {rs : List Owned} {atEnd : Machine SourcePt}
    (ends : CalleeEnds R src prior s act earlier k rs atEnd)
    {root : String} {held : Held} {ts : List Place} (bound : made.store.root? (.binding act root) = some held)
    (refers : held.targets = some ts) (valid : refValid atEnd.trace (.binding act root) = true)
    {name : String} {v : Held} {us : List Place} (given : (name, v) ∈ passed) (ht : v.targets = some us)
    {q p z : Place} (target : q ∈ us) (inRoot : p.root = q.root) (present : store.holds p = true) {T : R.BodyTy}
    (storage : RowEdit.storageAt (w.realized src env start received).tc store
      ((w.realized src env start received).run.rootTy strand.frames store) p = some T)
    (above : p.covers z = true) (mem : (z ∈ ts ∧ p.path.length < z.path.length) ∨ z ∈ held.support.places)
    {i : Nat} (word : i ≠ Layout.slots) (notLen : i ≠ Layout.len) :
    RowKept.SameHead (store.get? (p.below [i])) (atEnd.store.get? (p.below [i])) := by
  have quiet := (quiet_through_return h free ex (List.suffix_cons m prior) row ends).1
  obtain ⟨under, n, later, below, callers, returns, after, frames, waits⟩ := ends.returns
  have reach₀ := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons m prior)))
  have reachₙ := newest_reached (execution_suffix _ n later ex (returns.before.trans (List.suffix_cons m prior)))
  have same : ∀ k l, (k :: l) <:+ prior → ∀ g' : Frame SourcePt, Ready k s g' → g'.act = g.act →
      g'.readAct = g.readAct := by
    intro k l there g' now eq
    rw [Others.read_ready (h.runsAt free
      (newest_reached (execution_suffix _ k l ex (there.trans (List.suffix_cons m prior))))).toLandsAt now,
      Others.read_ready (h.runsAt free reach₀).toLandsAt row.ready, eq]
  have own : g.act = act := (Others.read_ready (h.runsAt free reach₀).toLandsAt row.ready).symm.trans row.own
  obtain ⟨n₁, step, path⟩ := callee_path ex direct row returns after frames (waits.trans own.symm) same
  obtain ⟨owned₀, run₀⟩ := (h.runsAt free reach₀).owned
  have owned₁ := ((h.runsAt free (reach₀.tail (s := .strand s) step)).owned).1
  have ownedₙ := ((h.runsAt free reachₙ).owned).1
  have from_ : (w.realized src env start received).run.StepFrom made s strand n₁ :=
    ⟨owned₀, run₀.agree, row.running, step, run₀.share, run₀, owned₁.edge owned₀.2.2.1 (src := .strand s) step, step⟩
  obtain ⟨_, st₀, found₀, _, pending, mode, rest, stack⟩ := row.ready
  obtain rfl := Option.some.inj (row.running.symm.trans found₀)
  obtain ⟨liveₙ, stₙ, foundₙ, _, pendingₙ, modeₙ, restₙ, stackₙ⟩ := returns.ready
  obtain rfl := Option.some.inj (returns.running.symm.trans foundₙ)
  obtain ⟨storeₙ, evsₙ, resₙ, rfl⟩ := returns.row
  obtain ⟨fn, j, b, node, e, fa, ws, cb, _, point, caller, atNode, last, called, _, body, _⟩ :=
    ClauseReads.call_sides h.static owned₀ run₀ (Realized.run_running.mp (SharesKept.running_of from_ pending mode stack)) stack row.row
  obtain ⟨pos, begun, checked, _⟩ :=
    CallWrites.call_checked from_ owned₁ pending mode stack row.row point caller atNode last called body
  obtain ⟨_, _, param, _, copy⟩ := passed_reference begun checked given ht
  obtain ⟨_, _, run₁, act₁⟩ := begun.running
  have runₙ : (w.realized src env start received).run.Running n s under k :=
    ⟨⟨ownedₙ.2.2.1, rfl, Realized.run_calm⟩, liveₙ, returns.running, pendingₙ, modeₙ, restₙ, stackₙ⟩
  rcases (begun.under.passed_old begun.reached run₁ act₁ (begun.root copy) ht).1 q target with frozen | older
  · -- The frozen value stays while the reference the call was passed names it.
    have still := begun.frozen_kept checked (path.onRun (w.realized src env start received)) ownedₙ runₙ resₙ param copy ht
      (CallWrites.call_depth stack) target frozen
    rw [Machine.afterRow_store, FrameStep.get?_of_root (q := p.below [i]) (t' := storeₙ) (t := store)
      (by simpa only [Place.below, inRoot] using still)]
    exact .same _
  rw [← inRoot] at older
  have moved := begun.unmoved older
  have first : n₁.store.get? (p.below [i]) = store.get? (p.below [i]) :=
    FrameStep.get?_of_root (q := p.below [i]) moved
  rw [Machine.afterRow_store, ← first]
  by_cases constant : ∃ c, p.root = .constant c
  · obtain ⟨c, eq⟩ := constant
    have still : storeₙ.root? p.root = store.root? p.root := by
      rw [eq]
      exact begun.consts ownedₙ resₙ c
    rw [FrameStep.get?_of_root (q := p.below [i]) (still.trans moved.symm)]
    exact .same _
  have there : n₁.store.holds p = true := by
    unfold Store.holds
    rw [FrameStep.get?_of_root (q := p) moved]
    exact present
  have typed := calling_storage from_ pending mode stack row.row moved storage
  rcases call_word begun checked path ownedₙ runₙ resₙ older (begun.standing there) (fun c eq => constant ⟨c, eq⟩)
      typed word notLen with ⟨e, he, x, kind, writes, over⟩ | kept
  · obtain ⟨j, _, recorded, _⟩ := ExitHistory.recordedAt owned₀ _ _ _ bound refers
    have grew : made.trace.size ≤ n₁.trace.size := by
      simpa using (FrameStep.stepAt_rel (src := .strand s)
        (FrameStep.inv_reaches reach₀ (FrameStep.inv_start (R.started src start received))) step).trace.length_le
    have before := Nat.lt_of_lt_of_le (OtherSteps.last_below recorded) grew
    have since := (quiet root).trans recorded
    rcases mem with ⟨isTarget, lt⟩ | support
    · obtain ⟨ev, is, ended⟩ := StepHeads.covered_ends kind writes over above lt
      rw [StepHeads.spared_since valid since before isTarget e he ev is] at ended
      cases ended
    · exact (StepHeads.spared_support valid since before support he kind writes (ov_covers_trans over above)).elim
  · exact kept

end Kernel.WaysKept
