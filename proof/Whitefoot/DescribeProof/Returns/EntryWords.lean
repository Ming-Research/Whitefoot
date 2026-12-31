module

public import Whitefoot.DescribeProof.Returns.WindowPaths
public import Whitefoot.DescribeProof.WaysKept.WindowStart

/-! # Layout words protected by a callee's entry copy

The reference used in the return clause may have been formed during
argument evaluation. Its entry copy is bound before the callee runs,
so its validity rules out covering writes through the last row.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open Kernel.WaysKept _root_.Kernel.DescribeProof.Formed StateProof.Extend

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed}

theorem entry_word (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    (direct : ∀ k l, (k :: l) <:+ prior → CallWrites.Direct (R.started src start received) env k)
    {s : StrandId} {act : ActId}
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {entry resume : SourcePt} {passed : List (String × Held)}
    {dests : List Place}
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    {k : Frame SourcePt} {rs : List Owned} {atEnd : Machine SourcePt}
    (ends : CalleeEnds R src prior s g.act earlier k rs atEnd)
    {x : String} {held : Held} {ts : List Place} (entryCopy : (entryName x, held) ∈ passed)
    (refers : held.targets = some ts) (valid : refValid atEnd.trace (.binding k.act (entryName x)) = true)
    {name : String} {v : Held} {us : List Place} (given : (name, v) ∈ passed) (ht : v.targets = some us)
    {q p z : Place} (target : q ∈ us) (inRoot : p.root = q.root) (present : store.holds p = true) {T : R.BodyTy}
    (storage : RowEdit.storageAt (w.realized src env start received).tc store
      ((w.realized src env start received).run.rootTy strand.frames store) p = some T)
    (above : p.covers z = true) (mem : (z ∈ ts ∧ p.path.length < z.path.length) ∨ z ∈ held.support.places)
    {i : Nat} (word : i ≠ Layout.slots) (notLen : i ≠ Layout.len) :
    RowKept.SameHead (store.get? (p.below [i])) (atEnd.store.get? (p.below [i])) := by
  have lands := h.lands free ex
  obtain ⟨under, n, later, below, callers, returns, after, frames, waits⟩ := ends.returns
  obtain ⟨n₁, from_, _, owned₁, path, ownedₙ, runₙ⟩ :=
    ClauseReads.path_to_return lands ex direct row returns after frames waits
  obtain ⟨owned₀, run₀⟩ := (lands.earlier ex row.before).owned
  obtain ⟨_, st₀, found₀, _, pending, mode, rest, stack⟩ := row.ready
  obtain rfl := Option.some.inj (row.running.symm.trans found₀)
  obtain ⟨storeₙ, evsₙ, resₙ, rfl⟩ := returns.row
  letI := R.bodyTypes src
  obtain ⟨fn, j, b, node, e, fa, ws, cb, _, point, caller, atNode, last, called, _, body, _⟩ :=
    ClauseReads.call_sides h.static owned₀ run₀ (Realized.run_running.mp (SharesKept.running_of from_ pending mode stack)) stack row.row
  obtain ⟨pos, begun, checked, _⟩ :=
    CallWrites.call_checked from_ owned₁ pending mode stack row.row point caller atNode last called body
  obtain ⟨_, _, _, _, copy⟩ := passed_reference begun checked given ht
  obtain ⟨_, _, run₁, act₁⟩ := begun.running
  have older := (begun.under.passed_old begun.reached run₁ act₁ (begun.root copy) ht).1 q target
  rw [← inRoot] at older
  have moved := begun.unmoved older
  have first : n₁.store.get? (p.below [i]) = store.get? (p.below [i]) :=
    FrameStep.get?_of_root (q := p.below [i]) moved
  rw [Machine.afterRow_store, ← first]
  have began := CallWrites.callee_act from_ pending mode stack row.row point caller atNode last called (path.onRun (w.realized src env start received)) ownedₙ
    returns.running frames waits
  rw [began] at valid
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
  rcases call_word begun checked path ownedₙ (Realized.run_running.mpr runₙ) resₙ older (begun.standing there) (fun c eq => constant ⟨c, eq⟩)
      typed word notLen with ⟨e, he, x, kind, writes, over⟩ | kept
  · obtain ⟨_, _, before, since⟩ := copy_bound begun path ownedₙ runₙ resₙ entryCopy refers
    rcases mem with ⟨isTarget, lt⟩ | support
    · obtain ⟨ev, is, ended⟩ := StepHeads.covered_ends kind writes over above lt
      rw [StepHeads.spared_since valid since before isTarget e he ev is] at ended
      cases ended
    · exact (StepHeads.spared_support valid since before support he kind writes (ov_covers_trans over above)).elim
  · exact kept

end Kernel.DescribeProof.Returns
