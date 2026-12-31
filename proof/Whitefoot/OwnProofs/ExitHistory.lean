module

public import Whitefoot.OwnProofs.ExitFrames
public import Whitefoot.OwnProofs.ExitTrace
public import Whitefoot.OwnProofs.ExitRoots
public import Whitefoot.OwnProofs.ExitFacts
public import Whitefoot.OwnProofs.NodeAcceptance
public import Whitefoot.OwnProofs.Store

/-!
# Part L4, block E (#1070): the history of references and pending work

`ExitStackOrigins`, `ScopeExitRecords` and `PendingHeadOrigin` concern
the execution from `Machine.start`. The induction over `Reaches` needs the source of pending work for every nonempty suffix.
Only the head is exposed to the step proofs.
-/

@[expose] public section


namespace Kernel
namespace ExitHistory

open ExitFacts

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty}
  {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}

theorem callerRecords {g : Frame P} {callers : List (Frame P)} {store : Store}
    {es : List RowEvent} {ends : List String} {rs : List (Place × (Owned → List ObjId))} {n : P}
    (reach : R.Reached m) (run : R.Running m s st f)
    (frames : st.frames = f :: callers) (mem : g ∈ callers)
    (res : R.result m st f = .ok store es (.scopeExit ends rs n)) :
    atFrame R g fun _ a => records store (m.afterRow s store es).trace g.act a
      (· ∉ ends.map (Root.binding f.act)) := by
  have order := StackOrder.activationOrder reach (List.mem_of_find?_eq_some run.2.2.1)
  rw [frames] at order
  have older := ((List.pairwise_cons.mp order).1 g mem).2
  have apart : ∀ r, accessible R.order g.act r → r ∉ ends.map (Root.binding f.act) := by
    intro r acc hr
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
    exact (Nat.not_le_of_lt older) acc.le
  intro _ _ _ _ _ _ _ holder _ _
  refine ⟨apart _ accessible.self, ?_⟩
  intro v ts hv ht
  have selected := StackOrder.targetsAfterRow reach run res hv ht
  exact ⟨recordedAfter reach run res _ _ _ hv ht,
    fun q hq => apart _ (selected.1 q hq), fun q hq => apart _ (selected.2 q hq)⟩

private theorem rowRecords (d : RowWhole C P Ty) {ends : List String}
    {rs : List (Place × (Owned → List ObjId))} {n : P}
    (exit : d.ctl = .scopeExit ends rs n) (tracks : Tracks d.store d.f.act d.output) :
    records d.store (d.m.afterRow d.strand d.store d.events).trace d.f.act d.output
      (· ∉ ends.map (Root.binding d.f.act)) := by
  intro g hg valid
  constructor
  · intro mem
    obtain ⟨x, listed, eq⟩ := List.mem_map.mp mem
    exact (scope_names d exit hg valid listed).1 (Root.binding.inj eq).2.symm
  intro held ts hv ht
  refine ⟨recordedAfter d.reached d.running d.ran _ _ _ hv ht, ?_⟩
  constructor
  · intro q hq mem
    obtain ⟨x, listed, eq⟩ := List.mem_map.mp mem
    obtain ⟨_, miss, missKeys⟩ := scope_names d exit hg valid listed
    exact (tracks.away hg valid miss missKeys hv ht).1 q hq eq.symm
  · intro q hq mem
    obtain ⟨x, listed, eq⟩ := List.mem_map.mp mem
    obtain ⟨_, miss, missKeys⟩ := scope_names d exit hg valid listed
    exact (tracks.away hg valid miss missKeys hv ht).2 q hq eq.symm

theorem scopeOfTracks
    (rows : ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowWhole C P Ty),
      Tracks d.store d.f.act d.output) : ScopeExitRecords := by
  intro C P Ty _ _ R m s st f callers fn j o store es ends rs n reach run frames point out res
  refine ⟨?_, fun _ mem => callerRecords reach run frames mem res⟩
  obtain ⟨fn', j', pt, hz⟩ := realizes_at reach.1 run
  obtain ⟨fg, ik⟩ := Prod.mk.inj (Option.some.inj (pt.symm.trans point))
  subst fn' j'
  have exec := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨c, input, node, hat, acts, _⟩ := stepRealizes_ok hz
  have formed := nodeFormed_of_programFormed reach.1.2.1 hat
  obtain ⟨b, hb, hi, hn, rfl⟩ := nodeAt?_some hat
  let d : RowWhole C P Ty := StepRow.whole
    { R := R, m := m, strand := s, st := st, f := f, fn := fn, j := j, b := b
      node := node, input := input, output := o, store := store, events := es, ctl := .scopeExit ends rs n
      runs := reach.bare, running := run, point := pt, body := hb, atNode := hn
      state := Realized.stateAt_of hb hi, out := out, result := res }
  exact rowRecords d rfl (rows C P Ty d)

end ExitHistory

theorem exitStackOrigins : ExitStackOrigins := by
  intro C P Ty _ _ R m s st reach _ found
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have shape := (reached_strands reach.1 reach.2.2.1).2.2 st mem
  refine ⟨shape.redirect, (StackOrder.activationOrder reach mem).imp (fun h => h.2), ?_⟩
  intro f _ _ _ b a _ _ _
  exact ⟨StackOrder.parameterRoots reach f.act b, ExitHistory.recordsAt reach f.act a⟩

theorem scopeExitRecords : ScopeExitRecords := by
  apply ExitHistory.scopeOfTracks
  intro C P Ty _ _ d
  exact ExitHistory.tracked_row d

theorem pendingHeadOrigin : PendingHeadOrigin := by
  apply ExitHistory.pendingOfAligned
  intro C P Ty _ _ R m st reach live mem due
  exact ExitHistory.aligned_pending reach live mem due

end Kernel
