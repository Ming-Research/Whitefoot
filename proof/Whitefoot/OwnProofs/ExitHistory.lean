import Whitefoot.OwnProofs.ExitFrames
import Whitefoot.OwnProofs.ExitTrace
import Whitefoot.OwnProofs.ExitRoots
import Whitefoot.OwnProofs.ExitFacts
import Whitefoot.OwnProofs.NodeAcceptance
import Whitefoot.OwnProofs.Store

/-!
# Part L4, block E (#1070): the history of references and pending work

`ExitStackOrigins`, `ScopeExitRecords`, `TransferRecords` and
`PendingHeadOrigin` concern the execution from `Machine.start`. The induction
over `Reaches` needs the source of pending work for every nonempty suffix.
Only the head is exposed to the step proofs.
-/

namespace Kernel
namespace ExitHistory

open ExitFacts

theorem outside {act : ActId} {q : Place}
    (apart : ∀ y, q.root ≠ .binding act y) : outsideAct act q = true := by
  unfold outsideAct
  cases hq : q.root with
  | binding a x =>
    show (a != act) = true
    exact bne_iff_ne.mpr fun e => apart x (by rw [hq, e])
  | _ => rfl

/-- Even if the parameter and argument already held identical references,
the event proving validity must be at or after the start of this row. -/
theorem transferOfStack (stack : ExitStackOrigins) : TransferRecords := by
  intro C P Ty _ _ R m s st f fn j b node store es n reach run point body atNode transfers res
  obtain ⟨g, i, hg, hz⟩ := realizes_at reach.1 run
  rw [point] at hg
  obtain ⟨eg, ei⟩ := Prod.mk.inj (Option.some.inj hg)
  subst g i
  have exec := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨c, input, nd, hat, acts, leaves⟩ := stepRealizes_ok hz
  have formed := nodeFormed_of_programFormed reach.1.2.1 hat
  obtain ⟨b', hb', hi, hn, rfl⟩ := nodeAt?_some hat
  rw [body] at hb'
  cases hb'
  rw [atNode] at hn
  cases hn
  have one := SelfTransfer.singleton reach.1.2.2.2.1 body atNode formed transfers
  let d := SelfTransfer.TransferRow.ofStep R s j reach.1 (recording reach) body transfers one res acts leaves
  obtain ⟨_, hend, hs, _, _, callers, frames⟩ := run
  have source := (stack C P Ty R m s st reach hend hs).2.2 f (by rw [frames]; simp)
  have params := (source fn j b input point body (Realized.stateAt_of (R := R) body hi)).1
  dsimp only
  intro x t member
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨v, arg, bound, _, ref⟩ := d.reference hk
  obtain ⟨ts, ht⟩ := Option.isSome_iff_exists.mp ref
  have roots := params k x t hk (tempName "arg" k) (by simp) v ts arg ht
  refine ⟨v, ts, bound, ht, d.fresh member bound ht ?_ ?_⟩
  · exact List.all_eq_true.mpr fun q hq => outside (roots.1 q hq).2
  · exact List.all_eq_true.mpr fun q hq => outside (roots.2 q hq).2

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
  {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}

/-- All names in a scope end belong to the activation executing the row. -/
theorem endingNames {store : Store} {es : List RowEvent} {ends : List Root}
    {rs : List (Place × (Owned → List ObjId))} {n : P}
    (reach : R.Reached m) (run : RunningFrame R.code R.env m s st f)
    (res : R.result m st f = .ok store es (.scopeExit ends rs n)) :
    ∀ r ∈ ends, ∃ x, r = .binding f.act x := by
  obtain ⟨_, _, _, hz⟩ := realizes_at reach.1 run
  unfold Realized.result at res
  rw [res] at hz
  obtain ⟨c, a, node, _, acts, _⟩ := stepRealizes_ok hz
  simp only [stepActs, Bool.and_eq_true] at acts
  have control := acts.2
  unfold controlMatches at control
  generalize nodeReleases c a node.evs = released at control
  obtain ⟨rels, names⟩ := released
  simp only [Bool.and_eq_true, beq_iff_eq] at control
  rw [control.1.1]
  intro r hr
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
  exact ⟨x, rfl⟩

theorem callerRecords {g : Frame P} {callers : List (Frame P)} {store : Store}
    {es : List RowEvent} {ends : List Root} {rs : List (Place × (Owned → List ObjId))} {n : P}
    (reach : R.Reached m) (run : RunningFrame R.code R.env m s st f)
    (frames : st.frames = f :: callers) (mem : g ∈ callers)
    (res : R.result m st f = .ok store es (.scopeExit ends rs n)) :
    atFrame R g fun _ a => records store (m.afterRow s store es).trace g.act a (· ∉ ends) := by
  have order := StackOrder.activationOrder reach (List.mem_of_find?_eq_some run.2.2.1)
  rw [frames] at order
  have older := ((List.pairwise_cons.mp order).1 g mem).2
  have apart : ∀ r, accessible g.act r → r ∉ ends := by
    intro r acc hr
    obtain ⟨x, rfl⟩ := endingNames reach run res r hr
    exact (Nat.not_le_of_lt older) acc.2
  intro _ _ _ _ _ _ _ holder _ _
  refine ⟨apart _ ⟨rfl, Nat.le_refl _⟩, ?_⟩
  intro v ts hv ht
  have selected := StackOrder.targetsAfterRow reach run res hv ht
  exact ⟨recordedAfter reach run res _ _ _ hv ht,
    fun q hq => apart _ (selected.1 q hq), fun q hq => apart _ (selected.2 q hq)⟩

private theorem rowRecords (d : RowRun C P Ty) {ends : List Root}
    {rs : List (Place × (Owned → List ObjId))} {n : P}
    (exit : d.ctl = .scopeExit ends rs n) (tracks : Tracks d.store d.f.act d.output) :
    records d.store (d.m.afterRow d.strand d.store d.events).trace d.f.act d.output (· ∉ ends) := by
  intro g hg valid
  constructor
  · intro mem
    obtain ⟨x, eq, ne, _⟩ := scope_names d exit hg valid mem
    exact ne (Root.binding.inj eq).2
  intro held ts hv ht
  refine ⟨recordedAfter d.reached d.running d.result _ _ _ hv ht, ?_⟩
  constructor
  · intro q hq mem
    obtain ⟨x, eq, _, miss, missKeys⟩ := scope_names d exit hg valid mem
    exact (tracks.away hg valid miss missKeys hv ht).1 q hq eq
  · intro q hq mem
    obtain ⟨x, eq, _, miss, missKeys⟩ := scope_names d exit hg valid mem
    exact (tracks.away hg valid miss missKeys hv ht).2 q hq eq

theorem scopeOfTracks
    (rows : ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowRun C P Ty),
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
  have ordinary : node.transfers = false := by
    cases ht : node.transfers with
    | false => rfl
    | true =>
      have single := SelfTransfer.singleton reach.1.2.2.2.1 hb hn formed ht
      simp only [stepActs, Bool.and_eq_true] at acts
      have control := acts.2
      simp [controlMatches, single, nodeReleases, nodeReleasesFrom, Ev.goesOn, Ev.endsStep] at control
  let d : RowRun C P Ty :=
    { R := R, m := m, strand := s, st := st, f := f, fn := fn, j := j, b := b
      node := node, input := input, output := o, store := store, events := es, ctl := .scopeExit ends rs n
      reached := reach, running := run, point := pt, body := hb, atNode := hn, ordinary := ordinary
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

theorem transferRecords : TransferRecords := ExitHistory.transferOfStack exitStackOrigins

theorem scopeExitRecords : ScopeExitRecords := by
  apply ExitHistory.scopeOfTracks
  intro C P Ty _ _ d
  exact ExitHistory.tracked_row d

theorem pendingHeadOrigin : PendingHeadOrigin := by
  apply ExitHistory.pendingOfAligned
  intro C P Ty _ _ R m st reach live mem due
  exact ExitHistory.aligned_pending reach live mem due

theorem Machine.afterRow_strand? {P : Type} (m : Machine P) (s : StrandId) (store : Store) (evs : List RowEvent)
    (t : StrandId) : (m.afterRow s store evs).strand? t = m.strand? t := by
  unfold Machine.strand?
  rw [Machine.afterRow_strands]

end Kernel
