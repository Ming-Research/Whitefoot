import Whitefoot.DescribeProof.HostList
import Whitefoot.DescribeProof.ReturnFinish

/-! # Scope ends after a host result reaches a binding or an update target -/

namespace Kernel.DescribeProof.HostCalls

open FormsProof StrandLocal StateProof

/-- A statement that takes the result directly has no pending result slot.
Its roots come from the caller or from the new binding. Use the stack
resumed by this very call to compare references at the end of the wait. -/
theorem host_finish {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    {m made atEnd : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env start received m prior)
    {s : StrandId} {f g : Frame SourcePt} {strand : Strand SourcePt}
    (ready : Ready m s f) (resumption : Resumed m s strand g f)
    {store : Store} {events : List RowEvent} {fn : HostFn} {args : List Owned}
    {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    {params : List (RootEntry (R.setting src).toRelSetting)} {v : Held} {values : List Held}
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.host fn args waits dest writes next))
    (host : HostGives R src made g strand store fn args writes params v values)
    (wrote : HostWrote (m :: prior) s made earlier g strand store events fn args waits dest writes next v values atEnd)
    (delivery : Arrivals.JoinWrite (Readable id s strand.holding) atEnd.trace m.trace dest)
    {st S : State (R.setting src)} {b : ArrivalAt (R.setting src)}
    (state : R.stateAt src (SPt.of g.point) = some st)
    (wf : S.WellFormed = true) (named : FormalsNamed S)
    (place : b.place = (R.reading src made earlier s g).place)
    (history : b.history = R.history src m.trace)
    (same : SameOn (Readable id s strand.holding) b.store m.store)
    (roots : ∀ r ∈ S.roots, (∃ old ∈ st.roots, old.1 = r.1) ∨
      b.place r.1 = some (Place.binding f.readAct r.1))
    {taken late : List (Act (R.setting src))}
    (each : ∀ a ∈ taken ++ late, ∃ x pos, a = .leave (binderName x pos) ∧
      Unselected (made.emit s (events.map RowEvent.toEvKind)).trace (.binding f.readAct (binderName x pos)))
    {inputs : SValuation → Prop}
    (follow : ∀ u, inputs u → CoversUnder (R.setting src) S b u → versionsFollow (R.setting src) S u b = true)
    (slots : hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) f.point f.act) f.point f.readAct = []) :
    ∃ out, ActsTaken (R.setting src) S taken b b inputs out ∧
      Arrivals.TakenResult R src m prior s f (S.applyAll taken).readMeasures late b out := by
  obtain ⟨now, callers, found, stack, resumed, holding⟩ := resumption
  have current := newest_reached so.execution
  have mine : f.readAct.1 = s := by
    rw [Others.read_ready (h.runsAt free current).toLandsAt ready]
    exact ready_own (h.runsAt free current).toLandsAt ready
  have before := soFar_before so row.before
  have others := Others.keeps_arrivals (h.lands free before.execution) covered before
  have references := caller_reference h covered free before row.running stack current ready found resumed state
  have placed : ∀ r ∈ S.roots, ∀ p, b.place r.1 = some p → Readable id s strand.holding p.root := by
    intro r mem p loc
    rcases roots r mem with ⟨old, prev, name⟩ | own
    · rw [place, ← name] at loc
      exact Arrivals.placed_readable (R := R) (src := src) (f := g) (state := st)
        (Arrivals.stores_within (h.lands free before.execution) before.execution) (by rw [row.own]; exact mine)
        (fun o no => others.apart s g strand callers o row.running stack no st state) old prev p loc
    · rw [Option.some.inj (loc.symm.trans own)]
      exact mine
  have valid : ∀ r ∈ S.roots, (R.setting src).refValid b.history (.binding f.readAct r.1) =
      refValid m.trace (.binding f.readAct r.1) := by
    intro r _
    rw [history, (h.validity _ _).1]
  have logged := ExitHistory.recordedAt (h.runsAt free current).source
  have whole : ∀ r ∈ S.roots, ∀ p, b.place r.1 = some p → ∀ u, m.store.get? p = some u →
      u.targets.isNone = false → p = Place.binding f.readAct r.1 := by
    intro r mem p loc u get ref
    rcases roots r mem with ⟨old, prev, name⟩ | own
    · rw [place, ← name] at loc
      rw [← row.own, ← name]
      exact references old prev p loc u get ref
    · exact Option.some.inj (loc.symm.trans own)
  obtain ⟨refs, holds⟩ := Arrivals.same_holds (R := R) (src := src) (f := f) (m := m)
    logged same valid placed whole (by
      intro x u get ok q mem
      have near := Arrivals.stores_within (h.lands free so.execution) so.execution m List.mem_cons_self
        f.readAct x u get q mem
      have obj := ready_held h free current ready found x u get ok q mem
      rw [holding] at obj
      exact readable_of_accessible mine q.root near obj)
  have leave : ∀ {xs : List (Act (R.setting src))}, (∀ a ∈ xs, a ∈ taken ++ late) → Formed.AllLeave xs := by
    intro xs sub a mem
    obtain ⟨_, _, eq, _⟩ := each a (sub a mem)
    exact ⟨_, eq⟩
  refine Arrivals.finish h.validity h.laws wf named valid refs holds same (fun _ => trivial)
    (fun r mem => placed r (Formed.leaves_roots (leave fun _ h => List.mem_append_left _ h) r
      (Formed.leaves_roots (leave fun _ h => List.mem_append_right _ h) r mem))) ?_ follow ?_
  · intro a mem
    obtain ⟨x, pos, eq, away⟩ := each a mem
    refine ⟨x, pos, eq, ?_, host_unselected h free so.execution row host wrote delivery mine away⟩
    rw [place, ← row.own]
    exact reading_place (binder_own _ _)
  · intro _ _ _ _
    rw [slots]
    rfl

end Kernel.DescribeProof.HostCalls
