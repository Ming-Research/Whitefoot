module

public import Whitefoot.DescribeProof.Others
public import Whitefoot.OwnProofs.UnheldStates

/-!
# What one step leaves of what it did not move (part L8)

`EdgeLeaves` says of two adjacent machines what the step between them leaves: what
a strand whose record it did not change can read, and the state of an object no
strand held. It speaks of the machines alone and of no row's node. So it can hold
of the step that launches an overlap site, whose row realizes no node, and of the
steps after it, of which chapter 7's evidence says nothing.

`edge_leaves` gives it of the last step to a machine that landed, which chapter 7
speaks of. For a step on or after a launch it is an input, and #2482 owns it.
`EdgeLeaves.kept` and the field `objects` are what the description and the object
states read of it, for both kinds of step.
-/

@[expose] public section


namespace Kernel.DescribeProof

open ReadyArrivalsProof Others StrandLocal

/-- What the step from `m0` to `m` leaves.

- `strands`: of a strand that runs next at `m` with the record it had, the roots
  its frame reads: those of the strand's origin, and of the origin of the
  activation the frame is read in, which differ at a member of a site. No event of
  the step puts a reference into a binding of that activation.
- `objects`: the state of an object that no strand held. -/
structure EdgeLeaves (m0 m : Machine SourcePt) : Prop where
  strands : ∀ s f st, Ready m s f → m.strand? s = m0.strand? s → m0.strand? s = some st →
    SameOn (fun r => Readable id s st.holding r ∨ Readable id f.readAct.1 st.holding r) m0.store m.store ∧
      ∃ new : List Event, m.trace = m0.trace ++ new.toArray ∧ ∀ e ∈ new, Elsewhere f.readAct e
  objects : ∀ o, m0.obj? o ≠ none → (∀ y ∈ m0.strands, o ∉ y.holding) → Kernel.UnheldStates.Left o m0 m

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m0 m : Machine SourcePt} {before : List (Machine SourcePt)}

/-- The last step to a machine that landed leaves these. -/
theorem edge_leaves (h : LandsAt w permits src env start received m)
    (ex : Execution (R.started src start received) env (m :: m0 :: before)) : EdgeLeaves m0 m where
  strands := by
    intro s f st ready same found
    obtain ⟨kept, slots, quiet⟩ := others_since h ex ready same found
    have read : f.readAct.1 = s := slots ""
    refine ⟨?_, quiet⟩
    rw [read]
    exact ⟨fun r mem => kept.root r (mem.elim id id), fun a n mem => kept.act a n (mem.elim id id)⟩
  objects := by
    intro o there unheld
    obtain ⟨⟨_, step⟩, earlier⟩ := execution_tail ex
    have ran := h.from_ (newest_reached earlier) step
    exact Kernel.UnheldStates.step_left (R := w.realized src env start received) ran.source step unheld there

/-- What `OthersLocal.kept` asks of the last step, where the roots of the strand's
state were placed among those the step leaves. -/
theorem EdgeLeaves.kept (edge : EdgeLeaves m0 m)
    (placed : ∀ s f st, Ready m s f → m.strand? s = m0.strand? s → m0.strand? s = some st →
      ∀ state, R.stateAt src (SPt.of f.point) = some state → ∀ x ∈ state.roots, ∀ p,
        (R.reading src m0 before s f).place x.1 = some p →
          Readable id s st.holding p.root ∨ Readable id f.readAct.1 st.holding p.root)
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) (same : m.strand? s = m0.strand? s) :
    ∃ Z : Root → Prop, SameOn Z m0.store m.store ∧ (∀ x, Z (.binding f.readAct x)) ∧
      (∃ new : List Event, m.trace = m0.trace ++ new.toArray ∧ ∀ e ∈ new, Elsewhere f.readAct e) ∧
      ∀ state, R.stateAt src (SPt.of f.point) = some state → ∀ x ∈ state.roots, ∀ p,
        (R.reading src m0 before s f).place x.1 = some p → Z p.root := by
  obtain ⟨_, st, found, _⟩ := id ready
  have found0 : m0.strand? s = some st := same.symm.trans found
  obtain ⟨kept, quiet⟩ := edge.strands s f st ready same found0
  exact ⟨_, kept, fun _ => .inr rfl, quiet, placed s f st ready same found0⟩

end Kernel.DescribeProof
