module

public import Whitefoot.DescribeProof.Expressions.WaitingEdge
public import Whitefoot.DescribeProof.Expressions.WaitingRecords
public import Whitefoot.DescribeProof.Expressions.WaitingMachine

/-!
# Successful lookups at a cut in an atomic entry

Identify the transfer before restricting its changes to the taken
prefix. The final placements distinguish real state roots from the
fallback names used for unopened referents.
-/

@[expose] public section


namespace Kernel.DescribeProof.WaitingCuts

open StrandLocal

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {fn : SourceFn} {stmt : Tree}

theorem cut_reads (h : LandsAt w permits src env start received m) (covered : RunsCovered)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (plain : ∀ g, Ready m s g → g.point.caller = none)
    (caller : f.point.caller = none) (found : (R.source src).fn? f.point.fn = some fn)
    (stands : stmtAt fn.body f.point.pos = some stmt) (phase : f.point.phase = 0)
    (kind : stmt.stmt.prod = "atomic_stmt")
    {acts : List (Act (R.setting src))} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)}
    {held : SValuation → Prop} (row : InRow R src m prior s f [] acts st a held)
    (once : (namesAt stmt.stmt f.point.pos).Nodup)
    (q : Place) (near : Readable id f.readAct.1 [] q.root)
    (away : ∀ y ∈ namesAt stmt.stmt f.point.pos, q.root ≠ .binding f.readAct y) :
    ∀ value, a.store.get? q = some value → m.store.get? q = some value := by
  obtain ⟨places, st0, before, after, inputs, state, listed, taken, v, hv, _⟩ :=
    covered_cut h.static covered caller found stands phase kind row
  obtain ⟨e, edge, sub⟩ := transfer_edge h.reads caller found stands phase kind listed
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some found
  have silent := SourceGuards.guard_of_accepted h.accepts.contexts hf stands kind
  have changes := atomic_changes h.reads hf stands silent phase kind edge
  have left : before.Sublist e.acts :=
    (List.sublist_append_left before acts).trans ((List.sublist_append_left _ after).trans sub)
  have names : (before.filterMap installed).Sublist (namesAt stmt.stmt f.point.pos) := by
    rw [← changes.names]
    exact left.filterMap installed
  have wf := Formed.accepted_wellFormed R src h.accepts h.reads h.laws _ _ state
  have refs := referents_known R src h.accepts h.reads h.laws _ _ state
  have formed := transfers_formed R src h.accepts h.reads _ st0 _ listed
  rw [FormsProof.actsFormed_append, FormsProof.actsFormed_append, Bool.and_eq_true, Bool.and_eq_true] at formed
  have whole : Whole (R.reading src m prior s f) := by
    intro r own p at_
    rw [FormsProof.reading_place own] at at_
    cases at_
    rfl
  refine ((prefix_store taken h.laws wf formed.1.1 refs (fun act ha => changes.safe act (left.subset ha))
    (once.sublist names) q ?_ ⟨v, hv⟩).2 whole).1
  intro r hr p placed
  have outside : ∀ o, q.root ≠ .state o := by
    intro o eq
    rw [eq] at near
    cases near
  have member := names.subset hr
  have apart := away r member
  rcases places r with eq | ⟨_, o, eq⟩
  · rw [eq] at placed
    obtain ⟨b, hb, pair⟩ := List.mem_flatMap.mp member
    obtain ⟨⟨x, t⟩, _, rfl⟩ := List.mem_map.mp hb
    rcases List.mem_cons.mp pair with rfl | tail
    · rcases previous_opening h covered so plain placed with rfl | ⟨o, rfl⟩
      · exact apart
      · exact outside o
    · cases List.mem_singleton.mp tail
      rw [FormsProof.reading_place (FormsProof.binder_own _ _)] at placed
      cases placed
      exact apart
  · cases Option.some.inj (placed.symm.trans eq)
    exact outside o

end Kernel.DescribeProof.WaitingCuts
