module

public import Whitefoot.DescribeProof.Expressions.RowReads
public import Whitefoot.DescribeProof.Forms.BeginApart
public import Whitefoot.DescribeProof.Forms.FoundHandle
public import Whitefoot.OwnProofs.ExitOthers
public import Whitefoot.OwnProofs.ExitSeparate
public import Whitefoot.OwnProofs.RowSelection
public import Whitefoot.OwnProofs.StepSharesWaits
public import Whitefoot.OwnProofs.WaitingAbove
public import Whitefoot.OwnProofs.WholeRuns

/-!
# Reading the same handle after the wait (part L8, #2123)

Every other access of the row than a read writes one of the statement's
bindings. The reads avoid those roots, so the row itself and the subsequent
wait preserve the inputs to each handle walk.
-/

@[expose] public section


namespace Kernel.FormsProof

open StrandLocal

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
  {m m' : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
  {callers : List (Frame P)} {store : Store} {evs : List RowEvent} {o : ObjId}
  {hd : Atomic} {n : P}

private theorem begin_prefix (hfrom : R.run.StepFrom m s st m')
    (named : programPlacesNamed R.tc R.pr R.prog = true) (unheld : BeginsUnheld R.run m)
    (hp : st.pending = []) (hm : st.mode = .run) (hfr : st.frames = f :: callers)
    (hres : R.result m st f = .ok store evs (.atomicBegin o hd n))
    (ordinary : ∀ a ∈ RowEvent.accesses evs, a.place.root.isFrozen = false) :
    ∀ a ∈ RowEvent.accesses evs, a.kind = .read → Readable ActOrder.machine.home s [] a.place.root ∧
      ∀ w ∈ RowEvent.accesses evs, w.kind ≠ .read → a.place.root ≠ w.place.root := by
  have reach := hfrom.1
  have run := SharesKept.running_of hfrom hp hm hfr
  obtain ⟨fn, j, b, node, a, out, at'⟩ := SharesKept.at_of_outside reach run hres
  obtain ⟨x, p, guard, last⟩ : ∃ x p guard, node.evs.getLast? = some (.atomicBegin x p guard) := by
    have control := at'.control
    unfold controlMatches at control
    generalize nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs = pair at control
    obtain ⟨_, _⟩ := pair
    have control := (Bool.and_eq_true_iff.mp control).2
    split at control
    · exact ⟨_, _, _, by assumption⟩
    · cases control
  have only := StepShares.single_of at'.formed last rfl
  let d : RowDone C P Ty := SharesKept.contextOf reach hfrom.2.2.2.2.2.1 run hfr hres at'
  have only : d.node.evs = [.atomicBegin x p guard] := only
  have empty : st.reach.holding = [] := by
    have within := ((reached_strands reach.1 reach.2.2.1).2.2 st
      (List.mem_of_find?_eq_some hfrom.2.2.1)).within
    simp [Strand.reach, unheld s st f run store evs o hd n hres, within]
  have ready := ExitHistory.rootAligned_ready reach run.2.1 (List.mem_of_find?_eq_some hfrom.2.2.1)
  simp only [ExitHistory.Ready, hm] at ready
  have id : f.act.1 = s := (ready f (by rw [hfr]; exact List.mem_cons_self)).1.trans
    (ExitOthers.strand_id hfrom.2.2.1)
  intro access mem read
  have near := begin_readable d.toRowRun only mem read empty (ordinary _ mem)
  refine ⟨id ▸ (show Readable ActOrder.machine.home f.act.1 [] access.place.root from near), fun w there nonread same => ?_⟩
  obtain ⟨z, eq⟩ := SelectionKept.access_of d.toRowRun (show w ∈ RowEvent.accesses d.toRowRun.events from there)
  obtain ⟨⟨y, begun, dest, _⟩, _⟩ := RowShares.begin_write d.toRowContext.toInput only z (by rw [eq]; exact nonread)
  rw [eq] at dest
  exact begin_apart d named only begun mem read (same.trans (congrArg Place.root dest))

private theorem prefix_reads {r : StrandReach} {start row : Row P} {u t : Store}
    {events : List RowEvent} (path : RowPrefix r start u row t events)
    (reads : ∀ a ∈ RowEvent.accesses events, a.kind = .read) : ∀ e ∈ events, e.IsRead := by
  induction path with
  | entry => exact fun _ mem => by cases mem
  | @step before v prior a added next last path move ih =>
    rw [RowEvent.accesses_append, move.one_access] at reads
    intro e mem
    rcases List.mem_append.mp mem with old | new
    · exact ih (fun b hb => reads b (List.mem_append_left _ hb)) e old
    have read := reads a (List.mem_append_right _ List.mem_cons_self)
    cases move with
    | read _ _ _ =>
      rw [List.mem_singleton.mp new]
      exact read
    | consume eq _ _ _ | write eq _ _ | claim eq _ _ _ _ => rw [eq] at read; cases read

/-- The frame can repeat the walk to any handle of the statement at the guard test
given agreement since the end of the row on the strand's local roots. -/
theorem begin_replay {D : Type} [Code D SourcePt] {R : Realized D SourcePt Ty} {m m' : Machine SourcePt}
    {st : Strand SourcePt} {f : Frame SourcePt} {callers : List (Frame SourcePt)}
    {n : SourcePt} {r : StrandReach} {t : Store} {events : List RowEvent}
    {W : (KeyedPlace → Row SourcePt) → Row SourcePt} {p : KeyedPlace} {i : ObjId}
    (hfrom : R.run.StepFrom m s st m')
    (named : programPlacesNamed R.tc R.pr R.prog = true) (unheld : BeginsUnheld R.run m)
    (hp : st.pending = []) (hm : st.mode = .run) (hfr : st.frames = f :: callers)
    (hres : R.result m st f = .ok store evs (.atomicBegin o hd n))
    (ordinary : ∀ a ∈ RowEvent.accesses evs, a.place.root.isFrozen = false)
    (passes : Passes st.reach m.store W (.gives m.store events p))
    (defined : ({kind := .read, place := p.place} : Access).defined m.store st.reach.holding = true)
    (got : m.store.get? p.place = some (.owned (.handle i)))
    (inside : ∀ a ∈ RowEvent.accesses events ++ [{kind := .read, place := p.place}],
      a.kind = .read ∧ a ∈ RowEvent.accesses evs)
    (since : SameOn (Readable ActOrder.machine.home s []) store t) (redirect : r.redirect = st.reach.redirect) :
    (∀ e ∈ events, e.IsRead) ∧ Walks r t W (.gives t events p) ∧
      ({kind := .read, place := p.place} : Access).defined t r.holding = true ∧
      t.get? p.place = some (.owned (.handle i)) := by
  have apart := begin_prefix hfrom named unheld hp hm hfr hres ordinary
  let Z := fun root => Readable ActOrder.machine.home s [] root ∧ ∀ w ∈ RowEvent.accesses evs, w.kind ≠ .read → root ≠ w.place.root
  have row : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] =
      .ok store evs (.atomicBegin o hd n) := hres
  have kept : SameOn Z m.store store :=
    (ExitSeparate.row_apart (Z := Z) row fun a mem nonread h => h.2 a mem nonread rfl).1
  have later : SameOn Z store t :=
    ⟨fun root h => since.root root h.1, fun act name h => since.act act name h.1⟩
  refine ⟨prefix_reads (passes (fun _ => .outside "")) (fun a mem =>
    (inside a (List.mem_append_left _ mem)).1), ?_⟩
  refine handle_again (id := s) passes defined got (kept.trans later) redirect ?_ ?_ ?_
  · intro a mem
    obtain ⟨read, there⟩ := inside a (List.mem_append_left _ mem)
    have here := apart a there read
    exact ⟨read, here.1, here⟩
  · obtain ⟨read, there⟩ := inside _ (List.mem_append_right _ List.mem_cons_self)
    exact apart _ there read
  · obtain ⟨read, there⟩ := inside _ (List.mem_append_right _ List.mem_cons_self)
    exact (apart _ there read).1

end Kernel.FormsProof
