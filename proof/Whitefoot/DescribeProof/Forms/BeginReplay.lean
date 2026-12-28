import Whitefoot.DescribeProof.Expressions.RowReads
import Whitefoot.DescribeProof.Forms.BeginApart
import Whitefoot.DescribeProof.Forms.FoundHandle
import Whitefoot.OwnProofs.ExitOthers
import Whitefoot.OwnProofs.ExitSeparate
import Whitefoot.OwnProofs.RowSelection
import Whitefoot.OwnProofs.StepSharesWaits
import Whitefoot.OwnProofs.WaitingAbove

/-!
# Reading the same handle after the wait (part L8, #2123)

Identify the realized binder by the last write in the actual log.
All earlier reads avoid it, so the row itself and the subsequent
wait preserve the inputs to the handle walk.
-/

namespace Kernel.FormsProof

open StrandLocal

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
  {m m' : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
  {callers : List (Frame P)} {store : Store} {evs : List RowEvent} {o : ObjId}
  {hd : Atomic} {n : P} {y : String}

private theorem begin_prefix (hfrom : R.StepFrom m s st m')
    (named : programPlacesNamed R.tc R.pr R.prog = true) (unheld : BeginsUnheld R m)
    (hp : st.pending = []) (hm : st.mode = .run) (hfr : st.frames = f :: callers)
    (hres : R.result m st f = .ok store evs (.atomicBegin o hd n))
    {before : List Access} (events : RowEvent.accesses evs =
      before ++ [{kind := .write, place := Place.binding f.act y}]) :
    ∀ a ∈ before, a.kind = .read ∧ Readable s [] a.place.root ∧ a.place.root ≠ .binding f.act y := by
  have reach := hfrom.1
  have run := SharesKept.running_of hfrom hp hm hfr
  obtain ⟨fn, j, b, node, a, out, at'⟩ := SharesKept.at_of reach run hres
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
  have kind := SharesKept.ordinary_of reach at' fun callee i eq => by rw [last] at eq; cases eq
  let d : RowDone C P Ty := SharesKept.contextOf reach hfrom.2.2.2.2.2.1 run hfr hres at' kind
  have only : d.node.evs = [.atomicBegin x p guard] := only
  have written : ({kind := .write, place := Place.binding f.act y} : Access) ∈ RowEvent.accesses evs :=
    by rw [events]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨z, eq⟩ := SelectionKept.access_of d.toRowRun written
  have hit := (RowShares.begin_write d.toRowContext only z (by rw [eq]; intro h; cases h)).1
  rw [eq] at hit
  have yx : y = x := (Root.binding.inj (congrArg Place.root hit)).2
  subst y
  have empty : st.reach.holding = [] := by
    have within := ((reached_strands reach.1 reach.2.2.1).2.2 st
      (List.mem_of_find?_eq_some hfrom.2.2.1)).within
    simp [Strand.reach, unheld s st f run store evs o hd n hres, within]
  have ready := ExitHistory.rootAligned_ready reach run.2.1 (List.mem_of_find?_eq_some hfrom.2.2.1)
  simp only [ExitHistory.Ready, hm] at ready
  have id : f.act.1 = s := (ready f (by rw [hfr]; exact List.mem_cons_self)).1.trans
    (ExitOthers.strand_id hfrom.2.2.1)
  intro access mem
  obtain ⟨read, near⟩ := begin_readable d.toRowRun only events mem empty
  exact ⟨read, id ▸ (show Readable f.act.1 [] access.place.root from near), begin_apart d named only events mem⟩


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

/-- The frame can repeat the original handle walk at the guard test
given agreement since the end of the row on the strand's local roots. -/
theorem begin_replay {D : Type} [Code D SourcePt] {R : Realized D SourcePt Ty} {m m' : Machine SourcePt}
    {st : Strand SourcePt} {f : Frame SourcePt} {callers : List (Frame SourcePt)}
    {n : SourcePt} {r : StrandReach} {u t : Store} {events : List RowEvent}
    {W : (Place → Row SourcePt) → Row SourcePt} {p : Place}
    (hfrom : R.StepFrom m s st m')
    (named : programPlacesNamed R.tc R.pr R.prog = true) (unheld : BeginsUnheld R m)
    (hp : st.pending = []) (hm : st.mode = .run) (hfr : st.frames = f :: callers)
    (hres : R.result m st f = .ok store evs (.atomicBegin o hd n))
    (passes : Passes st.reach m.store W (.gives u events p))
    (defined : ({kind := .read, place := p} : Access).defined u st.reach.holding = true)
    (got : u.get? p = some (.owned (.handle o)))
    (log : evs = events ++ [.access {kind := .read, place := p} none] ++
      RowEvent.ofWrite {kind := .write, place := Place.binding f.act y}
        (Place.binding f.act y) (.ref ⟨.state o, []⟩))
    (since : SameOn (Readable s []) store t) (redirect : r.redirect = st.reach.redirect) :
    (∀ e ∈ events, e.IsRead) ∧ Walks r t W (.gives t events p) ∧ t.placeExists p = true ∧ t.get? p = some (.owned (.handle o)) := by
  have split : RowEvent.accesses evs =
      (RowEvent.accesses events ++ [{kind := .read, place := p}]) ++
        [{kind := .write, place := Place.binding f.act y}] := by
    rw [log, RowEvent.accesses_append, RowEvent.accesses_append]
    rfl
  have reads := begin_prefix hfrom named unheld hp hm hfr hres split
  let Z := fun root => Readable s [] root ∧ root ≠ Root.binding f.act y
  have row : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] =
      .ok store evs (.atomicBegin o hd n) := hres
  have kept : SameOn Z m.store store := by
    refine (ExitSeparate.row_apart (Z := Z) row ?_).1
    intro a mem nonread
    rw [split] at mem
    rcases List.mem_append.mp mem with early | last
    · exact absurd (reads a early).1 nonread
    · obtain rfl := List.mem_singleton.mp last
      exact fun h => h.2 rfl
  have later : SameOn Z store t :=
    ⟨fun root h => since.root root h.1, fun act name h => since.act act name h.1⟩
  refine ⟨prefix_reads (passes (fun _ => .outside "")) (fun a mem =>
    (reads a (List.mem_append_left _ mem)).1), ?_⟩
  refine handle_again (id := s) passes defined got (kept.trans later) redirect ?_ ?_
  · intro a mem
    obtain ⟨read, near, apart⟩ := reads a (List.mem_append_left _ mem)
    exact ⟨read, near, near, apart⟩
  · exact (reads _ (List.mem_append_right _ List.mem_cons_self)).2

end Kernel.FormsProof
