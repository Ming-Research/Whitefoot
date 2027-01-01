module

public import Whitefoot.DescribeProof.Returns.Serving
public import Whitefoot.DescribeProof.ReturnEntry
public import Whitefoot.DescribeProof.CalleeEnds.Lineage
public import Whitefoot.OwnProofs.StartStep

/-!
# The first activation of a started strand (part L8) [WAIT-3, CALL-6]

A started function takes owned values only, so its effect row is empty and
none of its clauses reads through a reference of its caller. Its activation
stands alone in its strand, at depth zero. With that it serves its start as the
activation of an ordinary call serves the call (`started_serving`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open CallProof CallWrites ClauseReads ReadyArrivalsProof

/-- The activation a started strand begins with, over no waiting frame. -/
def startedCall {C P Ty : Type} [Code C P] {R : SeqRun C P Ty} (t : StrandId) (fa : Nat) (b : Body Ty)
    (rising : Rising R (t, 0)) : Ongoing R where
  call := ⟨t, 0, (t, 0), fa⟩
  rising := rising
  body := b
  chosen := fun _ => False
  held := []
  below := []

theorem startedCall_at {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P} {t : StrandId}
    {y : Strand P} {f : Frame P} {fa : Nat} {b : Body Ty} {rising : Rising R (t, 0)} (reach : R.Reached m)
    (run : R.Running m t y f) (alone : y.frames = [f]) (act : f.act = (t, 0)) (node : R.nodeOf f.point = some (fa, 0))
    (body : R.prog[fa]? = some b) (row : b.row = []) : (startedCall t fa b rising).At m := by
  obtain ⟨_, live, found, pending, mode, _⟩ := id run
  have mem : y ∈ m.strands := List.mem_of_find?_eq_some found
  refine ⟨body, ⟨?_, ?_, ?_⟩, rfl, Ongoing.drops_empty found pending,
    ⟨y, [], f, found, alone, act, fun _ h => (by cases h), fun ⟨_, h, _⟩ => (by cases h),
      fun _ _ _ _ _ host => (by rw [mode] at host; cases host)⟩⟩
  · intro e he
    have he : e ∈ b.row := he
    rw [row] at he
    cases he
  · exact ⟨y, found, [], f, [], alone, rfl, fun _ h => (by cases h), fun _ h => (by cases h), act, 0, node⟩
  · intro x hx ne g hg same
    have same : g.act = (t, 0) := same
    have home := ExitHistory.frame_ids reach live hx g hg
    have id : y.id = t := ExitOthers.strand_id found
    have self := reach.2.2.1.home mem
    rw [same] at home
    rw [id] at self
    exact ne (home.symm.trans self)

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
  {env : Env} {start : EntryStart} {received : start.Formed}

theorem started_serving (pr : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {first launch : Machine SourcePt}
    {since : List (Machine SourcePt)} {s t : StrandId} {st y : Strand SourcePt} {g f : Frame SourcePt}
    {callers : List (Frame SourcePt)} {store : Store} {events : List RowEvent} {passed : List (String × Held)}
    {dest : Option Place} {next : SourcePt} {walk : Option (Owned → List ObjId)}
    (ex : Execution (R.started src start received) env (first :: launch :: since))
    (row : RanRow (R.started src start received) launch s st g callers store events
      (.start f.point passed dest next walk))
    (ready : Ready first t f) (found : first.strand? t = some y) (alone : y.frames = [f]) (act : f.act = (t, 0))
    (fresh : ¬ FrameStep.Allocated launch f.act) (bound : EntryRows.Bound first store f.act passed) :
    (∀ z ∈ passed, ∃ v, z.2 = .owned v) ∧
    ∃ fa b, ∃ rising : Rising (w.realized src env start received).run (t, 0),
      Serving w src env start received (startedCall t fa b rising) first (launch :: since) y f store passed
        ((w.realized src env start received).run.rootTy st.frames store) := by
  letI := R.bodyTypes src
  have older := (execution_tail ex).2
  have runs := pr.runsAt free (newest_reached older)
  obtain ⟨owned, run⟩ := runs.owned
  obtain ⟨live, _, look, _, pending, mode, rest, frames⟩ := row.ready
  obtain rfl := Option.some.inj (row.found.symm.trans look)
  have running : (w.realized src env start received).run.Running launch s st g :=
    Realized.run_running.mpr ⟨newest_reached older, live, row.found, pending, mode, rest, frames⟩
  obtain ⟨_, _, _, _, _, _, at'⟩ := SharesKept.at_of owned running row.ran
  let d : RowDone (Started SiteCode) SourcePt R.BodyTy := SharesKept.contextOf owned run running row.frames row.ran at'
  obtain ⟨fa, b, args⟩ := RowControl.start_args d (rfl : d.ctl = .start f.point passed dest next walk)
  have values := args.owned
  have none_ : ∀ {x : String} {v : Held} {ts : List Place} {Q : Prop}, (x, v) ∈ passed → v.targets = some ts → Q := by
    intro x v ts Q mem targets
    obtain ⟨u, eq⟩ := values _ mem
    have eq : v = .owned u := eq
    rw [eq] at targets
    cases targets
  have reach := pr.runsAt free (newest_reached ex)
  obtain ⟨alive, _, look', _, owes, runMode, tail⟩ := ready
  obtain rfl := Option.some.inj (found.symm.trans look')
  have firstRun : RunningFrame (R.started src start received) env first t y f :=
    ⟨newest_reached ex, alive, found, owes, runMode, tail⟩
  have runFirst : (w.realized src env start received).run.Running first t y f := Realized.run_running.mpr firstRun
  have lawful := reach.source.2.2.1.lawful
  refine ⟨values, fa, b, .of_lawful lawful (.inr rfl), ?_⟩
  have noRow := args.no_row
  have absent : ∀ x v, (Root.binding (t, 0) x, v) ∉ store.roots := by
    intro x v mem
    have none := bound.fresh x
    rw [act] at none
    unfold Store.root? at none
    have no := List.find?_eq_none.mp (Option.map_eq_none_iff.mp none) _ mem
    simp at no
    exact no rfl
  have root : ∀ x v, (x, v) ∈ passed → first.store.root? (.binding (t, 0) x) = some v := by
    intro x v mem
    rw [← act]
    exact bound.bindings.placed x v mem
  refine ⟨⟨startedCall_at reach.source runFirst alone act args.point args.body noRow, rfl, reach.source,
      ⟨y, f, .of_running runFirst, act⟩, fun mem => root _ _ mem, fun _ _ _ mem targets => none_ mem targets,
      fun mem targets => none_ mem targets⟩,
    ⟨?_, ?_, ?_, ⟨?_, fun _ _ mem => args.no_ref mem, fun _ _ mem => args.no_ref mem, fun _ _ mem => args.no_ref mem⟩,
      ?_, fun _ no => no.elim⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ mem targets => none_ mem targets, firstRun, act, args.point, ?_⟩
  · exact args.bindings absent
  · intro z hz r
    obtain ⟨v, eq⟩ := values z hz
    rw [eq]
    rfl
  · show rowsApartHeld _ b _ = true
    unfold rowsApartHeld
    rw [noRow]
    rfl
  · exact fun x ty mem => args.passes mem
  · -- Every argument is owned, so no entry binding holds a selector.
    intro q key
    obtain ⟨x, _, e, got, sel⟩ := key
    rcases bindArgs_roots _ _ _ _ (ov_root?_mem got) with old | ⟨y, w', mem, eq⟩
    · exact (absent _ _ old).elim
    · obtain ⟨v, owned⟩ := values _ mem
      have owned : w' = .owned v := owned
      rw [(Prod.mk.inj eq).2, owned] at sel
      exact (List.not_mem_nil sel).elim
  · show ∀ x l, (x :: l) <:+ launch :: since → ∀ z, Ready x t z → z.act ≠ (t, 0)
    intro x l sub z ready'
    rw [← act]
    exact first_of_fresh older (.inr fresh) x l sub z ready'

end Kernel.DescribeProof.Returns
