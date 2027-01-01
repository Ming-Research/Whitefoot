module

public import Whitefoot.DescribeProof.CalleeNames
public import Whitefoot.DescribeProof.ClauseReads.CallsKeep
public import Whitefoot.DescribeProof.Returns.TransferArguments

/-! # The actual interval of a returned self transfer -/

@[expose] public section

namespace Kernel.DescribeProof.Returns

open CallProof CallWrites ReadyArrivalsProof

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
  {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}

private theorem first_same {whole left right : List (Machine SourcePt)}
    {x y : Machine SourcePt} {f g : Frame SourcePt} {s : StrandId}
    (one : (x :: left) <:+ whole) (two : (y :: right) <:+ whole)
    (rx : Ready x s f) (ry : Ready y s g) (act : f.act = g.act)
    (first : ∀ u l, (u :: l) <:+ left → ∀ h, Ready u s h → h.act ≠ f.act)
    (second : ∀ u l, (u :: l) <:+ right → ∀ h, Ready u s h → h.act ≠ g.act) :
    x = y ∧ left = right := by
  rcases Nat.lt_trichotomy left.length right.length with lt | eq | gt
  · exact (second x left (List.suffix_of_suffix_length_le one ((List.suffix_cons _ _).trans two)
      (by simp only [List.length_cons]; omega)) f rx act).elim
  · have len : (x :: left).length = (y :: right).length := by simp [eq]
    exact List.cons.inj ((List.suffix_of_suffix_length_le one two (Nat.le_of_eq len)).eq_of_length len)
  · exact (first y right (List.suffix_of_suffix_length_le two ((List.suffix_cons _ _).trans one)
      (by simp only [List.length_cons]; omega)) g ry act.symm).elim

/-- Reconstruct the tracked call from the outgoing node. Only the replacement's
first ready frame is identified by freshness. The return may be several
transfers later, and its row needs no recorded successor. -/
theorem TransferReturn.handoff (pr : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (t : TransferReturn R src env start prior) :
    let c := t.calling
    ∃ fn body b since out evs,
      let W := replacing (w.realized src env start received) c.made c.s t.strand c.g t.callers fn body
      t.since = b :: since ∧ W.At c.made ∧
      Replacement w src env start received W (t.n :: t.later) c.made t.next c.earlier t.first
        (b :: since) t.strand c.g t.begun t.fresh t.fresh.act.2 t.store t.events t.passed t.rel ∧
      LastRow w src env start received W t.first b since t.n t.later t.under t.k out evs (.ret t.rs) ∧
      t.atEnd.store = out := by
  letI := R.bodyTypes src
  intro c
  let A := w.realized src env start received
  have ex := (soFar_before so t.returns.before).execution
  have runs := pr.runsAt free (newest_reached ex)
  have sub := t.segment.starts
  have reach := (runs.suffix ex ((List.suffix_cons _ _).trans sub)).source
  obtain ⟨_, step, _⟩ := t.installed
  have edge : A.run.Edge c.made (.strand c.s) t.next :=
    (runs.suffix ex sub).edge (Realized.run_at.mp reach.2.2.1) step
  obtain ⟨st, made⟩ := RootsLive.stepFrom_of (R := A) reach edge step
  obtain rfl : st = t.strand := Option.some.inj (made.2.2.1.symm.trans t.row.found)
  obtain ⟨live, y, found, _, pending, mode, _⟩ := t.row.ready
  obtain rfl : y = t.strand := Option.some.inj (found.symm.trans t.row.found)
  have run : RunningFrame A.code A.env c.made c.s t.strand c.g :=
    ⟨Realized.run_at.mp reach.2.2.1, live, found, pending, mode, _, t.row.frames⟩
  have res : A.run.result c.made t.strand c.g = .ok t.store t.events (.tail t.entry t.passed t.rel) := t.row.ran
  obtain ⟨fn, j, body, _, _, _, node⟩ := SharesKept.at_of reach (Realized.run_running.mpr run) res
  let W := replacing A c.made c.s t.strand c.g t.callers fn body
  have current : W.At c.made := replacing_at reach run t.row.frames node.point node.body
  obtain ⟨_, _, X, strands, sid, _, _, stack⟩ := made.tailControl pending mode t.row.frames res
  have seen := ReplaySteps.found (n := t.next) found sid strands
  have deep : FrameReach.Deep t.next c.s t.callers.length := by
    intro y lookup
    obtain rfl := Option.some.inj (lookup.symm.trans seen)
    rw [stack, List.length_cons]
    exact Nat.lt_succ_self _
  rcases current.follow made deep with same | ⟨k, lt, transfer, atV⟩
  · have act := (only_top (A := A) same seen stack).1
    have origin : c.g.act.1 = c.g.origin :=
      (FrameReach.struct_reaches run.1).org _ (List.mem_of_find?_eq_some found) c.g
        (by rw [t.row.frames]; exact List.mem_cons_self)
    have old := frame_allocated run.1 (List.mem_of_find?_eq_some found) (head_framed t.row.frames)
    change (c.g.origin, ((c.made.afterRow c.s t.store t.events).counts c.g.origin).acts) = c.g.act at act
    rw [Machine.afterRow_counts, ← origin] at act
    exact (BegunFrames.call_unnumbered (m := c.made) c.g.act.1 (by rw [act]; exact old)).elim
  have last : RunningFrame A.code A.env t.n c.s t.under t.k := by
    obtain ⟨ok, z, there, _, empty, going, frames⟩ := t.returns.ready
    obtain rfl : z = t.under := Option.some.inj (there.symm.trans t.returns.running)
    exact ⟨newest_reached ex, ok, there, empty, going, frames⟩
  obtain ⟨a, b, since, old, z, g, store, events, args, rel, P, rest⟩ :=
    replacement_of runs ex current lt made transfer atV t.segment last
  have act : g.act = t.fresh.act := P.act.trans (by rw [transfer.1]; exact t.act.symm)
  obtain ⟨rfl, hist⟩ := first_same P.within t.within (ClauseReads.ready_of_running P.first) t.ready act
    (P.unready (execution_suffix _ _ _ ex P.within)) t.unready
  obtain rfl : z = t.begun := Option.some.inj (P.first.2.2.1.symm.trans t.found)
  obtain rfl : g = t.fresh := (List.cons.inj (P.top.symm.trans t.frames)).1
  obtain rfl : old = c.g := (List.cons.inj (P.row.frames.symm.trans t.row.frames)).1
  have row := P.row.ran
  rw [t.point] at row
  have equal := row.symm.trans t.row.ran
  cases equal
  obtain ⟨out, evs, ran, ended⟩ := t.returns.row
  refine ⟨fn, body, b, since, out, evs, hist.symm, current, ?_, ⟨rest, last, t.level, ran, rfl⟩, ?_⟩
  · rw [show t.fresh.act.2 = k from congrArg Prod.snd P.act]
    exact P
  · rw [ended, Machine.afterRow_store]

section

variable {W : CallWrites.Ongoing (w.realized src env start received).run} {v a : Machine SourcePt}
  {whole earlier : List (Machine SourcePt)} {st z : Strand SourcePt}
  {old g : Frame SourcePt} {k : Nat} {store : Store} {events : List RowEvent}
  {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))}
  {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
  {σ : State (R.setting src)} {inputs values : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}

/-- A transfer's row passes its arguments to the source function the new
activation runs, which its continuation names. -/
theorem Replacement.passed (pr : DescribePremises w permits src env start received)
    (covered : RunsCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m earlier)
    (passes : RowPassesArguments R src env start m earlier)
    (P : Replacement w src env start received W whole m v earlier a prior st old z g k store events args rel)
    (at_ : ArgumentsAt R src m earlier W.call.strand old q before info after σ inputs a1 values)
    (described : R.Described src env start (m :: earlier))
    (given : ArgumentsGiven R src m W.call.strand old σ before info (R.reading src m earlier W.call.strand old) inputs
      store events (.tail g.point args rel) a1 values) :
    ∃ fn, g.point = entryOf fn ∧
      EntryRows.Passed R src m earlier W.call.strand old st store events (.tail g.point args rel) fn args σ before
        info inputs a1 values ∧
      ArgumentsPassed R src σ before info (R.reading src m earlier W.call.strand old) inputs store g.point args a1
        values := by
  have plain := Others.ready_plain (pr.runsAt free (newest_reached so.execution)) P.row.ready
  have five : (SPt.of old.point).phase ≠ 5 := by
    intro eq
    have eq : old.point.phase = 5 := by
      rw [SPt.of_plain plain] at eq
      exact eq
    have ran : execRow st.reach (Code.rowAt (R.code src) old.point old.act) m.store [] =
        .ok store events (.tail g.point args rel) := P.row.ran
    rw [InPlaceCalls.source_at_join plain eq] at ran
    obtain ⟨_, _, no⟩ := InPlaceCalls.sourceRow_joins eq ran
    cases no
  obtain ⟨declared, owed⟩ := InPlaceCalls.continuation_given pr.accepts pr.reads at_.into five
  have gives := passes described W.call.strand old st P.row.ready P.row.found σ before info inputs at_.state owed
    at_.traced store events _ g.point args P.row.ran (.inr (.inr ⟨rel, rfl⟩)) a1 values given
  have transfer := EntryRows.owed_transfer pr.reads owed at_.state
  obtain ⟨well, folds, someValue⟩ := transfer_covers covered R src pr.accepts pr.reads pr.laws pr.sound
    (post := []) (by rw [List.append_nil]; exact transfer) at_.state (traced_run at_.traced) at_.taken
  obtain ⟨entry, enters, names, _⟩ := EntryRows.owed_row pr.accepts pr.reads plain at_.state owed P.row.ran
    (args := args) rfl
  have same : entry = g.point := by
    rcases enters with ⟨_, _, no⟩ | ⟨_, _, _, no⟩ | ⟨_, eq⟩
    · cases no
    · cases no
    · cases eq
      rfl
  rw [same] at names
  obtain ⟨fn, mem, point, callee⟩ := CalleeNames.source_of_node pr P.node names
  exact ⟨fn, point, ⟨⟨P.row.ready, P.row.found, P.row.ran, .inr (.inr ⟨rel, by rw [point]⟩),
    .inl ⟨fn, mem, rfl, callee⟩, at_.state, at_.traced, owed, declared, given, well, folds, someValue⟩,
    mem, callee.symm⟩, gives⟩

end

end Kernel.DescribeProof.Returns
