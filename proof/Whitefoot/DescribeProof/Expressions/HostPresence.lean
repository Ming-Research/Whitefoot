module

public import Whitefoot.DescribeProof.Expressions.InstanceEnds
public import Whitefoot.DescribeProof.Forms.ArgumentUpdate
public import Whitefoot.RowActsStatements.HostArgumentBorrows

/-!
# Direct borrows in a completed instance call (#2154)

A supplied body retains its arguments. For a host, use the actual
argument cuts instead. After a move, compare the two stores at each
cut, before subsequent operands can change the borrowed location.
-/

@[expose] public section


namespace Kernel.DescribeProof.CallTaken

open FormsProof Arguments

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
  {names : List (String × String)} {fuel : Nat} {args : List (String × Tree)}
  {u initial store final : Store} {acc events : List RowEvent} {c : Control SourcePt}

/-- The actual prefix may already have taken the update target. In that
case the walk from the symbolic arrival still has it. -/
theorem host_operands_present (borrows : HostArgumentBorrowsPresent)
    (H : Known w permits src env start received m prior)
    (described : R.Described src env start (m :: prior))
    {ts : List Tree} {k : List Held → Row SourcePt}
    (site : HostArgumentSite R src m s f strand names fuel ts k u acc)
    (stores : initial = u ∨ ∃ q, DescribeProof.Took q acc ∧ SameOff q initial u) (E : Prop) :
    OperandsPresent (rowWalking H.runs H.tries site.ready site.found (H.straight site.ready site.found)
      H.writes E) (R.params src) (R.source src) names fuel ts initial := by
  have present : PrefixBorrows strand.reach (R.params src) (R.source src) f.readAct names fuel ts k u acc :=
    borrows R w permits src env start received H.base H.free m prior H.so described
      s f strand names fuel ts k u acc site
  have replay : PrefixBorrows strand.reach (R.params src) (R.source src) f.readAct names fuel ts k initial acc := by
    rcases stores with rfl | ⟨q, took, off⟩
    · exact present
    · obtain ⟨_, _, _, ran, _⟩ := site.success
      exact present.success site.path (takes_apart H.runs H.tries site.ready site.found q) took off ran
  refine prefix_present replay (OperandsPresent (rowWalking H.runs H.tries site.ready site.found
    (H.straight site.ready site.found) H.writes E) (R.params src) (R.source src) names fuel) ?_ ?_
  · intro t
    rw [OperandsPresent]
    trivial
  · intro a rest t borrow later
    rw [OperandsPresent]
    exact ⟨borrow, later⟩

/-- Use the successful row itself to choose the source of presence.
For a supplied call the continuation keeps at least the bindings of
these arguments, possibly preceded by an update target. -/
theorem instance_present (borrows : HostArgumentBorrowsPresent)
    (H : Known w permits src env start received m prior)
    (described : R.Described src env start (m :: prior))
    (ready : Ready m s f) (found : m.strand? s = some strand)
    (source : ∃ fn tree, (R.source src).fn? f.point.fn = some fn ∧
      statementRead (R.params src) (R.source src) fn f.point = some (tree, names, fuel) ∧
      ArgumentPhase R src fn f.point tree m.store (args.map (·.2)) u acc)
    {fin : List (String × Held) → Row SourcePt}
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (withArgs (R.params src) (R.source src) f.readAct names fuel args fin) u acc)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c)
    (stores : initial = u ∨ ∃ q, DescribeProof.Took q acc ∧ SameOff q initial u)
    (replay : execRow strand.reach (withArgs (R.params src) (R.source src) f.readAct names fuel args fin)
      initial acc = .ok final events c)
    (kept : ∀ p, store.borrowedThere p = true → final.borrowedThere p = true)
    (rest : ∀ xs t records, execRow strand.reach (fin xs) t records = .ok final events c →
      t = final ∧ (HostArgumentControl c ∨ ∃ entry bindings dests next,
        c = .call entry bindings dests next ∧ ∀ x ∈ xs, x ∈ bindings)) (E : Prop) :
    OperandsPresent (rowWalking H.runs H.tries ready found (H.straight ready found) H.writes E)
      (R.params src) (R.source src) names fuel (args.map (·.2)) initial := by
  by_cases host : HostArgumentControl c
  · exact host_operands_present borrows H described
      (k := fun hs => fin ((args.map Prod.fst).zip hs))
      ⟨ready, found, source, path, store, events, c, ran, host⟩ stores E
  refine arguments_present (fun walk => walk) args replay ?_
  intro xs t records done x p keys mem
  obtain ⟨eq, ctl⟩ := rest xs t records done
  obtain ⟨entry, bindings, dests, next, rfl, passed⟩ := ctl.resolve_left host
  rw [eq]
  apply kept
  obtain ⟨live, st', found', _, owes, mode, callers, frames⟩ := ready
  obtain rfl := Option.some.inj (found'.symm.trans found)
  obtain ⟨reach, history⟩ := H.runs.owned
  exact call_targets (A := (w.realized src env start received).run) reach history
    (Realized.run_running.mpr ⟨H.reach, live, found, owes, mode, callers, frames⟩) ran x p keys (passed _ mem)

/-- Apply the same test to the whole argument list or just the suffix
after an update. Only the supplied entry retains all the bindings. -/
theorem target_rest {t : CallTarget} {xs : List (String × Held)}
    (given : TargetPassed t xs c) :
    HostArgumentControl c ∨ ∃ entry bindings dests next,
      c = .call entry bindings dests next ∧ ∀ x ∈ xs, x ∈ bindings := by
  cases given.2 with
  | supplied => exact .inr ⟨_, _, _, _, rfl, fun _ h => List.mem_append_left _ h⟩
  | host => exact .inl trivial
  | ends => exact .inl trivial

end Kernel.DescribeProof.CallTaken
