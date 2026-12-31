module

public import Whitefoot.ConcurrencyProof.MemberPlaceFrame
public import Whitefoot.DescribeProof.CallerRecords
public import Whitefoot.DescribeProof.Expressions.HolderReads
public import Whitefoot.OperandsFollow
public import Whitefoot.OwnProofs.EventBorrows
public import Whitefoot.RowActsStatements.ArgumentBorrows
public import Whitefoot.RowActsStatements.HostArgumentBorrows

/-!
# The places a row's direct borrows name exist under a held value (#2231)

A direct borrow among a call's or an update's arguments is its node's argument
at the same position from the last (`BorrowsFollowTheirNode`), so its place is
there in the store in which the row formed it and holds an owned value
(`EventCut.follows_present`), so its root holds one too (`Store.borrowedThere`). The
proof reads the row only up to that borrow. The rest may stop at a later argument or
complete, so one proof serves `ArgumentBorrowsPresent` and
`HostArgumentBorrowsPresent`. A borrow that the first row of a part move holds
is one the node forms there, so its place is in the store of the write too
(`EventCut.held_present`).
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed} {w : Witness R}
  {permits : HostPermits} {m : Machine SourcePt} {f : Frame SourcePt} {strand : Strand SourcePt} {s : StrandId}

/-- A place that exists and holds an owned value is one a reference can be
formed to. -/
private theorem borrowed_of_owned {s : Store} {p : Place}
    (h : s.placeExists p = true ∧ ∃ v, s.get? p = some (.owned v)) : s.borrowedThere p = true := by
  obtain ⟨here, v, held⟩ := h
  exact (PlaceFrame.borrowed_iff s p).mpr ⟨here, fun _ => by simp [Store.ownsValue, held]⟩

/-- Each direct borrow a row has evaluated among its arguments has its place in
the store it leaves, under a root that holds an owned value. -/
theorem prefix_borrows (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) (found : m.strand? s = some strand) {names : List (String × String)} {fuel : Nat}
    {args : List Tree} {k : List Held → Row SourcePt} {u : Store} {acc : List RowEvent}
    (source : ∃ fn tree, (R.source src).fn? f.point.fn = some fn ∧
      statementRead (R.params src) (R.source src) fn f.point = some (tree, names, fuel) ∧
      ArgumentPhase R src fn f.point tree m.store args u acc)
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (withAtoms (R.params src) (R.source src) f.readAct names fuel args k) u acc) :
    PrefixBorrows strand.reach (R.params src) (R.source src) f.readAct names fuel args k u acc := by
  intro x rest fin t evs cut direct after more p keys walk
  have runs := h.runsAt free reach
  obtain ⟨good, run⟩ := row_runs runs ready found
  obtain ⟨fn, j, b, node, input, point, body, atNode, state⟩ := RowPart.node_of good run
  have next := (ArgumentCut.next cut walk).prefix path
  let d := RowPart.ofPrefix good (h.tries free).attempts run point body atNode state next
  exact borrowed_of_owned (EventCut.follows_present d (h.tries free).headers h.ownership.named h.ownership.states
    (((h.ownership.borrows free).own m s strand f fn j _ input node (Realized.run_running.mp run) (Others.read_ready runs.toLandsAt ready) point
      d.nodeAtRow).1 names fuel args k u acc source path x rest fin t evs cut direct after more p keys walk))

/-- Each direct borrow the first row of a part move writes to the binding that
holds it has its place in the store of that write, under a root that holds an
owned value. -/
theorem held_borrows (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    {names : List (String × String)} {fuel : Nat} {held : List (String × Tree)} {next : Row SourcePt}
    (site : HeldSite R src m s f strand names fuel held next) :
    HeldPrefixBorrows strand.reach (R.params src) (R.source src) f.readAct names fuel f.point.pos
      (Code.rowAt (R.code src) f.point f.act) m.store held next := by
  intro before x a rest p keys u acc split direct cut
  have runs := h.runsAt free reach
  obtain ⟨good, run⟩ := row_runs runs site.ready site.found
  obtain ⟨fn, j, b, node, input, point, body, atNode, state⟩ := RowPart.node_of good run
  let d := RowPart.ofPrefix good (h.tries free).attempts run point body atNode state cut
  exact borrowed_of_owned (EventCut.held_present d (h.tries free).headers h.ownership.named h.ownership.states
    (((h.ownership.borrows free).own m s strand f fn j _ input node (Realized.run_running.mp run) (Others.read_ready runs.toLandsAt site.ready) point
      d.nodeAtRow).2 names fuel held next site.source site.path before x a rest p keys u acc split direct cut))

end Kernel.FormsProof

namespace Kernel

open DescribeProof

theorem argumentBorrowsPresent : ArgumentBorrowsPresent := by
  intro R w permits src env start received h free m prior so _
  have reach := newest_reached so.execution
  exact ⟨fun _ _ _ _ _ _ _ _ _ site =>
      FormsProof.prefix_borrows h free reach site.ready site.found site.source site.path,
    fun _ _ _ _ _ _ _ site => FormsProof.held_borrows h free reach site⟩

theorem hostArgumentBorrowsPresent : HostArgumentBorrowsPresent := by
  intro R w permits src env start received h free m prior so _ _ _ _ _ _ _ _ _ _ site
  exact FormsProof.prefix_borrows h free (newest_reached so.execution) site.ready site.found site.source site.path

end Kernel
