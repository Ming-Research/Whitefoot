import Fixtures.ExchangeRuns
import Fixtures.MembersRealize
import Fixtures.OwnershipStuckRows

/-!
# A row that exchanges two places stands at its node's exchange [OP-11]

`ExchangesAtTheirEvents` is read at the machine each code reaches before its
exchange. The exchanges of `ExchangeRuns.lean` meet it, through bindings,
references and subscripts. The row of `othersInstead` exchanges two bindings at
a node with no exchange, whose events make the same accesses and give the same
values in this run: `RowsAttemptTheirNode` accepts it, and OP-11 judges nothing
there. `exchange_event_not_implied` checks this in the kernel with every premise
about runs that `Tests` decides, so `ExchangesAtTheirEvents` does not follow from
them and is a field of its own of `OwnershipPremises`. The code has no complete
`Reader`, and `views`, `keys` and `borrows` are not checked of it: it is no
counterexample to all of `DescribePremises`.
-/

namespace ExchangeEvents

open Kernel OwnFixture OwnCounter OwnStuck

/-- At the node `pt`, whose exchange is the last to make accesses: whether the
row attempts its node's accesses, and whether its last four are those of an
exchange among the node's events. The subscripts have the values the run gave
them. -/
def stands (L : Lowered) (pt : Pt) : Option (Bool × Bool) := do
  let (_, f, result) ← stepAt L pt
  let .ok _ es _ := result | none
  let (m, vals) ← arrival L pt
  let (c, a, node) ← nodeAt? cells L.prog L.pr pt.1 pt.2
  return (attemptsAt L m (valOf vals),
    exchangeNext (keyWidths (valOf vals f.act)) c ((RowEvent.accesses es).length - 4) 0 0 a node.evs)

/-- Two numbers, and a node whose events are `evs` and whose row is an
exchange of the two. -/
def numbers (evs : List (Ev T)) : Lowered :=
  { prog := [{
      results := ["Status"],
      locals := [("x", "u64", .own), ("y", "u64", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (u 1))), .init "y" (.leaf (lit (u 2)))] [1],
        nd evs [2],
        nd [.scopeExit [["x", "y"]]] [3],
        nd [retStatus 0] []] }],
    patch := [((0, 1), fun _ =>
      .exchange (Place.binding ([], 0) "x") (Place.binding ([], 0) "y") (.finish (.goto (0, 2))))] }

/-- A read of `x`, then `y` put in `x`, then the value `x` had put in `y`. -/
def othersInstead : Lowered :=
  numbers [.read (B "x"), .init "x" (.leaf (.use (B "y") .bare)), .init "y" (.leaf (lit (u 1)))]

#eval expectEq "each exchange at its event"
  (ExchangeRuns.legal.filterMap fun (name, L, pt, _) =>
    if stands L pt == some (true, true) then none else some name) []

#eval expectEq "an exchange's row at an exchange, and at other events with its accesses"
  ([numbers [.swap (B "x") (B "y")], othersInstead].map (stands · (0, 1)))
  [some (true, true), some (true, false)]

/-! ## The event does not follow from the other premises about runs -/

open Probe.InOrderRuns (Tests)
open Probe.MembersRealize (placeable releasesAt releasesAt_get)

def othersStates : Probe.MembersRealize.States :=
  lit% othersInstead.prog.zipIdx.map fun (b, i) => (i, (analyzeBody cells (othersInstead.pr i) b).pass.ins)

/-- `othersInstead` with the analysis's states listed for the kernel. -/
def othersListed : Lowered := { othersInstead with ins := othersStates }

def othersRun : Realized Lowered Pt T :=
  ⟨othersListed, {}, cells, othersListed.pr, othersListed.prog, { node := fun p => some p }, fun _ _ => Sym.own⟩

theorem others_row (act : ActId) : othersListed.rowAt (0, 1) act =
    Row.exchange (Place.binding ([], 0) "x") (Place.binding ([], 0) "y") (.finish (.goto (0, 2))) := rfl

theorem others_plain {pt : Pt} (other : pt ≠ (0, 1)) (act : ActId) :
    othersListed.rowAt pt act = nodeRow othersListed pt.1 pt.2 act := by
  have none_ : othersListed.patch.find? (·.1 == pt) = none := by
    refine List.find?_eq_none.mpr fun x mem same => other ?_
    have only := List.mem_singleton.mp mem
    have key : x.1 = (0, 1) := congrArg Prod.fst only
    exact (eq_of_beq same).symm.trans key
  unfold Lowered.rowAt
  rw [none_]

theorem others_tests : Tests othersRun Sym.own othersListed.insOf placeable 60 where
  valuation := rfl
  static := by decide +kernel
  entry := rfl
  received := .empty rfl (fun _ => rfl) (by decide +kernel) (by decide +kernel)
  cells := cells_lawful
  rebound := by decide +kernel
  states := insOf_eq othersListed (by decide +kernel)
  tested := by decide +kernel
  separate := fun _ _ _ _ => rfl
  answers := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ yes
    change false = true at yes
    cases yes
  walks := by
    intro st f s store evs ctl rel fn j b node a ran carries at_ body atNode state known _ k q w here
    have point : f.point = (fn, j) := Option.some.inj at_
    have input : ((othersListed.insOf fn b)[j]?).bind id = some a := by
      rw [insOf_eq othersListed (by decide +kernel) fn b body]
      have body' : othersListed.prog[fn]? = some b := body
      simpa [Realized.stateAt, Realized.analysis, othersRun, body'] using state
    have ran : execRow st.reach (othersListed.rowAt f.point f.act) s [] = .ok store evs ctl := ran
    rw [point] at ran
    have finishes : RowFinishes (Probe.MembersRealize.ExitsWith (releasesAt f.act
        (nodeReleases (ctxAt cells (othersListed.pr fn) b j) a node.evs).1)) (othersListed.rowAt (fn, j) f.act) := by
      by_cases patched : ((fn, j) : Pt) = (0, 1)
      · rw [patched, others_row]
        exact .read _ _ fun _ => .read _ _ fun _ =>
          .write _ _ _ (.write _ _ _ (.finish _ (Probe.MembersRealize.exits_none rfl)))
      · rw [others_plain patched]
        exact Probe.MembersRealize.exits_nodeRow othersListed f.act body atNode input
    have same := own_execRow_finishes st.reach finishes ran rel carries
    subst same
    exact releasesAt_get known here
  constants := by decide +kernel
  named := by decide +kernel
  readOnly := by decide +kernel
  results := by decide +kernel
  inputs := by decide +kernel
  owners := by decide +kernel
  waits := ⟨fun _ => false, by decide +kernel⟩
  literals := by decide +kernel

/-- Whether the root strand is about to run the row that exchanges. -/
def atExchange (m : Machine Pt) : Bool :=
  m.ended.isNone && (m.strand? []).any fun st =>
    st.pending.isEmpty && (match st.mode with | .run => true | _ => false) &&
      st.frames.head?.any fun f => f.point == (0, 1)

theorem others_reach :
    (Kernel.stepAt othersListed {} (Machine.start othersListed) (.strand [])).any atExchange = true := by
  decide +kernel

theorem others_no_event :
    (nodeAt? cells othersListed.prog othersListed.pr 0 1).any (fun (c, a, node) =>
      !exchangeNext (keyWidths Sym.own) c 0 0 0 a node.evs) = true := by
  decide +kernel

theorem others_misaligned : ¬ ExchangesAtTheirEvents othersRun := by
  intro aligned
  obtain ⟨m, goes, at_⟩ := (Option.any_eq_true _ _).mp others_reach
  obtain ⟨live, at_⟩ := Bool.and_eq_true_iff.mp at_
  obtain ⟨st, found, at_⟩ := (Option.any_eq_true _ _).mp at_
  obtain ⟨ready, at_⟩ := Bool.and_eq_true_iff.mp at_
  obtain ⟨pending, mode⟩ := Bool.and_eq_true_iff.mp ready
  obtain ⟨f, first, point⟩ := (Option.any_eq_true _ _).mp at_
  have mode : st.mode = .run := by
    revert mode
    cases st.mode <;> intro mode <;> first | rfl | cases mode
  have point : f.point = (0, 1) := eq_of_beq point
  obtain ⟨rest, frames⟩ : ∃ rest, st.frames = f :: rest := List.head?_eq_some_iff.mp first
  obtain ⟨⟨c, a, node⟩, atNode, no⟩ := (Option.any_eq_true _ _).mp others_no_event
  have row : Code.rowAt othersListed f.point f.act =
      Row.exchange (Place.binding ([], 0) "x") (Place.binding ([], 0) "y") (.finish (.goto (0, 2))) := by
    rw [point]
    exact others_row f.act
  have run : RunningFrame othersListed {} m [] st f :=
    ⟨(Reaches.refl _).tail goes, Option.isNone_iff_eq_none.mp live, found, List.isEmpty_iff.mp pending, mode,
      rest, frames⟩
  have reached : RowPrefix st.reach (Code.rowAt othersListed f.point f.act) m.store
      (Row.exchange (Place.binding ([], 0) "x") (Place.binding ([], 0) "y") (.finish (.goto (0, 2)))) m.store [] := by
    rw [row]
    exact .entry
  have yes : exchangeNext (keyWidths Sym.own) c 0 0 0 a node.evs = true :=
    aligned m [] st f 0 1 c a node run (congrArg some point) atNode _ _ _ _ _ reached
  simp only [yes, Bool.not_true, Bool.false_eq_true] at no

/-- An execution that meets the realization relation and the premises about
runs beside it, `RowsAttemptTheirNode` among them, makes an exchange at a node
that lists none. -/
theorem exchange_event_not_implied :
    RealizesProgram othersRun.code othersRun.env othersRun.tc othersRun.pr othersRun.prog othersRun.nodeOf
        othersRun.val ∧
      ProvesHolds othersRun.code othersRun.env othersRun.tc othersRun.pr othersRun.nodeOf othersRun.val ∧
      RowsAttemptTheirNode othersRun ∧ HeadersMatchTheirStatements othersRun ∧ RowsKeepHandles othersRun ∧
      HostValuesHoldNoHandle othersRun ∧ ExitsWalkTheirType othersRun ∧ StartsWalkTheirType othersRun ∧
      EdgeInputs othersRun ∧ ReturnedCopiesOwnNothing othersRun ∧ StateContentsFit othersRun ∧
      RowsKeepHandleTypes othersRun ∧ OwnershipStopsIn othersRun.code othersRun.env NoneTaken ∧
      ¬ ExchangesAtTheirEvents othersRun :=
  ⟨others_tests.realizes, others_tests.answers, others_tests.attempts, others_tests.headers, others_tests.handles,
    others_tests.quietHost, others_tests.exits, others_tests.starts, others_tests.edges, others_tests.copies,
    others_tests.contents, others_tests.types, others_tests.stops, others_misaligned⟩

end ExchangeEvents
