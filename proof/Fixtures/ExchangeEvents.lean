import Fixtures.ExchangeRuns
import Fixtures.OwnershipStuckRows

/-!
# A row that exchanges two places stands at its node's exchange [OP-11]

`ExchangesAtTheirEvents` is read at the machine each code reaches before its
exchange. The exchanges of `ExchangeRuns.lean` meet it, through bindings,
references and subscripts. The row of `othersInstead` exchanges two bindings at
a node with no exchange, whose events make the same accesses and give the same
values in this run: `RowsAttemptTheirNode` accepts it, and OP-11 judges nothing
there.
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

end ExchangeEvents
