import Fixtures.OwnershipHostTesting
import Fixtures.PartialRowsTesting
import Fixtures.UnreachedReads

/-!
# A borrow the comparison of rows does not see (#2231)

A direct borrow with no subscript to read makes no access. The rows below
borrow an element of `c`, whose value the node before has moved out, while the
node of the ownership body borrows `out`. The host writes through no parameter,
so its control does not name the reference, and `callArgsMatch` forms the
arguments from the body. Every step realizes its node. Where a later operand
stops the row instead, `attemptRealizes` holds at every cut. A body that names
the borrow the row makes is refused.

So neither `RealizesProgram` nor `RowsAttemptTheirNode` says that an operand of
a body is the one the source writes at that position. `BorrowsFollowTheirNode`
says it, and `Fixtures/OperandsFollow.lean` compares bodies with rows by it.
-/

namespace CallOperandGap

open Kernel OwnFixture OwnHost OwnStopsTesting PartialRowsTesting

/-- `f(a: &c[0_u64], b: 0_u64)`, as the source writes its operands. -/
def written : Option (Source × List Tree) := do
  let (src, _, s, _) ← UnreachedReads.reading false "f(a: &c[0_u64], b: 0_u64);"
  let call ← s.stmt.own.find? (·.prod == "call")
  return (src, (callArgs call.kids).map (·.2))

/-- The host function, which writes through no parameter. -/
def target : CallTarget :=
  { name := "f", copy := true, waits := true, kind := .host "f" [] false, params := [("a", .ref), ("b", .owned)] }

/-- The row of the call, by the construct table's own `targetRow`. -/
def callRow : Row Pt :=
  match written with
  | some (src, args) =>
    targetRow (fun _ _ => (0, 4)) Fixture.params src ([], 0) [("c", "c")] 60 target args (at0 "got") (some (0, 4))
  | none => .outside "no source"

/-- The first operand alone, then `next`. -/
def firstOperand (next : Held → Row Pt) : Row Pt :=
  match written with
  | some (src, a :: _) => withAtom Fixture.params src ([], 0) [("c", "c")] 60 a next
  | _ => .outside "no source"

/-- An operand after the borrow that stops the row. -/
def stopRow : Row Pt := firstOperand fun _ => .outside RowActsInstances.Subscripts.past

/-- `c` is initialized and moved to `kept`; then the call, whose first operand
is `operand` in the body. -/
def program (operand : RPlace T) : Lowered :=
  { prog := [
      { results := ["Status"],
        locals := [("out", "u64", .own), ("c", "Slots<u64>", .own), ("kept", "Slots<u64>", .own), ("got", "u64", .own)],
        nodes := [
          nd [.init "out" (.leaf (lit (u 0)))] [1],
          nd [.init "c" (.leaf (lit (storage 2 2 0 [some (u 1), some (u 2)])))] [2],
          nd [.init "kept" (.leaf (mv (B "c")))] [3],
          nd [.call 1 [.ref operand, .own (lit (u 0))] [] ["got"] false] [4],
          nd [.scopeExit [["out", "c", "kept", "got"]]] [5],
          nd [retStatus 0] []] },
      { params := [("a", "u64", .ref), ("b", "u64", .own)], results := ["u64"], host := some ⟨"f", true⟩ }],
    patch := [((0, 3), fun _ => callRow)] }

/-- The body borrows `out`. -/
def other : Lowered := program (B "out")

/-- The body borrows what the row does. -/
def same : Lowered := program (at_ "c" [.index "Slots<u64>" (0 : Nat)])

/-- The store the call's row starts in, and that row's site. -/
def site (L : Lowered) : Option Site := (sitesOf L).find? (·.frame.point == (0, 3))

/-- The place the borrow gives, and whether it exists when the borrow is made. -/
def borrowed : Option (Place × Bool) := do
  let x ← site other
  let .ok s [] (.endExecution _ _ (.ref p _)) :=
    execRow x.strand.reach (firstOperand fun h => .finish (.endExecution "" [] h)) x.machine.store [] | none
  return (p, s.placeExists p)

/-- Whether `attemptRealizes` holds at every cut of the row a later operand
stops, the stop being an operation's. -/
def attempted (L : Lowered) : Option Bool := do
  let x ← site L
  let .stuck why := execRow x.strand.reach stopRow x.machine.store [] | none
  guard (stuckOwner why == some .operations)
  return (x.cutsOf stopRow).all (x.attempts stopRow)

-- The place does not exist, `c` having been moved.
#guard borrowed == some ((at0 "c").below (Layout.slotPath 0), false)
-- The body that borrows `out` is accepted, and every step realizes its node.
#guard accepted cells other.pr other.prog
#guard firstRefusal other nine == []
-- So does what the stopped row attempts.
#guard attempted other == some true
-- A body that reads the borrow from the source is refused [OWN-1, REF-1].
#guard !accepted cells same.pr same.prog

end CallOperandGap
