import Fixtures.OwnershipHostTesting
import Fixtures.PartialRowsTesting
import Fixtures.UnreachedReads
import Whitefoot.DescribeProof.HostArgumentCuts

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

/-! ## Read-only ranges at a host call

The source borrows an empty range of a, then optionally one of b. Compare
the arguments just before enterTarget with the final event in the same
row. These are checks of the ownership execution, with hand-written nodes.
They do not construct a Reader or a Witness. -/

private def rangeCheck (two wrong : Bool) : Option (Bool × Bool) := do
  let stmt := if two then "f(x: &a[0_u64..0_u64], y: &b[0_u64..0_u64]);"
              else "f(x: &a[0_u64..0_u64]);"
  let (src, _, s, _) ← UnreachedReads.reading false stmt
  let call ← s.stmt.own.find? (·.prod == "call")
  let args := (callArgs call.kids).map (·.2)
  guard (args.all fun a => (borrowedOutright (atomExpr a)).isNone)
  let names := if two then ["x", "y"] else ["x"]
  let t : CallTarget := { target with params := names.map fun n => (n, .rangeRef) }
  let scope := [("a", "a"), ("b", "b")]
  let prm := { Fixture.params with subscript := fun _ _ => some (subscriptOf "Array<u8>") }
  let run := targetRow (fun _ _ => (0, 2)) prm src ([], 0) scope 60 t args (at0 "got") (some (0, 2))
  let roots := (if wrong then ["b", "a"] else ["a", "b"]).take names.length
  let refs : List (Arg T) := roots.map fun n => .ref (at_ n [.range "Array<u8>" 0 0])
  let array := fun n => Ev.init (Ty := T) n (.leaf (lit (full [.int 8 false 1])))
  let L : Lowered := {
    prog := [
      { results := ["Status"], locals := [("a", "Array<u8>", .own), ("b", "Array<u8>", .own), ("got", "u64", .own)]
        nodes := [nd [array "a", array "b"] [1], nd [.call 1 refs [] ["got"] false] [2],
          nd [.scopeExit [["a", "b", "got"]]] [3], nd [retStatus 0] []] },
      { params := names.map fun n => (n, "Range<u8>", .ref)
        row := names.map fun n => rowReads n
        results := ["u64"], host := some ⟨"f", true⟩ }]
    facts := [(0, .le 0 0), (0, .leLen 0 (B "a")), (0, .leLen 0 (B "b"))]
    patch := [((0, 1), fun _ => run)] }
  let env : Env := { inputs := { hostOutcome := fun _ _ => .owned (u 3) } }
  guard (accepted cells L.pr L.prog && (firstRefusal L env).isEmpty)
  let x ← (sitesOf L).find? (·.frame.point == (0, 1))
  guard ((x.cutsOf run).all (x.attempts run))
  let observed : Row (List Held) := withAtoms prm src x.frame.act scope 60 args fun hs => .finish (.goto hs)
  let .ok _ [] (.goto hs) := execRow x.strand.reach observed x.machine.store [] | none
  let .ok store [] (.host "f" [] true _ [] _) := execRow x.strand.reach run x.machine.store [] | none
  let resolved ← hostPassed x.ctx x.val store x.frame.act (← x.node.evs.getLast?) []
  let empty := fun n => Held.range (at0 n).run []
  guard (hs == (["a", "b"].take names.length).map empty && resolved == roots.map empty)
  return (hs.all (fun h => resolved.contains h), hs == resolved)

#eval expectEq "empty host ranges by membership and by position"
  [rangeCheck false false, rangeCheck false true, rangeCheck true false, rangeCheck true true]
  [some (true, true), some (false, false), some (true, true), some (true, false)]

/-- Read both source arguments at the cut before withRun and compare with
the actual atom results. The second case slices [1,2) at zero and [0,2)
at one. The absolute origin is then identical, the relative inputs differ. -/
private def sameArray (nested : Bool) : Option (Bool × Bool) := do
  let stmt := if nested then "f(x: &r^[0_u64..0_u64], y: &s^[1_u64..1_u64]);"
    else "f(x: &a[0_u64..0_u64], y: &a[1_u64..1_u64]);"
  let (src, _, tree, _) ← UnreachedReads.reading false stmt
  let call ← tree.stmt.own.find? (·.prod == "call")
  let args := (callArgs call.kids).map (·.2)
  let a := at0 "a"
  let slot := fun i => a.below (Layout.slotPath i)
  let st : Store := { acts := [([], 0)], roots := [
    (a.root, .owned (full [.int 8 false 1, .int 8 false 2])),
    ((at0 "r").root, .range (a.run.advance 1) [slot 1]),
    ((at0 "s").root, .range a.run [slot 0, slot 1])] }
  let scope := [("a", "a"), ("r", "r"), ("s", "s")]
  let prm := { Fixture.params with subscript := fun _ _ => some (subscriptOf "Array<u8>") }
  let inputs ← args.mapM fun arg => do
    let [.node "borrow_expr" [_, p]] := arg.kids | none
    let run ← runBorrow? p
    let row : Row (Held × Held × Held) :=
      DescribeProof.HostCalls.rangeInputs prm src ([], 0) scope 59 run fun v => .finish (.goto v)
    let .ok _ _ (.goto (_, lo, hi)) := execRow {} row st [] | none
    pure (lo, hi)
  let row : Row (List Held) := withAtoms prm src ([], 0) scope 60 args fun hs => .finish (.goto hs)
  let .ok _ _ (.goto [x, y]) := execRow {} row st [] | none
  let ends := fun n => (Held.owned (u n), Held.owned (u n))
  guard (inputs == [ends 0, ends 1] && y == Held.range (a.run.advance 1) [])
  return (x == y, inputs == [ends 1, ends 0])

#guard sameArray false == some (false, false)
#guard sameArray true == some (true, false)

end CallOperandGap
