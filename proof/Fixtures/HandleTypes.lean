import Fixtures.OwnershipCounterexamples

/-!
# Handles of two state types in one step (#1952)

Every program creates a `Shared<u64>` and a `Shared<u8>` and passes both
through one step: a call, a start, a return or an operation. The patched code
exchanges the two handles there. The step hands on the same handles, each of
the shape its place asks for, so it realizes its node and meets
`RowsKeepHandles`; the first check it fails is the begin that follows, whose
object was created at another type than the handle's. What each argument,
returned value and operation result is made from, and that no literal is a
handle, are therefore premises on the rows, beside those two.
-/

namespace OwnCounter.HandleTypes

open Kernel OwnFixture

/-- An aggregate of two parts with the parts exchanged. -/
private def exchanged : Owned → Owned
  | .agg heap tag (.full a (.full b .nil)) => .agg heap tag (.full b (.full a .nil))
  | v => v

/-- The control with its two arguments, or the parts of its result, exchanged. -/
private def exchangedControl : Control Pt → Control Pt
  | .call entry [(x, a), (y, b)] dests resume => .call entry [(x, b), (y, a)] dests resume
  | .start entry [(x, a), (y, b)] dest next walk => .start entry [(x, b), (y, a)] dest next walk
  | .ret [v] => .ret [exchanged v]
  | c => c

/-- The two creations every program begins with. -/
private def creations : List (Node T) :=
  [nd [.share "h" (.leaf (lit (u 7))) "u64"] [1],
   nd [.share "g" (.leaf (lit (.int 8 false 7))) "u8"] [2]]

/-- A function that begins a statement on its first parameter. -/
private def beginsFirst : Body T :=
  { params := [("h", "Shared", .own), ("g", "Shared<u8>", .own)], locals := [("w", "u64", .ref)]
    nodes := [
      nd [.atomicBegin "w" (B "h") []] [1],
      nd [.atomicEnd "w"] [2],
      nd [.scopeExit [["w"]]] [3],
      nd [.scopeExit [["h", "g"]]] [4],
      nd [retUnit] []] }

/-- `lowered` as it is, or with the code at `pt` exchanging the handles. -/
private def exchangedAt (bad : Bool) (pt : Pt) (lowered : Lowered) : Lowered :=
  if bad then
    { lowered with patch := [(pt, patchRow (fun _ v =>
        match v with
        | .owned v => .owned (exchanged v)
        | v => v) exchangedControl)] }
  else lowered

/-- Both handles are arguments of a call. -/
def throughCall (bad : Bool) : Lowered :=
  exchangedAt bad (0, 2) { prog := [
    { locals := [("h", "Shared", .own), ("g", "Shared<u8>", .own)]
      nodes := creations ++ [
        nd [.call 1 [.own (mv (B "h")), .own (mv (B "g"))] [] none false] [3],
        nd [.scopeExit [["h", "g"]]] [4],
        nd [retStatus 0] []] },
    beginsFirst] }

/-- Both handles are arguments of a started context. -/
def throughStart (bad : Bool) : Lowered :=
  exchangedAt bad (0, 2) { prog := [
    { locals := [("h", "Shared", .own), ("g", "Shared<u8>", .own)]
      nodes := creations ++ [
        nd [.start 1 [mv (B "h"), mv (B "g")] none] [3],
        nd [.join] [4],
        nd [.scopeExit [["h", "g"]]] [5],
        nd [retStatus 0] []] },
    beginsFirst] }

/-- The nodes that take the pair `p` apart and begin a statement on its first
part, from node `n`. -/
private def beginsPart (n : Nat) : List (Node T) :=
  [nd [.destructure (mv (B "p")) [("a", 0), ("b", 1)] []] [n + 1],
   nd [.atomicBegin "w" (B "a") []] [n + 2],
   nd [.atomicEnd "w"] [n + 3],
   nd [.scopeExit [["w"]]] [n + 4],
   nd [.scopeExit [["h", "g", "p", "a", "b"]]] [n + 5],
   nd [retStatus 0] []]

private def pairLocals : List (String × T × BindMode) :=
  [("h", "Shared", .own), ("g", "Shared<u8>", .own), ("p", "HandlePair", .own),
   ("a", "Shared", .own), ("b", "Shared<u8>", .own), ("w", "u64", .ref)]

/-- Both handles are parts of a returned value. -/
def throughReturn (bad : Bool) : Lowered :=
  exchangedAt bad (1, 0) { prog := [
    { locals := pairLocals
      nodes := creations ++ [
        nd [.call 1 [.own (mv (B "h")), .own (mv (B "g"))] [] (some "p") false] [3]] ++ beginsPart 3 },
    { params := [("h", "Shared", .own), ("g", "Shared<u8>", .own)], result := some "HandlePair"
      nodes := [nd [.ret (some (.agg false 0 [mv (B "h"), mv (B "g")])) none] []] }] }

/-- Both handles are operands of an operation, whose result holds them. -/
def throughOperation (bad : Bool) : Lowered :=
  exchangedAt bad (0, 2) { prog := [
    { locals := pairLocals
      nodes := creations ++ [
        nd [.init "p" (.op "HandlePair" [mv (B "h"), mv (B "g")])] [3]] ++ beginsPart 3 }] }

/-- Both handles are parts of an aggregate, whose write the realization
follows to its operands. -/
def throughAggregate (bad : Bool) : Lowered :=
  exchangedAt bad (0, 2) { prog := [
    { locals := pairLocals
      nodes := creations ++ [
        nd [.init "p" (.agg false 0 [mv (B "h"), mv (B "g")])] [3]] ++ beginsPart 3 }] }

/-- An operation takes the first object's handle and gives a number, and the
same node writes a literal handle to that object at the second handle type.
The row hands on the same handles, so no premise on counts refuses it. -/
def throughLiteral : Lowered :=
  { prog := [
      { locals := [("h", "Shared", .own), ("n", "u64", .own), ("k", "Shared<u8>", .own), ("w", "u8", .ref)]
        nodes := [
          nd [.share "h" (.leaf (lit (u 7))) "u64"] [1],
          nd [.init "n" (.op "u64" [mv (B "h")]), .init "k" (.leaf (lit (.handle ([], 0))))] [2],
          nd [.atomicBegin "w" (B "k") []] [3],
          nd [.atomicEnd "w"] [4],
          nd [.scopeExit [["w"]]] [5],
          nd [.scopeExit [["h", "n", "k"]]] [6],
          nd [retStatus 0] []] }],
    patch := [((0, 1), patchRow (fun _ v =>
      match v with
      | .owned (.agg ..) => .owned (u 0)
      | v => v) id)] }

/-- Whether the program meets the premises on it, and what the run finds
against the realization and the row premises, each finding once: a run checks
a strand again after every step of another. -/
private def report (l : Lowered) : Bool × Option Int × List String × List String :=
  let r := checkRun l
  (premisesHold l, r.exit, (r.of "realizes").eraseDups,
    r.of "RowsKeepHandles" ++ r.of "ExitsWalkTheirType" ++ r.of "StartsWalkTheirType")

#eval expectEq "handles passed on in their order"
  ([throughCall, throughStart, throughReturn, throughOperation, throughAggregate].map fun l => report (l false))
  (List.replicate 5 (true, some 0, [], []))

#eval expectEq "exchanged handles are found where a statement begins"
  ([throughCall, throughStart, throughReturn, throughOperation].map fun l => report (l true))
  [(true, some 0, ["function 1 node 0: creation type"], []),
   (true, some 0, ["function 1 node 0: creation type"], []),
   (true, some 0, ["function 0 node 4: creation type"], []),
   (true, some 0, ["function 0 node 4: creation type"], [])]

#eval expectEq "a literal handle is found where a statement begins"
  (report throughLiteral) (true, some 0, ["function 0 node 2: creation type"], [])

#eval expectEq "an aggregate's exchanged parts are found at its write"
  ((report (throughAggregate true)).2.2.1.head?) (some "function 0 node 2: what it writes")

end OwnCounter.HandleTypes
