import Fixtures.OwnershipCounterexamples

/-!
# Handles of two state types in one step (#1952)

Every program creates a `Shared<u64>` and a `Shared<u8>` and passes both
through a call, a start, a return or an operation. The self-tail example
exchanges the handles in the program. The other exchanges patch the lowered
code. The step hands on the same handles, each of
the shape its place asks for, so it realizes its node and meets
`RowsKeepHandles`; the realization finds nothing before the begin that
follows, whose object was created at another type than the handle's. What each
argument, returned value and operation result is made from is therefore a
premise of its own on the rows (`RowsKeepHandleTypes`), which each patched
program breaks at the patched step. That no literal is a handle is one on the
program (`literalsWithoutHandles`): a row that writes a literal handle writes
what its node says, and the rows' premise finds it only where its type is one
no handle to that object has when the row starts (`PrefixHandleOrigins`).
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
  | .call entry [first, (x, a), (y, b)] dests resume => .call entry [first, (x, b), (y, a)] dests resume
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
      nd [.atomicBegin "w" (B "h") {}] [1],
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
        nd [.call 1 [.own (mv (B "h")), .own (mv (B "g"))] [] [] false] [3],
        nd [.scopeExit [["h", "g"]]] [4],
        nd [retStatus 0] []] },
    beginsFirst] }

/-- Both handles are later arguments of an atomic in-place update. -/
def throughUpdate (bad : Bool) : Lowered :=
  exchangedAt bad (0, 3) { prog := [
    { locals := [("h", "Shared", .own), ("g", "Shared<u8>", .own), ("n", "u64", .own)]
      nodes := creations ++ [
        nd [.init "n" (.leaf (lit (u 1)))] [3],
        nd [.update (B "n") 1 [.own (mv (B "h")), .own (mv (B "g"))] []] [4],
        nd [.scopeExit [["h", "g", "n"]]] [5],
        nd [retStatus 0] []] },
    { params := [("v", "u64", .own), ("h", "Shared", .own), ("g", "Shared<u8>", .own)]
      locals := [("w", "u64", .ref)], results := ["u64"]
      nodes := [
        nd [.atomicBegin "w" (B "h") {}] [1],
        nd [.atomicEnd "w"] [2],
        nd [.scopeExit [["w"]]] [3],
        nd [.scopeExit [["h", "g"]]] [4],
        nd [.ret [.leaf (bare (B "v"))] none] []] }] }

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

/-- Both handles are arguments of a self-tail call, after which the function
begins a statement on its first handle. When `bad` is true the program passes
`g` before `h`. Both handles fit either parameter's shape. `RowsKeepHandleTypes`
detects the exchange because the call read each handle at the other type. -/
def throughTransfer (bad : Bool) : Lowered :=
  { prog := [
      { locals := [("h", "Shared", .own), ("g", "Shared<u8>", .own)]
        nodes := creations ++ [
          nd [.call 1 [.own (lit (bool true)), .own (mv (B "h")), .own (mv (B "g"))] [] [] false] [3],
          nd [.scopeExit [["h", "g"]]] [4],
          nd [retStatus 0] []] },
      { params := [("more", "bool", .own), ("h", "Shared", .own), ("g", "Shared<u8>", .own)]
        locals := [("w", "u64", .ref)]
        nodes := [
          nd [.branch (B "more")] [1, 2],
          nd [.call 1 (.own (lit (bool false)) ::
              if bad then [.own (mv (B "g")), .own (mv (B "h"))] else [.own (mv (B "h")), .own (mv (B "g"))])
            [] [] true, .scopeExit [["more", "h", "g"]]] [],
          nd [.atomicBegin "w" (B "h") {}] [3],
          nd [.atomicEnd "w"] [4],
          nd [.scopeExit [["w"]]] [5],
          nd [.scopeExit [["more", "h", "g"]]] [6],
          nd [retUnit] []] }] }

/-- The nodes that take the pair `p` apart and begin a statement on its first
part, from node `n`. -/
private def beginsPart (n : Nat) : List (Node T) :=
  [nd [.destructure (mv (B "p")) [("a", 0), ("b", 1)] []] [n + 1],
   nd [.atomicBegin "w" (B "a") {}] [n + 2],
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
        nd [.call 1 [.own (mv (B "h")), .own (mv (B "g"))] [] ["p"] false] [3]] ++ beginsPart 3 },
    { params := [("h", "Shared", .own), ("g", "Shared<u8>", .own)], results := ["HandlePair"]
      nodes := [nd [.ret [.agg false 0 [mv (B "h"), mv (B "g")]] none] []] }] }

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
The row hands on the same handles, so no premise on counts refuses it. The
literal gives a type that no handle has when the row starts, which
`PrefixHandleOrigins` refuses. -/
def throughLiteral : Lowered :=
  { prog := [
      { locals := [("h", "Shared", .own), ("n", "u64", .own), ("k", "Shared<u8>", .own), ("w", "u8", .ref)]
        nodes := [
          nd [.share "h" (.leaf (lit (u 7))) "u64"] [1],
          nd [.init "n" (.op "u64" [mv (B "h")]), .init "k" (.leaf (lit (.handle ([], 0))))] [2],
          nd [.atomicBegin "w" (B "k") {}] [3],
          nd [.atomicEnd "w"] [4],
          nd [.scopeExit [["w"]]] [5],
          nd [.scopeExit [["h", "n", "k"]]] [6],
          nd [retStatus 0] []] }],
    patch := [((0, 1), patchRow (fun _ v =>
      match v with
      | .owned (.agg ..) => .owned (u 0)
      | v => v) id)] }

/-- `r` names the handle in variant 0 of `e` on one branch and `a` on the
other, and the run takes the second, since `e` holds variant 1. The nodes
`rest`, from node 6, read the handle `r` names. -/
private def throughReference (rest : List (Node T)) : Lowered :=
  { prog := [
      { locals := [("a", "Shared", .own), ("g", "Shared<u8>", .own), ("e", "HandleChoice", .own),
          ("r", "Shared", .ref), ("x", "Shared", .own), ("w", "u64", .ref)]
        nodes := [
          nd [.share "a" (.leaf (lit (u 7))) "u64"] [1],
          nd [.share "g" (.leaf (lit (.int 8 false 7))) "u8"] [2],
          nd [.init "e" (.agg false 1 [mv (B "g")])] [3],
          nd [.test (B "e") 0] [4, 5],
          nd [.formRef "r" (at_ "e" [.payload 0 0])] [6],
          nd [.formRef "r" (B "a")] [6]] ++ rest }]
    nodeFacts := [((0, 4), .variant (B "e") 0)] }

/-- A statement begins on the handle `r` names. The patched code reads that
handle and begins on the object of the handle in `e`. -/
def throughBegin (bad : Bool) : Lowered :=
  let l := throughReference [
    nd [.atomicBegin "w" (via "r") {}] [7],
    nd [.atomicEnd "w"] [8],
    nd [.scopeExit [["w"]]] [9],
    nd [.scopeExit [["a", "g", "e", "r", "x"]]] [10],
    nd [retStatus 0] []]
  if bad then
    { l with patch := [((0, 6), patchRow (fun _ _ => .ref ⟨.state ([], 1), []⟩) fun
        | .atomicBegin _ guard next => .atomicBegin ([], 1) guard next
        | c => c)] }
  else l

/-- A further handle is made from the handle `r` names. The patched code
reads that handle and shares the object of the handle in `e`. -/
def throughShare (bad : Bool) : Lowered :=
  let l := throughReference [
    nd [.handle "x" (via "r")] [7],
    nd [.atomicBegin "w" (B "x") {}] [8],
    nd [.atomicEnd "w"] [9],
    nd [.scopeExit [["w"]]] [10],
    nd [.scopeExit [["a", "g", "e", "r", "x"]]] [11],
    nd [retStatus 0] []]
  if bad then
    { l with patch := [((0, 6), patchRow (fun _ v => v) fun
        | .share _ dest next => .share ([], 1) dest next
        | c => c)] }
  else l

/-- An operation takes a handle of each type and gives one handle, of the
first type. The patched code gives the handle of the second. -/
def throughOneResult (bad : Bool) : Lowered :=
  { prog := [
      { locals := [("h", "Shared", .own), ("g", "Shared<u8>", .own), ("k", "Shared", .own), ("w", "u64", .ref)]
        nodes := creations ++ [
          nd [.init "k" (.op "Shared" [mv (B "h"), bare (B "g")])] [3],
          nd [.atomicBegin "w" (B "k") {}] [4],
          nd [.atomicEnd "w"] [5],
          nd [.scopeExit [["w"]]] [6],
          nd [.scopeExit [["h", "g", "k"]]] [7],
          nd [retStatus 0] []] }]
    patch := [((0, 2), patchRow (fun _ _ => .owned (.handle ([], if bad then 1 else 0))) id)] }

/-- Whether the program meets the premises on it, what the run finds against
the realization, against the row premises on counts and walks, and against
`RowsKeepHandleTypes`, and whether its literals hold no handle; each finding
once: a run checks a strand again after every step of another. -/
private def report (l : Lowered) : Bool × Option Int × List String × List String × List String × Bool :=
  let r := checkRun l
  (premisesHold l, r.exit, (r.of "realizes").eraseDups,
    (r.of "RowsKeepHandles" ++ r.of "ExitsWalkTheirType" ++ r.of "StartsWalkTheirType").eraseDups,
    (r.of "RowsKeepHandleTypes").eraseDups, literalsWithoutHandles l.prog)

/-- What the realization finds where a statement begins, at a node, on an
object created at another type than the handle's: the creation, and, since a
value fits one scalar type alone, the state there and the state on entry to
the next node, where the statement is open. -/
private def atBegin (fn node : Nat) : List String :=
  [s!"function {fn} node {node}: creation type", s!"function {fn} node {node}: guard state",
    s!"function {fn} node {node + 1}: open state"]

#eval expectEq "handles passed on in their order"
  ([throughCall, throughUpdate, throughStart, throughReturn, throughOperation, throughAggregate, throughBegin,
    throughShare, throughTransfer].map fun l => report (l false))
  (List.replicate 9 (true, some 0, [], [], [], true))

#eval expectEq "exchanged handles are found at the step that exchanges them, and by the realization where one begins"
  ([throughCall, throughUpdate, throughStart, throughReturn, throughOperation].map fun l => report (l true))
  [(true, some 0, atBegin 1 0, [], ["function 0 node 2"], true),
   (true, some 0, atBegin 1 0, [], ["function 0 node 3"], true),
   (true, some 0, atBegin 1 0, [], ["function 0 node 2"], true),
   (true, some 0, atBegin 0 4, [], ["function 1 node 0"], true),
   (true, some 0, atBegin 0 4, [], ["function 0 node 2"], true)]

#eval expectEq "a statement on another object than the handle read names"
  (report (throughBegin true))
  (true, some 0, atBegin 0 6, [], ["function 0 node 6"], true)

#eval expectEq "a further handle to another object than the handle read names"
  (report (throughShare true))
  (true, some 0, atBegin 0 7, [], ["function 0 node 6"], true)

#eval expectEq "a self-tail call's arguments of the other parameter's type"
  (report (throughTransfer true))
  (true, some 0, atBegin 1 2, [], ["function 1 node 1"], true)

-- Each result is one handle where the operands were two, or a copy of one, so
-- the counts miss too, and only this premise tells the two results apart.
#eval expectEq "an operation's one handle, of its result's type or of the other operand's"
  ([false, true].map fun bad => (checkRun (throughOneResult bad)).of "RowsKeepHandleTypes")
  [[], ["function 0 node 2"]]

#eval expectEq "a literal handle at a new type breaks the condition on the program and the origins of the row's handles"
  (report throughLiteral) (true, some 0, atBegin 0 2, [], ["function 0 node 1"], false)

#eval expectEq "an aggregate's exchanged parts are found at its write"
  ((report (throughAggregate true)).2.2.1.head?) (some "function 0 node 2: what it writes")

end OwnCounter.HandleTypes
