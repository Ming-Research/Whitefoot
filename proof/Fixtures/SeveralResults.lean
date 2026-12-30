import Fixtures.OwnershipCounterexamples
import Fixtures.ViewsAgree
import Whitefoot.Attempts
import Whitefoot.OwnProofs.HandlesAtEnd

/-!
# A function with several results

`let (kept, spare) = split(n: 5_u64);` with a callee that declares two results
[FN-1]. The two views agree on the program, both chapters accept it, and each
premise the views give is computed true. The run realizes its nodes, every
frame agrees with the analysis at every step, and each result lands in its own
binding. The second callee gives an owner, which its binding releases once.

Each program altered in one way is refused by the clause of `callsTyped` on
that event (`evTyped`) and by no other premise. The programs
after those test the restrictions on starts, updates and discarded results.
The entry returns all its results in order, including any handles they own.
-/

namespace SeveralResults

open Kernel OwnFixture ViewsFixture

/-- The caller, whose statement binds `ds` and declares each name with its
type, and the callee, which declares `results` and returns `sources`. -/
def program (results : List T) (sources : List (Src T)) (ds : List String) (locals : List (String × T)) : Both where
  low := { prog := [{
      locals := locals.map fun (x, t) => (x, t, .own),
      nodes := [
        nd [.call 1 [.own (lit (u 5))] [] ds false] [1],
        nd [.scopeExit [locals.map (·.1)]] [2],
        nd [retStatus 0] []] },
      { params := [("n", "u64", .own)], results, nodes := [nd [.ret sources none] []] }] }
  prog := [
    fn 0 (bnd [] []) [(callTo 1 [litArg] ds.length, [1], []), step 2, done],
    fn 1 (bnd [valP "n" "u64"] [] results) [(.ret ((results.take sources.length).map fun t => (.owned, t)), [], [])]]
  nodes := [[0, 1, 2], [0]]

def number : Src T := .leaf (bare (B "n"))
def owner : Src T := .leaf (lit (boxed (u 7)))

/-- `split(n: u64) -> (kept: u64, spare: u64)`. -/
def split : Both :=
  program ["u64", "u64"] [number, .leaf (lit (u 7))] ["kept", "spare"] [("kept", "u64"), ("spare", "u64")]

/-- The same with an owner for its second result. -/
def mixed : Both := program ["u64", "Box<u64>"] [number, owner] ["kept", "spare"] [("kept", "u64"), ("spare", "Box<u64>")]

#eval expectNone "views of a function with two results"
  ([("split", split), ("mixed", mixed)].flatMap fun (n, x) => x.failures.map fun f => s!"{n}: {f}")

/-! ## The runs -/

def asCase (x : Both) : Case := { id := none, kind := "accept", modelRule := none, low := x.low }

#guard OwnCounter.premisesHold split.low && OwnCounter.premisesHold mixed.low
#guard runsClean (asCase split) (some 0) && runsClean (asCase mixed) (some 0)

/-- What the caller's bindings hold where it goes on after the call. -/
def landed (x : Both) : List (Option Held) :=
  match OwnCounter.stepAt x.low (0, 1) with
  | some (m, f, _) => ["kept", "spare"].map fun y => m.store.get? (Place.binding f.act y)
  | none => []

#guard landed split == [some (.owned (u 5)), some (.owned (u 7))]
#guard landed mixed == [some (.owned (u 5)), some (.owned (boxed (u 7)))]

/-! ## Refused -/

/-- What refuses a program: the clauses of `viewsAgree`, the acceptance of
either chapter and the derived premises. -/
def altered : List (String × Both) :=
  [("destination types exchanged",
      program ["u64", "Box<u64>"] [number, owner] ["kept", "spare"] [("kept", "Box<u64>"), ("spare", "u64")]),
    ("a destination missing", program ["u64", "u64"] [number, number] ["kept"] [("kept", "u64")]),
    ("a destination twice", program ["u64", "u64"] [number, number] ["kept", "kept"] [("kept", "u64")])]

#eval expectNone "refusals of an altered destination list" (altered.flatMap fun (n, x) =>
  if x.failures == ["callsTyped"] && OwnCounter.untypedEvents x.low == [(0, 0, 0)] then []
  else [s!"{n}: {x.failures}, {OwnCounter.untypedEvents x.low}"])

/-- A return with one source for two results. Chapter 9's own judgment of the
return refuses it too [FN-1]. -/
def shortReturn : Both :=
  program ["u64", "u64"] [number] ["kept", "spare"] [("kept", "u64"), ("spare", "u64")]

#eval expectEq "a return with a source missing" (shortReturn.failures, OwnCounter.untypedEvents shortReturn.low)
  (["accepted", "callsTyped"], [(1, 0, 0)])

/-- A callee that declares `(kept: u64, spare: Box<u64>)` and returns
`sources`. -/
def returning (sources : List (Src T)) : Both :=
  program ["u64", "Box<u64>"] sources ["kept", "spare"] [("kept", "u64"), ("spare", "Box<u64>")]

-- Each value a return gives has the type its own result declares, the first
-- one and those after it.
#eval expectNone "refusals of an altered list of returned values" (
  [("values exchanged", returning [owner, number]), ("the second of another type", returning [number, number])].flatMap
    fun (n, x) => if x.failures == ["callsTyped"] && OwnCounter.untypedEvents x.low == [(1, 0, 0)] then []
      else [s!"{n}: {x.failures}, {OwnCounter.untypedEvents x.low}"])

/-- `let kept = spawn wait_for(n: 5_u64);` of a function with `results`. -/
def started (results : List T) (sources : List (Src T)) : Lowered where
  prog := [{
      locals := [("kept", "u64", .own)],
      nodes := [
        nd [.start 1 [lit (u 5)] (some "kept")] [1],
        nd [.join] [2],
        nd [.scopeExit [["kept"]]] [3],
        nd [retStatus 0] []] },
    { params := [("n", "u64", .own)], results, nodes := [nd [.ret sources none] []] }]

#guard (OwnCounter.untypedEvents (started ["u64"] [number])).isEmpty
#guard OwnCounter.untypedEvents (started ["u64", "u64"] [number, number]) == [(0, 0, 0)]

/-- `set x = next(current: x);` of a function with `results`. -/
def updated (results : List T) (sources : List (Src T)) : Lowered where
  prog := [{
      locals := [("x", "u64", .own)], results := ["Status"],
      nodes := [
        nd [.init "x" (.leaf (lit (u 1)))] [1],
        nd [.update (B "x") 1 [] []] [2],
        nd [.scopeExit [["x"]]] [3],
        nd [retStatus 0] []] },
    { params := [("n", "u64", .own)], results, nodes := [nd [.ret sources none] []] }]

-- An update's callee has exactly one result, of the target's type [OP-12]:
-- a first one of that type is not enough.
#guard OwnCounter.premisesHold (updated ["u64"] [number])
#guard OwnCounter.untypedEvents (updated ["u64", "u64"] [number, number]) == [(0, 1, 0)]
#guard OwnCounter.untypedEvents (updated [] []) == [(0, 1, 0)]

/-- `split(n: 5_u64);`, a statement that receives none of `results`. -/
def dropped (results : List T) (sources : List (Src T)) : Lowered where
  prog := [{
      results := ["Status"],
      nodes := [nd [.call 1 [.own (lit (u 5))] [] [] false] [1], nd [retStatus 0] []] },
    { params := [("n", "u64", .own)], results, nodes := [nd [.ret sources none] []] }]

-- No binding receives the results, so none of them may own anything
-- (`resultsReceived`). The other premises on the program hold.
#guard OwnCounter.premisesHold (dropped ["u64", "u64"] [number, number]) &&
  resultsReceived cells (dropped ["u64", "u64"] [number, number]).prog
#guard OwnCounter.premisesHold (dropped ["u64", "Box<u64>"] [number, owner]) &&
  !resultsReceived cells (dropped ["u64", "Box<u64>"] [number, owner]).prog

/-- An entry that returns `n` statuses. -/
def entryOf (n : Nat) : Lowered where
  prog := [{
      results := List.replicate n "Status",
      nodes := [nd [.ret (List.replicate n (.leaf (lit (status 0)))) none] []] }]

#guard OwnCounter.premisesHold (entryOf 1) && OwnCounter.premisesHold (entryOf 2)
#guard (Machine.start (entryOf 0) : Machine Pt).ended.isNone
#guard (checkRun (entryOf 0)).machine.ended == some []
#guard (checkRun (entryOf 1)).machine.ended == some [.owned (status 0)]
#guard (checkRun (entryOf 1)).exit == some 0

def unitEntry : Lowered where
  prog := [{ results := ["unit"], nodes := [nd [.ret [.leaf (lit .unit)] none] []] }]

#guard (checkRun unitEntry).machine.ended == some [.owned .unit]

/-- Two entries differing only in the second value delivered to the build. -/
def pairEntry (second : Nat) (first : Nat := 0) : Lowered where
  prog := [{
    results := ["Status", "Status"],
    nodes := [nd [.ret [.leaf (lit (status first)), .leaf (lit (status second))] none] []] }]

#guard OwnCounter.premisesHold (pairEntry 1) && OwnCounter.premisesHold (pairEntry 2)
#guard (checkRun (pairEntry 1)).machine.ended != (checkRun (pairEntry 2)).machine.ended
#guard (observable (checkRun (pairEntry 1)).machine).2 != (observable (checkRun (pairEntry 2)).machine).2
#guard [1, 2].all fun n =>
  (checkRun (pairEntry n)).machine.ended == some [.owned (status 0), .owned (status n)]
#guard (checkRun (pairEntry 0 1)).machine.ended == some [.owned (status 1), .owned (status 0)]
#guard (checkRun (pairEntry 1)).releasedOnce

/-- The second result is a handle. The first is either a status or a
separately acquired handle of the same object. -/
def handleEntry (both : Bool) : Lowered where
  prog := [{
    locals := [("h", "Shared", .own)] ++ (if both then [("g", "Shared", .own)] else []),
    results := [if both then "Shared" else "Status", "Shared"],
    nodes := [nd [.share "h" (.leaf (lit (u 7))) "u64"] [1]] ++
      (if both then [nd [.handle "g" (B "h")] [2]] else []) ++
      [nd [.ret [.leaf (if both then mv (B "g") else lit (status 0)), .leaf (mv (B "h"))] none] []] }]

#guard [false, true].all fun both => OwnCounter.premisesHold (handleEntry both)
#guard [false, true].all fun both =>
  let r := checkRun (handleEntry both)
  let o : ObjId := ([], 0)
  let count := if both then 2 else 1
  r.machine.ended.isSome && handlesGiven r.machine.trace o == count && handlesEnded r.machine.trace o == 0 &&
    r.machine.outstanding o == count && handlesHeld r.machine o == count &&
    (returnedHandles r.machine.ended).count o == count
#guard (checkRun (handleEntry false)).releasedOnce
#guard (checkRun (handleEntry true)).releasedOnce
#guard [false, true].all fun both =>
  let r := checkRun (handleEntry both)
  let h := Held.owned (.handle ([], 0))
  let vs := [if both then h else .owned (status 0), h]
  let withResults := fun xs => ({ r with machine := { r.machine with ended := some xs } } : Report)
  r.machine.ended == some vs && !(returnedHandles r.machine.ended).isEmpty &&
    !(withResults (vs.take 1)).releasedOnce && !(withResults (vs ++ [h])).releasedOnce
#guard (checkRun (pairEntry 1)).exit.isNone

-- A host end exempts the terminal balance alone. Extra ends and a free
-- without a consuming access must still fail independently.
#guard match OwnCounter.terminatedAfterShare with
  | none => false
  | some r =>
    let append := fun ks => ({ r with machine := r.machine.emit [] ks } : Report)
    let e := EvKind.handleEnd ([], 0)
    r.releasedOnce && (append [e]).releasedOnce && !(append [e, e]).releasedOnce &&
      !(append [.free 0]).releasedOnce

/-- Only the suffix changes. Both orders have the same handle counts [FN-1, PROG-3]. -/
private def suffixEntry (a b : Nat) : Lowered where
  prog := [{
    results := ["Status", "Status", "Status", "Status"],
    nodes := [nd [.ret ([0, 0, a, b].map fun n => .leaf (lit (status n))) none] []] }]

#guard OwnCounter.premisesHold (suffixEntry 2 1) && OwnCounter.premisesHold (suffixEntry 1 2)
#guard (observable (checkRun (suffixEntry 2 1)).machine).2 !=
  (observable (checkRun (suffixEntry 1 2)).machine).2
#guard (observable (checkRun (suffixEntry 2 1)).machine).2 ==
  some [.owned (status 0), .owned (status 0), .owned (status 2), .owned (status 1)]

/-- The third result owns two distinct objects. Each creation gives one
handle [EXEC-2], so duplicating one at the other's expense must fail. -/
private def nestedEntry : Lowered where
  prog := [{
    locals := [("x", "Shared", .own), ("y", "Shared", .own)],
    results := ["Status", "Status", "RingSlots"],
    nodes := [nd [.share "x" (.leaf (lit (u 1))) "u64"] [1],
      nd [.share "y" (.leaf (lit (u 2))) "u64"] [2],
      nd [.ret [.leaf (lit (status 0)), .leaf (lit (status 1)),
        .agg false 0 [mv (B "y"), mv (B "x")]] none] []] }]

#guard OwnCounter.premisesHold nestedEntry && (checkRun nestedEntry).machine.ended.isSome
#guard [0, 1].all fun i => handlesHeld (checkRun nestedEntry).machine ([], i) == 1
#guard (checkRun nestedEntry).releasedOnce
#guard
  let r := checkRun nestedEntry
  let slots := fun i => strct [.handle ([], 1), .handle ([], i)]
  let vs := fun i => [Held.owned (status 0), .owned (status 1), .owned (slots i)]
  r.machine.ended == some (vs 0) &&
    !({ r with machine := { r.machine with ended := some (vs 1) } } : Report).releasedOnce

-- No creation gave either occurrence of this handle [EXEC-2].
#guard
  let r := checkRun (pairEntry 1)
  let extra := Held.owned (strct [.handle ([], 0), .handle ([], 0)])
  let bad := { r.machine with ended := some [.owned (status 0), .owned (status 1), extra] }
  !({ r with machine := bad } : Report).releasedOnce

#print axioms Kernel.terminalBalance

end SeveralResults
