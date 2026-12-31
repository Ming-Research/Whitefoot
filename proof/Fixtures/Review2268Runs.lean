import Fixtures.MapMeasuresTesting
import Fixtures.WaitingForm
import Whitefoot.DescribeProof.WaysKept.Kept

namespace Review2268
open Kernel OwnFixture OwnCounter MeasureReferences MapMeasuresTesting

-- First write one of the selected entries through a call, then read the saved count.
def writer : Body T :=
  { params := [("e", "Option<u8>", .ref)], row := [rowWrites "e"],
    nodes := [nd [.assign (via "e") some7, .scopeExit []] [1], nd [retUnit] []] }

def caller : Body T :=
  { params := [("es", entriesTy, .ref), ("e", "Option<u8>", .ref)],
    row := [rowReads "es" [.measure Layout.len], rowWrites "e"],
    locals := [("r", "u64", .ref), ("n", "u64", .own)], results := ["u64"],
    nodes := [nd [borrow (lenOf "es")] [1],
      nd [.call 2 [.ref (via "e")] [via "e"] [] false] [2],
      nd [store (via "r")] [3], nd [.scopeExit [["r"]]] [4], retN] }

def experiment (f : Body T) := line [[pick],
  [ask [.ref (via "picked"), .ref (entryOf "picked")] [entryOf "picked"]]] [f, writer] [(1, .apart ⟨.refParam "e", []⟩ ⟨.refParam "es", [.measure Layout.len]⟩)]

def waiting : Body T :=
  { caller with
    locals := caller.locals ++ [("h", "Shared", .own), ("w", "u64", .ref)],
    nodes := [nd [borrow (lenOf "es")] [1], nd [.share "h" (.leaf (lit (u 0))) "u64"] [2],
      nd [.atomicBegin "w" (B "h") {}] [3], nd [.atomicEnd "w"] [4],
      nd [.scopeExit [["w"], ["h"]]] [5],
      nd [.call 2 [.ref (via "e")] [via "e"] [] false] [6],
      nd [store (via "r")] [7], nd [.scopeExit [["r"]]] [8], retN] }

#eval expectEq "return and wait" (uncovered [("entry", experiment caller, 3, 2),
  ("wait", experiment waiting, 3, 2)]) []
#guard decide (WaitsFormed (fun i => i != 2) (experiment waiting).prog)

def table := Place.binding ([], 0) "table"
def word : EntriesWord := ⟨table, 2, [.binding ([], 0) "keys"]⟩
def snapshot (j : Pt) :=
  let m := (checkRunUntil (experiment waiting) (· == j)).machine
  let r := Place.binding ([], 1) "r"
  (m.store.get? r == some word.held, (ValidityDigest.ofTrace m.trace).valid r.root,
    ownedAt m.store (table.below [Layout.lengths]) == some (.keyed (.nil (.map true))),
    ownedAt m.store (table.entry []) == some (.agg false 1 (.full (.int 8 false 7) .nil)))

#eval expectEq "before and after the atomic, during the call and after return"
  ([(1,2), (1,3), (1,5), (2,0), (2,1), (1,6)].map snapshot)
  (List.replicate 4 (true,true,true,false) ++ List.replicate 2 (true,true,true,true))

#eval expectEq "whole map, selecting set, through length"
  (rejectionsOf (across [.call 1 [.ref (B "table")] [B "table"] [] false] [clear]),
   rejectionsOf (across [writeSet "keys"]),
   rejectionsOf (across [.call 1 [.ref (via "r")] [via "r"] [] false] [writesParam]))
  (["REF-2 at node 4"], ["REF-2 at node 4"], ["TYPE-2 at node 3"])

end Review2268

namespace Review2268
open Kernel OwnFixture OwnCounter MeasureReferences MapMeasuresTesting

def blocked : Lowered := { experiment waiting with guards := [((1,"w"), fun _ => false)] }

def atWait : List Bool :=
  let result := checkRun blocked
  let m := result.machine
  let r := Place.binding ([], 1) "r"
  [premisesHold blocked, result.findings.isEmpty, m.ended.isNone,
   (match stepStrand blocked {} m [] with | .stop (.waits (.atomic _)) => true | _ => false),
   m.store.get? r == some word.held, (ValidityDigest.ofTrace m.trace).valid r.root,
   ownedAt m.store (table.below [Layout.lengths]) == some (.keyed (.nil (.map true)))]

#eval expectEq "blocked inside a call" atWait (List.replicate 7 true)
#eval expectEq "call writes projection" (rejectionsOf (across fillPicked [fill])) ["REF-2 at node 4"]

end Review2268
