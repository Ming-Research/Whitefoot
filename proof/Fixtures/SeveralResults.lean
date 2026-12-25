import Fixtures.OwnershipCounterexamples
import Fixtures.ViewsAgree

/-!
# A function with several results

`let (kept, spare) = split(n: 5_u64);` with a callee that declares two results
[FN-1]. The two views agree on the program, both chapters accept it, and each
premise the views give is computed true. The run realizes its nodes, every
frame agrees with the analysis at every step, and each result lands in its own
binding. The second callee gives an owner, which its binding releases once.

Each program altered in one way is refused by the clause of `callsTyped` on
that event (`evTyped`) and by no other premise.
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

end SeveralResults
