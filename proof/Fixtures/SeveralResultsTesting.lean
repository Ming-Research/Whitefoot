import Fixtures.SeveralResults

/-!
# Tests of a list of results across frames, transfers and moves

`Fixtures/SeveralResults.lean` has one call of a callee that returns at once.
Here the results pass through a second frame in another order, a self transfer
replaces the callee's activation before it returns them, and the values of one
return share an owner. The ground is FN-1 ("expression i produces exactly
result ordinal i's mode and type"), FN-10 and OWN-1 of
`spec/next/kernel-spec.md`.
-/

namespace SeveralResultsTesting

open Kernel OwnFixture ViewsFixture

def boxT : T := "Box<u64>"

/-- What a run of the caller leaves in `kept` and `spare` after its call. -/
def arrived (L : Lowered) : List (Option Held) :=
  match OwnCounter.stepAt L (0, 1) with
  | some (m, f, _) => ["kept", "spare"].map fun y => m.store.get? (Place.binding f.act y)
  | none => []

/-- Whether the program is accepted with every premise, its run ends normally
and the caller receives `vs`. -/
def gives (L : Lowered) (vs : List Owned) : Bool :=
  OwnCounter.premisesHold L && runsClean { id := none, kind := "accept", modelRule := none, low := L } (some 0) &&
    arrived L == vs.map fun v => some (.owned v)

/-- `main`, which binds the two results of function 1 at `args`. -/
def caller (kept spare : T) (args : List (Arg T)) : Body T :=
  { locals := [("kept", kept, .own), ("spare", spare, .own)],
    nodes := [
      nd [.call 1 args [] ["kept", "spare"] false] [1],
      nd [.scopeExit [["kept", "spare"]]] [2],
      nd [retStatus 0] []] }

/-! ## Results handed on in another order -/

/-- `relay(n: u64) -> (kept: Box<u64>, spare: u64)`, whose body is
`let (first, second) = split(n: n); return second, first;`. -/
def relayed : Both where
  low := { prog := [
    caller boxT "u64" [.own (lit (u 5))],
    { params := [("n", "u64", .own)], locals := [("first", "u64", .own), ("second", boxT, .own)],
      results := [boxT, "u64"],
      nodes := [
        nd [.call 2 [.own (bare (B "n"))] [] ["first", "second"] false] [1],
        nd [.ret [.leaf (mv (B "second")), .leaf (bare (B "first"))] none] []] },
    { params := [("n", "u64", .own)], results := ["u64", boxT],
      nodes := [nd [.ret [.leaf (bare (B "n")), .leaf (lit (boxed (u 7)))] none] []] }] }
  prog := [
    fn 0 (bnd [] []) [(callTo 1 [litArg] 2, [1], []), step 2, done],
    fn 1 (bnd [valP "n" "u64"] [] [boxT, "u64"])
      [(callTo 2 [copyArg (own "n")] 2, [1], []), (.ret [(.owned, boxT), (.owned, "u64")], [], [])],
    fn 2 (bnd [valP "n" "u64"] [] ["u64", boxT]) [(.ret [(.owned, "u64"), (.owned, boxT)], [], [])]]
  nodes := [[0, 1, 2], [0, 1], [0]]

#eval expectNone "views of a function that hands two results on" relayed.failures
#guard gives relayed.low [boxed (u 7), u 5]

/-! ## Results returned after a self transfer -/

/-- `split(more, count, owner) -> (kept: u64, spare: Box<u64>)`, which
transfers to itself once, with another count, and then returns both. -/
def transferred : Lowered where
  prog := [
    caller "u64" boxT [.own (lit (bool true)), .own (lit (u 3)), .own (lit (boxed (u 9)))],
    { params := [("more", "bool", .own), ("count", "u64", .own), ("owner", boxT, .own)], results := ["u64", boxT],
      nodes := [
        nd [.branch (B "more")] [1, 3],
        nd [.call 1 [.own (lit (bool false)), .own (lit (u 4)), .own (mv (B "owner"))] [] [] true,
          .scopeExit [["more", "count", "owner"]]] [2],
        nd [.transfer 1 3] [],
        nd [.ret [.leaf (bare (B "count")), .leaf (mv (B "owner"))] none] []] }]

#guard gives transferred [u 4, boxed (u 9)]

/-! ## Values of one return that share an owner -/

/-- `f(owner: Box<u64>)`, called with a box of 7, which returns `sources`. -/
def sharing (results : T × T) (sources : List (Src T)) : Lowered where
  prog := [
    caller results.1 results.2 [.own (lit (boxed (u 7)))],
    { params := [("owner", boxT, .own)], results := [results.1, results.2], nodes := [nd [.ret sources none] []] }]

def ownerMoved : Src T := .leaf (mv (B "owner"))
def innerRead : Src T := .leaf (bare (at_ "owner" [.field 0]))

def isAccepted (L : Lowered) : Bool := accepted cells L.pr L.prog

-- The expressions of a return are evaluated in order, so a later one uses no
-- owner an earlier one moved, and may move one an earlier one read.
#guard gives (sharing ("u64", boxT) [innerRead, ownerMoved]) [u 7, boxed (u 7)]
#guard gives (sharing (boxT, boxT) [ownerMoved, .leaf (lit (boxed (u 8)))]) [boxed (u 7), boxed (u 8)]
#guard !isAccepted (sharing (boxT, "u64") [ownerMoved, innerRead])
#guard !isAccepted (sharing (boxT, boxT) [ownerMoved, ownerMoved])

end SeveralResultsTesting
