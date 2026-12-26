import Fixtures.Lowering

/-!
# Conformance cases of chapter 7, transcribed for the model of part L4

Each case is a conformance case, of the manifest or new in the draft's
ledger, written as the bodies chapter 7 judges: its functions' structural
graphs and the events of their nodes. A transcription
keeps every binding, place, consumption, reference, assignment, call and
scope exit of the case, writes a call of a built-in that only builds a value
as that value (`box_new`, `array_filled`, `slots_new` and `slots_from_array`
give the storage the call returns, and a `place_back` that only fills a
window is written as the window it leaves), writes a condition as the Bool
it tests, and writes a built-in `release` as the prelude function it is, a
body that releases its parameter at its end. A probe has no manifest case: it
puts one conclusion of a statement to the machine.

`lake exe runs` checks each case's record, its kind and the rule the model
gives, against its case in the overlay `check-spec-next.py --overlay` writes
(`RunChecks/Ownership.lean`); the `#guard`s here check that the model gives each case the
verdict its record states, that the header summaries of each case's bodies
settle, and that the lowered code of each runs as the record says.
-/

namespace OwnFixture

open Kernel

/-- A transcribed case: the manifest case, its kind under the draft
(`accept`, a run case included, or `reject`), the rules the manifest case
cites, the rule of the first rejection the model gives, and its program. -/
structure Case where
  id : Option String
  kind : String
  oldRules : List String := []
  modelRule : Option String
  low : Lowered

/-- The rule of the first rejection the model gives a case's program. -/
def Case.verdict (c : Case) : Option String :=
  ((checkOwnership cells c.low.pr c.low.prog).head?).map (·.rule)

/-- The program's verdict is the record's, and the record is consistent. -/
def Case.agrees (c : Case) : Bool :=
  c.verdict == c.modelRule && ((c.kind == "reject") == c.modelRule.isSome)

/-- Returning an exit status. -/
def retStatus (n : Nat) : Ev T := .ret (some (.leaf (lit (status n)))) none

/-- Returning unit. -/
def retUnit : Ev T := .ret (some (.leaf (lit .unit))) none

/-- The prelude's `release` at a type: a body that releases its parameter at
its end. -/
def releaseFn (t : T) : Body T :=
  { params := [("value", t, .own)],
    nodes := [nd [.scopeExit [["value"]]] [1], nd [retUnit] []] }

/-- An empty window or storage of capacity `c`. -/
def empty (c : Nat) : Owned := storage 0 c 0 (List.replicate c none)

/-- A full storage of `vs`. -/
def full (vs : List Owned) : Owned := .fullArray vs

/-- An effect row's `reads` entry: reference parameter `x`'s target and the
steps below it. -/
def rowReads (x : String) (s : List RowStep := []) : RowEntry := ⟨.reads, ⟨x, s⟩⟩

/-- An effect row's `writes` entry. -/
def rowWrites (x : String) (s : List RowStep := []) : RowEntry := ⟨.writes, ⟨x, s⟩⟩

/-- The derivation's answer at every node of function `fn` that the places
`p` and `q` are apart (`Query.apart`), asked in either order. -/
def apartBoth (fn : Nat) (p q : RPlace T) : List (Nat × Query T) := [(fn, .apart p q), (fn, .apart q p)]

/-! ## Rejections -/

/-- `move window^` consumes a place reached through a reference [OWN-1]. -/
def viewMove : Case where
  id := some "view1-neg-a-move-of-a-shared-view"
  kind := "reject"
  oldRules := ["OWN-1", "REF-1"]
  modelRule := some "OWN-1"
  low := { prog := [{
    locals := [("count", "u64", .own), ("window", "u64", .ref), ("taken", "u64", .own)],
    nodes := [
      nd [.init "count" (.leaf (lit (u 13)))] [1],
      nd [.formRef "window" (B "count")] [2],
      nd [.init "taken" (.leaf (mv (via "window")))] [3],
      nd [.scopeExit [["count", "window", "taken"]]] [4],
      nd [retStatus 1] []] }] }

/-- `move flag` written on a copy value [OWN-16]. -/
def moveOfCopy : Case where
  id := some "own1-neg-move-of-copy"
  kind := "reject"
  oldRules := ["OWN-1", "FORM-1"]
  modelRule := some "OWN-16"
  low := { prog := [{
    locals := [("flag", "bool", .own), ("dup", "bool", .own)],
    nodes := [
      nd [.init "flag" (.leaf (lit (bool true)))] [1],
      nd [.init "dup" (.leaf (mv (B "flag")))] [2],
      nd [.scopeExit [["flag", "dup"]]] [3],
      nd [retStatus 0] []] }] }

/-- A read of `released.inner.len` after `released` was consumed [OWN-17]. -/
def useAfterRelease : Case where
  id := some "own1-neg-use-after-release"
  kind := "reject"
  oldRules := ["OWN-1", "PRE-1"]
  modelRule := some "OWN-17"
  low := { prog := [{
      locals := [("released", "Box<Slots<u8>>", .own), ("remaining", "u64", .own)],
      nodes := [
        nd [.init "released" (.leaf (lit (boxed (empty 4))))] [1],
        nd [.call 1 [.own (mv (B "released"))] [] none false] [2],
        nd [.init "remaining" (.leaf (bare (at_ "released" [.field 0, .measure Layout.len])))] [3],
        nd [.scopeExit [["released", "remaining"]]] [4],
        nd [retStatus 0] []] },
    releaseFn "Box<Slots<u8>>"] }

/-- A loop body consumes an outer binding and continues [OWN-11]. -/
def carriedOwner : Case where
  id := some "continue-neg-carried-owner"
  kind := "reject"
  oldRules := ["OWN-11"]
  modelRule := some "OWN-11"
  low := { prog := [{
      locals := [("owned", "Box<u64>", .own), ("i", "u64", .own)],
      nodes := [
        nd [.init "owned" (.leaf (lit (boxed (u 1))))] [1],
        nd [.init "i" (.leaf (lit (u 0)))] [2],
        nd [] [3, 5] none (some "i"),
        nd [.call 1 [.own (mv (B "owned"))] [] none false] [4],
        nd [] [] (some 2),
        nd [.scopeExit [["owned", "i"]]] [6],
        nd [retStatus 0] []] },
    { params := [("value", "Box<u64>", .own)],
      nodes := [nd [.scopeExit [["value"]]] [1], nd [retUnit] []] }] }

/-- The arms of an `if` leave `c` live on one edge and dead on the other
[LIV-1]. -/
def branchesDisagree : Case where
  id := some "liv1-neg-branches-disagree-on-liveness"
  kind := "reject"
  oldRules := ["LIV-1", "OWN-1"]
  modelRule := some "LIV-1"
  low := { prog := [{
      locals := [("c", "Slots<u8>", .own), ("flag", "u64", .own), ("taken", "u64", .own),
        ("cond", "bool", .own)],
      nodes := [
        nd [.init "c" (.leaf (lit (full (List.replicate 4 (.int 8 false 0)))))] [1],
        nd [.init "flag" (.leaf (lit (u 1)))] [2],
        nd [.init "taken" (.leaf (lit (u 0)))] [3],
        nd [.init "cond" (.leaf (lit (bool true)))] [4],
        nd [.branch (B "cond")] [5, 6],
        nd [.call 1 [.own (mv (B "c"))] [] (some "taken") false] [7],
        nd [.assign (B "taken") (.leaf (lit (u 7))), .scopeExit []] [7],
        nd [.scopeExit [["c", "flag", "taken", "cond"]]] [8],
        nd [retStatus 0] []] },
    { params := [("cell", "Slots<u8>", .own)], locals := [("n", "u64", .own)], result := some "u64",
      nodes := [
        nd [.init "n" (.leaf (bare (at_ "cell" [.measure Layout.len])))] [1],
        nd [.scopeExit [["cell"]]] [2],
        nd [.ret (some (.leaf (bare (B "n")))) none] []] }] }

/-- `release::<Ticket>` of a type that lacks drop: its parameter is live on
the edge leaving its scope [PROV-6]. The source of this program,
`pre1-neg-release-linear`, is refused before its ownership is judged, since
`release` bounds its parameter by drop [FN-2]. -/
def releaseLinear : Case where
  id := none
  kind := "reject"
  modelRule := some "PROV-6"
  low := { prog := [{
      locals := [("ticket", "Ticket", .own)],
      nodes := [
        nd [.init "ticket" (.agg false 0 [lit (u 7)])] [1],
        nd [.call 1 [.own (mv (B "ticket"))] [] none false] [2],
        nd [.scopeExit [["ticket"]]] [3],
        nd [retStatus 0] []] },
    releaseFn "Ticket"] }

/-- `move chunk.page` leaves `chunk.tickets`, whose type lacks drop [PROV-7];
the case's `Token` is the fixtures' `Ticket`. -/
def partiallyConsumed : Case where
  id := some "prov6-neg-linear-value-partially-consumed"
  kind := "reject"
  oldRules := ["PROV-6", "OWN-1", "WIN-3"]
  modelRule := some "PROV-7"
  low := { prog := [{
    locals := [("run", "Slots<u8>", .own), ("tickets", "Slots<Ticket>", .own), ("chunk", "Chunk", .own),
      ("page", "Slots<u8>", .own)],
    nodes := [
      nd [.init "run" (.leaf (lit (full (List.replicate 4 (.int 8 false 0)))))] [1],
      nd [.init "tickets" (.leaf (lit (empty 2)))] [2],
      nd [.init "chunk" (.agg false 0 [mv (B "run"), mv (B "tickets")])] [3],
      nd [.init "page" (.leaf (mv (at_ "chunk" [.field 0]))), .scopeExit []] [4],
      nd [.scopeExit [["run", "tickets", "chunk", "page"]]] [5],
      nd [retStatus 0] []] }] }

/-- `move r[0]` out of a window slot [WIN-3]. -/
def slotMove : Case where
  id := some "win3-neg-move-out-of-window-slot"
  kind := "reject"
  oldRules := ["WIN-3", "OWN-1"]
  modelRule := some "WIN-3"
  low := { prog := [{
    locals := [("r", "Slots<Box<u64>>", .own), ("taken", "Box<u64>", .own)],
    nodes := [
      nd [.init "r" (.leaf (lit (storage 1 2 0 [some (boxed (u 4)), none])))] [1],
      nd [.init "taken" (.leaf (mv (at_ "r" [.index "Slots<Box<u64>>" 0]))), .scopeExit []] [2],
      nd [.scopeExit [["r", "taken"]]] [3],
      nd [retStatus 0] []] }] }

/-- `set first = move second` over a live place whose type lacks drop
[WIN-4]; the case's `Token` is the fixtures' `Ticket`. -/
def overwriteLinear : Case where
  id := some "win3-neg-overwrite-linear-place"
  kind := "reject"
  oldRules := ["WIN-3", "PROV-6", "SET-1"]
  modelRule := some "WIN-4"
  low := { prog := [{
    locals := [("first", "Ticket", .own), ("second", "Ticket", .own), ("v", "u64", .own)],
    nodes := [
      nd [.init "first" (.agg false 0 [lit (u 1)])] [1],
      nd [.init "second" (.agg false 0 [lit (u 2)])] [2],
      nd [.assign (B "first") (.leaf (mv (B "second"))), .scopeExit []] [3],
      nd [.destructure (mv (B "first")) [("v", 0)] []] [4],
      nd [.scopeExit [["first", "second", "v"]]] [5],
      nd [retStatus 0] []] }] }

/-- `&p` where `p` is a reference variable [REF-1]. -/
def refToRef : Case where
  id := some "ref1-neg-reference-to-reference-variable"
  kind := "reject"
  oldRules := ["REF-1"]
  modelRule := some "REF-1"
  low := { prog := [{
    locals := [("a", "u64", .own), ("p", "u64", .ref), ("q", "u64", .ref), ("seen", "u64", .own)],
    nodes := [
      nd [.init "a" (.leaf (lit (u 5)))] [1],
      nd [.formRef "p" (B "a")] [2],
      nd [.formRef "q" (B "p")] [3],
      nd [.init "seen" (.leaf (bare (via "q")))] [4],
      nd [.scopeExit [["a", "p", "q", "seen"]]] [5],
      nd [retStatus 0] []] }] }

/-- `p^` after the owner of its path was consumed [REF-2]. -/
def useAfterMove : Case where
  id := some "ref2-neg-use-after-move"
  kind := "reject"
  oldRules := ["REF-2", "OWN-1"]
  modelRule := some "REF-2"
  low := { prog := [{
    locals := [("values", "Array<u64>", .own), ("v", "Owner", .own), ("p", "u64", .ref),
      ("w", "Owner", .own), ("seen", "u64", .own)],
    nodes := [
      nd [.init "values" (.leaf (lit (full [u 6, u 6, u 6, u 6])))] [1],
      nd [.init "v" (.agg false 0 [bare (B "values")])] [2],
      nd [.formRef "p" (at_ "v" [.field 0, .index "Array<u64>" 1])] [3],
      nd [.init "w" (.leaf (mv (B "v")))] [4],
      nd [.init "seen" (.leaf (bare (via "p")))] [5],
      nd [.scopeExit [["values", "v", "p", "w", "seen"]]] [6],
      nd [retStatus 0] []] }] }

/-- `return &x` [REF-3]. -/
def dangle : Case where
  id := some "reject-own10-dangle"
  kind := "reject"
  oldRules := ["REF-3", "FN-1"]
  modelRule := some "REF-3"
  low := { prog := [
    { nodes := [nd [retStatus 0] []] },
    { params := [("x", "u64", .own)], nodes := [nd [.ret none (some (B "x"))] []] }] }

/-- `&p^[lo..hi]` with neither bound proved [REF-4]. -/
def pagedRangeBound : Case where
  id := some "ref4-neg-paged-range-bound"
  kind := "reject"
  oldRules := ["REF-4"]
  modelRule := some "REF-4"
  low := { prog := [
    { nodes := [nd [retStatus 0] []] },
    { params := [("p", "Paged<u64>", .ref), ("lo", "u64", .own), ("hi", "u64", .own)],
      locals := [("run", "Run<u64>", .ref), ("n", "u64", .own)],
      syms := [(100, "lo"), (101, "hi")],
      nodes := [
        nd [.formRange "run" (via "p") 100 101] [1],
        nd [.init "n" (.leaf (bare (via "run" [.measure Layout.len])))] [2],
        nd [.ret (some (.leaf (bare (B "n")))) none] []] }] }

/-! ## Acceptances -/

/-- `release::<Box<Slots<u8>>>(value: move released)` [OWN-1, PROV-6,
STOR-3]. -/
def releaseBox : Case where
  id := some "pre1-pos-release-box"
  kind := "accept"
  oldRules := ["PRE-1", "PROV-6", "OWN-1", "STOR-3"]
  modelRule := none
  low := { prog := [{
      locals := [("released", "Box<Slots<u8>>", .own)],
      nodes := [
        nd [.init "released" (.leaf (lit (boxed (storage 1 4 0 [some (.int 8 false 7), none, none, none]))))] [1],
        nd [.call 1 [.own (mv (B "released"))] [] none false] [2],
        nd [.scopeExit [["released"]]] [3],
        nd [retStatus 0] []] },
    releaseFn "Box<Slots<u8>>"] }

/-- `consume(buf: move b)` [OWN-16]. -/
def affineCall : Case where
  id := some "own1-pos-explicit-affine-call"
  kind := "accept"
  oldRules := ["OWN-1", "FN-1"]
  modelRule := none
  low := { prog := [{
      locals := [("b", "Slots<u8>", .own)],
      nodes := [
        nd [.init "b" (.leaf (lit (storage 1 1 0 [some (.int 8 false 0)])))] [1],
        nd [.call 1 [.own (mv (B "b"))] [] none false] [2],
        nd [.scopeExit [["b"]]] [3],
        nd [retStatus 0] []] },
    { params := [("buf", "Slots<u8>", .own)],
      nodes := [nd [.scopeExit [["buf"]]] [1], nd [retUnit] []] }] }

/-- A whole assignment revives a consumed binding [OWN-17]. -/
def revives : Case where
  id := some "own17-pos-a-whole-assignment-revives-a-dead-binding"
  kind := "accept"
  modelRule := none
  low := { prog := [{
      locals := [("token", "Token", .own), ("first", "u64", .own), ("second", "u64", .own)],
      nodes := [
        nd [.init "token" (.agg false 0 [lit (u 1)])] [1],
        nd [.call 1 [.own (mv (B "token"))] [] (some "first") false] [2],
        nd [.assign (B "token") (.agg false 0 [lit (u 2)])] [3],
        nd [.call 1 [.own (mv (B "token"))] [] (some "second") false] [4],
        nd [.scopeExit [["token", "first", "second"]]] [5],
        nd [retStatus 0] []] },
    { params := [("token", "Token", .own)], locals := [("value", "u64", .own)], result := some "u64",
      nodes := [
        nd [.destructure (mv (B "token")) [("value", 0)] []] [1],
        nd [.ret (some (.leaf (bare (B "value")))) none] []] }] }

/-- A loop body consumes an outer binding and reinitializes it before the
backedge [OWN-11, LIV-1]; the counted loop's test is the Bool `more`, which
the body clears, so the run takes one iteration. -/
def loopRestores : Case where
  id := some "liv1-pos-loop-moves-and-restores-an-outer-binding"
  kind := "accept"
  oldRules := ["LIV-1", "OWN-11", "SET-1"]
  modelRule := none
  low := { prog := [{
      locals := [("c", "Slots<u8>", .own), ("i", "u64", .own), ("more", "bool", .own),
        ("taken", "u64", .own), ("values", "Array<u8>", .own)],
      nodes := [
        nd [.init "c" (.leaf (lit (full (List.replicate 4 (.int 8 false 0)))))] [1],
        nd [.init "i" (.leaf (lit (u 0)))] [2],
        nd [.init "more" (.leaf (lit (bool true)))] [3],
        nd [.branch (B "more")] [4, 8] none (some "i"),
        nd [.call 1 [.own (mv (B "c"))] [] (some "taken") false] [5],
        nd [.init "values" (.leaf (lit (full (List.replicate 4 (.int 8 false 0)))))] [6],
        nd [.assign (B "c") (.leaf (lit (full (List.replicate 4 (.int 8 false 0)))))] [7],
        nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit [["taken", "values"]]] [] (some 3),
        nd [.scopeExit [["c", "i", "more"]]] [9],
        nd [retStatus 0] []] },
    { params := [("cell", "Slots<u8>", .own)], locals := [("n", "u64", .own)], result := some "u64",
      nodes := [
        nd [.init "n" (.leaf (bare (at_ "cell" [.measure Layout.len])))] [1],
        nd [.scopeExit [["cell"]]] [2],
        nd [.ret (some (.leaf (bare (B "n")))) none] []] }] }

/-- `set left = move right` releases the old value [WIN-3, WIN-4]. -/
def setReleasesOld : Case where
  id := some "win3-pos-affine-set-target-releases-old-value"
  kind := "accept"
  oldRules := ["WIN-3", "SET-1"]
  modelRule := none
  low := { prog := [{
    locals := [("left", "Cell", .own), ("right", "Cell", .own)],
    nodes := [
      nd [.init "left" (.agg false 0 [lit (u 1)])] [1],
      nd [.init "right" (.agg false 0 [lit (u 2)])] [2],
      nd [.assign (B "left") (.leaf (mv (B "right"))), .scopeExit []] [3],
      nd [.scopeExit [["left", "right"]]] [4],
      nd [retStatus 0] []] }] }

/-- `move holder.bytes` consumes the owner and leaves no part [WIN-3,
PROV-7]. -/
def fieldMove : Case where
  id := some "type10-pos-owned-bytes-field-test-undecided"
  kind := "accept"
  oldRules := ["TYPE-10", "WIN-3"]
  modelRule := none
  low := { prog := [{
    locals := [("value", "Box<u64>", .own), ("holder", "Holder", .own), ("recovered", "Box<u64>", .own),
      ("number", "u64", .own)],
    nodes := [
      nd [.init "value" (.leaf (lit (boxed (u 17))))] [1],
      nd [.init "holder" (.agg false 0 [mv (B "value")])] [2],
      nd [.init "recovered" (.leaf (mv (at_ "holder" [.field 0]))), .scopeExit []] [3],
      nd [.init "number" (.leaf (bare (at_ "recovered" [.field 0])))] [4],
      nd [.scopeExit [["value", "holder", "recovered", "number"]]] [5],
      nd [retStatus 42] []] }] }

/-- A write of `a[1]` keeps a reference to `a[1]` valid, and it reads the new
content [REF-2]; SKELETON's F5, first half. The case is the ledger's, whose
manifest twin also tests a value the basis decides [OP-5]. -/
def contentWrite : Case where
  id := some "ref2-pos-content-write-keeps-validity-test-deleted"
  kind := "accept"
  modelRule := none
  low := { prog := [{
    locals := [("a", "Array<u64>", .own), ("p", "u64", .ref), ("seen", "u64", .own)],
    nodes := [
      nd [.init "a" (.leaf (lit (full [u 0, u 0, u 0, u 0])))] [1],
      nd [.formRef "p" (at_ "a" [.index "Array<u64>" 1])] [2],
      nd [.assign (at_ "a" [.index "Array<u64>" 1]) (.leaf (lit (u 8))), .scopeExit []] [3],
      nd [.init "seen" (.leaf (bare (via "p")))] [4],
      nd [.scopeExit [["a", "p", "seen"]]] [5],
      nd [retStatus 0] []] }] }

/-- `&values[0..2]`, then a write and a read through it [REF-4]. -/
def arrayView : Case where
  id := some "view1-pos-array-view-domain-1"
  kind := "accept"
  oldRules := ["REF-4", "SET-1", "OP-4"]
  modelRule := none
  low := {
    prog := [{
      locals := [("values", "Array<u8>", .own), ("view", "Range<u8>", .ref), ("seen", "u8", .own)],
      nodes := [
        nd [.init "values" (.leaf (lit (full [.int 8 false 0, .int 8 false 0])))] [1],
        nd [.formRange "view" (B "values") 0 2] [2],
        nd [.assign (via "view" [.index "Range<u8>" 0]) (.leaf (lit (.int 8 false 1))), .scopeExit []] [3],
        nd [.init "seen" (.leaf (bare (via "view" [.index "Range<u8>" 0])))] [4],
        nd [.scopeExit [["values", "view", "seen"]]] [5],
        nd [retStatus 0] []] }],
    facts := [(0, .le 0 2), (0, .leLen 2 (B "values"))] }

/-- Two references to one binding, both read [REF-1]. -/
def twoReads : Case where
  id := some "x-borrow-two-shared-reads-run"
  kind := "accept"
  oldRules := ["REF-1", "TYPE-7", "EFF-5"]
  modelRule := none
  low := { prog := [{
    locals := [("a", "u64", .own), ("s1", "u64", .ref), ("s2", "u64", .ref), ("sum", "u64", .own)],
    nodes := [
      nd [.init "a" (.leaf (lit (u 7)))] [1],
      nd [.formRef "s1" (B "a")] [2],
      nd [.formRef "s2" (B "a")] [3],
      nd [.read (via "s1"), .read (via "s2"), .init "sum" (.leaf (lit (u 14)))] [4],
      nd [.scopeExit [["a", "s1", "s2", "sum"]]] [5],
      nd [retStatus 14] []] }] }

/-- A helper returns an owned value read through a range reference, and the
caller formed the range [REF-3]; the callee's reference parameter leaves
scope at its return. -/
def indexResult : Case where
  id := some "ref3-pos-index-result"
  kind := "accept"
  oldRules := ["REF-3", "REF-4", "EFF-1"]
  modelRule := none
  low := {
    prog := [{
      locals := [("a", "Array<u64>", .own), ("part", "Range<u64>", .ref), ("seen", "u64", .own)],
      nodes := [
        nd [.init "a" (.leaf (lit (full [u 6, u 6, u 6, u 6])))] [1],
        nd [.formRange "part" (B "a") 0 4] [2],
        nd [.call 1 [.ref (via "part")] [] (some "seen") false] [3],
        nd [.scopeExit [["a", "part", "seen"]]] [4],
        nd [retStatus 0] []] },
    { params := [("values", "Range<u64>", .ref)], locals := [("first", "u64", .own)], result := some "u64",
      row := [rowReads "values"],
      nodes := [
        nd [.init "first" (.leaf (bare (via "values" [.index "Range<u64>" 0])))] [1],
        nd [.ret (some (.leaf (bare (B "first")))) none] []] }],
    facts := [(0, .le 0 4), (0, .leLen 4 (B "a"))] }

/-- `helper(frame: &object, other: &object)` whose row writes only
`other.value` [OWN-7]; its contract's read of `frame^.marker` is no entry of
its row, so `frame` is reached by no entry. -/
def disjointFields : Case where
  id := some "eff5-pos-contract-disjoint-fields"
  kind := "accept"
  oldRules := ["EFF-5", "OWN-7", "EFF-2", "FN-8", "FN-9"]
  modelRule := none
  low := { prog := [{
      locals := [("object", "Pair", .own)],
      nodes := [
        nd [.init "object" (.agg false 0 [lit (u 0), lit (u 0)])] [1],
        nd [.call 1 [.ref (B "object"), .ref (B "object")] [at_ "object" [.field 1]] none false] [2],
        nd [.scopeExit [["object"]]] [3],
        nd [retUnit] []] },
    { params := [("frame", "Pair", .ref), ("other", "Pair", .ref)], row := [rowWrites "other" [.field 1]],
      nodes := [
        nd [.assign (via "other" [.field 1]) (.leaf (lit (u 1))), .scopeExit []] [1],
        nd [retUnit] []] }] }

/-- `set rows^[j] = …` beside a read of `rows^[i][k]`, `i < j` proved
[OWN-7]. -/
def disjointIndexWrite : Case where
  id := some "ent5-pos-disjoint-symbolic-index-write"
  kind := "accept"
  oldRules := ["ENT-5", "OWN-7", "OP-4"]
  modelRule := none
  low := {
    prog := [
      { nodes := [nd [retStatus 0] []] },
      { params := [("rows", "Range<Slots<u8>>", .ref), ("i", "u64", .own), ("j", "u64", .own), ("k", "u64", .own)],
        locals := [("value", "u8", .own)], row := [rowWrites "rows"],
        syms := [(100, "i"), (101, "j"), (102, "k")],
        nodes := [
          nd [.assign (via "rows" [.index "Range<Slots<u8>>" 101]) (.leaf (lit (empty 8))), .scopeExit []] [1],
          nd [.init "value" (.leaf (bare (via "rows" [.index "Range<Slots<u8>>" 100, .index "Slots<u8>" 102])))] [2],
          nd [.ret (some (.leaf (bare (B "value")))) none] []] }],
    facts := [(1, .lt 100 101)] }

/-- A guaranteed self transfer of `exchange`, whose `spare` and `empty` are
released before the transfer [FN-10, STOR-3]; the case's other functions are
left out, and its count is the Bool `more`, so the transfer runs once. -/
def selfTransfer : Case where
  id := some "fn10-pos-self-transfer"
  kind := "accept"
  oldRules := ["FN-10", "FN-6", "STOR-3", "REF-1"]
  modelRule := none
  low := { prog := [{
      locals := [("left", "Box<u64>", .own), ("right", "Box<u64>", .own), ("seen", "u64", .own)],
      nodes := [
        nd [.init "left" (.leaf (lit (boxed (u 2))))] [1],
        nd [.init "right" (.leaf (lit (boxed (u 8))))] [2],
        nd [.call 1 [.own (lit (bool true)), .own (mv (B "left")), .own (mv (B "right"))] [] (some "seen") false] [3],
        nd [.scopeExit [["left", "right", "seen"]]] [4],
        nd [retStatus 0] []] },
    { params := [("more", "bool", .own), ("left", "Box<u64>", .own), ("right", "Box<u64>", .own)],
      locals := [("spare", "Box<u64>", .own), ("empty", "Token", .own), ("observed", "Token", .ref),
        ("high", "u64", .own)],
      result := some "u64",
      nodes := [
        nd [.branch (B "more")] [1, 6],
        nd [.init "spare" (.leaf (lit (boxed (u 1))))] [2],
        nd [.init "empty" (.agg false 0 [lit (u 1)])] [3],
        nd [.formRef "observed" (B "empty")] [4],
        nd [.call 1 [.own (lit (bool false)), .own (mv (B "right")), .own (mv (B "left"))] [] none true,
          .scopeExit [["spare", "empty", "observed"], ["more", "left", "right"]]] [5],
        nd [.transfer 1 3] [],
        nd [.init "high" (.leaf (bare (at_ "left" [.field 0])))] [7],
        nd [.scopeExit [["more", "left", "right"]]] [8],
        nd [.ret (some (.leaf (bare (B "high")))) none] []] }] }

/-- The guaranteed self transfer of `sum`, whose reference parameter `bytes`
is a range: the transfer passes a reference on as the same parameter
[FN-10, REF-1]. The case's other functions are left out, its count is the
Bool `more`, so the transfer runs once, the transfer passes `bytes` itself
in place of the range `rest` the case forms over it, and the last call reads
the first element in place of the sum. -/
def selfTransferRange : Case where
  id := some "fn10-pos-self-transfer"
  kind := "accept"
  oldRules := ["FN-10", "FN-6", "STOR-3", "REF-1"]
  modelRule := none
  low := {
    prog := [{
        locals := [("bytes", "Array<u8>", .own), ("total", "u8", .own)],
        nodes := [
          nd [.init "bytes" (.leaf (lit (full [.int 8 false 3, .int 8 false 3, .int 8 false 3,
            .int 8 false 3])))] [1],
          nd [.call 1 [.own (lit (bool true)), .ref (at_ "bytes" [.range "Array<u8>" 0 4])] [] (some "total")
            false] [2],
          nd [.scopeExit [["bytes", "total"]]] [3],
          nd [retStatus 0] []] },
      { params := [("more", "bool", .own), ("bytes", "Range<u8>", .ref)],
        locals := [("first", "u8", .own)], result := some "u8", row := [rowReads "bytes"],
        nodes := [
          nd [.branch (B "more")] [1, 3],
          nd [.call 1 [.own (lit (bool false)), .ref (via "bytes")] [] none true,
            .scopeExit [["more", "bytes"]]] [2],
          nd [.transfer 1 2] [],
          nd [.init "first" (.leaf (bare (via "bytes" [.index "Range<u8>" 0])))] [4],
          nd [.scopeExit [["more", "bytes"]]] [5],
          nd [.ret (some (.leaf (bare (B "first")))) none] []] }],
    facts := [(0, .le 0 4), (0, .leLen 4 (B "bytes"))] }

/-! ## Probes -/

/-- SKELETON's F5, second half: a write of a proper prefix `s.a` of a
reference's path `s.a.x` ends the reference [REF-2]. -/
def prefixWrite : Case where
  id := none
  kind := "reject"
  modelRule := some "REF-2"
  low := { prog := [{
    locals := [("s", "Outer", .own), ("r", "u64", .ref), ("seen", "u64", .own)],
    nodes := [
      nd [.init "s" (.agg false 0 [lit (strct [u 1]), lit (u 2)])] [1],
      nd [.formRef "r" (at_ "s" [.field 0, .field 0])] [2],
      nd [.assign (at_ "s" [.field 0]) (.agg false 0 [lit (u 3)]), .scopeExit []] [3],
      nd [.init "seen" (.leaf (bare (via "r")))] [4],
      nd [.scopeExit [["s", "r", "seen"]]] [5],
      nd [retStatus 0] []] }] }

/-- Two handles moved into a ring whose `head` is 1, and the release of the
ring at its scope exit; and, with `shared`, the same ring as the state of a
shared object, released at that object's end of life [STOR-3]. -/
def ringRelease (shared : Bool) : Case where
  id := none
  kind := "accept"
  modelRule := none
  low := { prog := [{
    locals := [("x1", "Shared", .own), ("x2", "Shared", .own), ("slots", "RingSlots", .own),
      ("r", "Ring<Shared>", .own), ("holder", "Shared<Ring<Shared>>", .own)],
    nodes := [
      nd [.share "x1" (.leaf (lit (u 0))) "u64"] [1],
      nd [.share "x2" (.leaf (lit (u 0))) "u64"] [2],
      nd [.init "slots" (.agg false 0 [mv (B "x1"), mv (B "x2")])] [3],
      nd [.init "r" (.agg false 0 [lit (u 2), lit (u 2), lit (u 1), mv (B "slots")])] [4],
      if shared then nd [.share "holder" (.leaf (mv (B "r"))) "Ring<Shared>"] [5]
      else nd [] [5],
      nd [.scopeExit [if shared then ["x1", "x2", "slots", "r", "holder"] else ["x1", "x2", "slots", "r"]]] [6],
      nd [retStatus 0] []] }] }

/-- A window of two elements read at offset 0, proved below its `len`
[WIN-1]. -/
def liveSlot : Case where
  id := none
  kind := "accept"
  modelRule := none
  low := {
    prog := [{
    locals := [("s", "Slots<u64>", .own), ("x", "u64", .own)],
    nodes := [
      nd [.init "s" (.leaf (lit (full [u 1, u 2])))] [1],
      nd [.init "x" (.leaf (bare (at_ "s" [.index "Slots<u64>" 0])))] [2],
      nd [.scopeExit [["s", "x"]]] [3],
      nd [retStatus 0] []] }],
    facts := [(0, .ltLen 0 (B "s"))] }

/-- A removal of the last element, then a read of the slot it emptied, with
the fact `1 < s.len` the removal made false [WIN-1]. -/
def holeRead : Case where
  id := none
  kind := "accept"
  modelRule := none
  low := {
    prog := [{
    locals := [("s", "Slots<u64>", .own), ("y", "u64", .own), ("x", "u64", .own)],
    nodes := [
      nd [.init "s" (.leaf (lit (full [u 1, u 2])))] [1],
      nd [.pop (B "s") "y"] [2],
      nd [.init "x" (.leaf (bare (at_ "s" [.index "Slots<u64>" 1])))] [3],
      nd [.scopeExit [["s", "y", "x"]]] [4],
      nd [retStatus 0] []] }],
    facts := [(0, .ltLen 1 (B "s"))] }

/-- A handle used bare, so two bindings hold it [OWN-16]. -/
def duplicatedHandle : Case where
  id := none
  kind := "reject"
  modelRule := some "OWN-16"
  low := { prog := [{
    locals := [("a", "Shared", .own), ("b", "Shared", .own)],
    nodes := [
      nd [.share "a" (.leaf (lit (u 0))) "u64"] [1],
      nd [.init "b" (.leaf (bare (B "a")))] [2],
      nd [.scopeExit [["a", "b"]]] [3],
      nd [retStatus 0] []] }] }

/-- The arms of an `if` leave `owned` live on one edge and dead on the other,
and both edges enter a loop's head directly [LIV-1, OWN-11]; the run takes the
edge that leaves it live, so the scope exit the joined liveness gives does not
release it. -/
def loopEntryDisagrees : Case where
  id := none
  kind := "reject"
  modelRule := some "LIV-1"
  low := { prog := [{
      locals := [("owned", "Box<u64>", .own), ("cond", "bool", .own), ("again", "bool", .own)],
      nodes := [
        nd [.init "owned" (.leaf (lit (boxed (u 1))))] [1],
        nd [.init "cond" (.leaf (lit (bool false)))] [2],
        nd [.init "again" (.leaf (lit (bool false)))] [3],
        nd [.branch (B "cond")] [4, 5],
        nd [.call 1 [.own (mv (B "owned"))] [] none false] [5],
        nd [.branch (B "again")] [6, 7],
        nd [] [] (some 5),
        nd [.scopeExit [["owned", "cond", "again"]]] [8],
        nd [retStatus 0] []] },
    releaseFn "Box<u64>"] }

/-- `&a[0..2]` formed as a call's argument with `2 <= a.len` not proved
[REF-4]: a formation written as an argument is checked as every formation is. -/
def rangeArgUnproved : Case where
  id := none
  kind := "reject"
  modelRule := some "REF-4"
  low := {
    prog := [{
      locals := [("a", "Array<u64>", .own)],
      nodes := [
        nd [.init "a" (.leaf (lit (full [u 6, u 6])))] [1],
        nd [.call 1 [.ref (at_ "a" [.range "Array<u64>" 0 2])] [] none false] [2],
        nd [.scopeExit [["a"]]] [3],
        nd [retStatus 0] []] },
    { params := [("values", "Range<u64>", .ref)], nodes := [nd [retUnit] []] }],
    facts := [(0, .le 0 2)] }

/-- The callee of an atomic update: it releases its second argument and
returns its first. -/
def keepFirst : Body T :=
  { params := [("old", "Box<u64>", .own), ("more", "Box<u64>", .own)], result := some "Box<u64>",
    nodes := [
      nd [.scopeExit [["more"]]] [1],
      nd [.ret (some (.leaf (mv (B "old")))) none] []] }

/-- `set cell = keep_first(move cell, move extra)`, an atomic update whose
other argument is consumed [OP-12, OWN-1]; then `cell.inner` is read. -/
def updateRuns : Case where
  id := none
  kind := "accept"
  modelRule := none
  low := { prog := [{
      locals := [("cell", "Box<u64>", .own), ("extra", "Box<u64>", .own), ("seen", "u64", .own)],
      nodes := [
        nd [.init "cell" (.leaf (lit (boxed (u 1))))] [1],
        nd [.init "extra" (.leaf (lit (boxed (u 2))))] [2],
        nd [.update (B "cell") 1 [.own (mv (B "extra"))] []] [3],
        nd [.init "seen" (.leaf (bare (at_ "cell" [.field 0])))] [4],
        nd [.scopeExit [["cell", "extra", "seen"]]] [5],
        nd [retStatus 0] []] },
    keepFirst] }

/-- The same update, then a read of `extra`, which the update's argument
consumed [OWN-17]. -/
def updateConsumesArg : Case where
  id := none
  kind := "reject"
  modelRule := some "OWN-17"
  low := { prog := [{
      locals := [("cell", "Box<u64>", .own), ("extra", "Box<u64>", .own), ("seen", "u64", .own)],
      nodes := [
        nd [.init "cell" (.leaf (lit (boxed (u 1))))] [1],
        nd [.init "extra" (.leaf (lit (boxed (u 2))))] [2],
        nd [.update (B "cell") 1 [.own (mv (B "extra"))] []] [3],
        nd [.init "seen" (.leaf (bare (at_ "extra" [.field 0])))] [4],
        nd [.scopeExit [["cell", "extra", "seen"]]] [5],
        nd [retStatus 0] []] },
    keepFirst] }

/-- `set n = add(n, n)` on a copy target: its first argument reads the
target, as its spelling does [OP-12], so its other argument may read it too. -/
def updateCopy : Case where
  id := none
  kind := "accept"
  modelRule := none
  low := { prog := [{
      locals := [("n", "u64", .own), ("seen", "u64", .own)],
      nodes := [
        nd [.init "n" (.leaf (lit (u 3)))] [1],
        nd [.update (B "n") 1 [.own (bare (B "n"))] []] [2],
        nd [.init "seen" (.leaf (bare (B "n")))] [3],
        nd [.scopeExit [["n", "seen"]]] [4],
        nd [retStatus 0] []] },
    { params := [("a", "u64", .own), ("b", "u64", .own)], result := some "u64",
      nodes := [nd [.ret (some (.leaf (bare (B "a")))) none] []] }] }

/-- `bump(&o)`, whose body is `set r^.0 = keep(move r^.0)`, an atomic update
through a reference parameter of a part whose type has no copy [OP-12,
REF-1]: while the update's callee runs, the caller's `o` holds no value at
`o.0`. -/
def updateThroughParam : Case where
  id := none
  kind := "accept"
  modelRule := none
  low := { prog := [{
      locals := [("o", "Outer", .own)],
      nodes := [
        nd [.init "o" (.leaf (lit (strct [strct [u 1], u 2])))] [1],
        nd [.call 1 [.ref (B "o")] [at_ "o" [.field 0]] none false] [2],
        nd [.scopeExit [["o"]]] [3],
        nd [retStatus 0] []] },
    { params := [("r", "Outer", .ref)], row := [rowWrites "r" [.field 0]],
      nodes := [
        nd [.update (via "r" [.field 0]) 2 [] []] [1],
        nd [retUnit] []] },
    { params := [("old", "Inner", .own)], result := some "Inner",
      nodes := [nd [.ret (some (.leaf (mv (B "old")))) none] []] }] }

/-! ## Calls that pass references on -/

/-- `f(&o)`, whose body forms `s = &r^.0` and then rebinds its reference
parameter `r = &local` to a local of the same type [REF-1]: `s` still names
`o.0`, the place the parameter named on entry. -/
def rebindParam : Case where
  id := none
  kind := "accept"
  modelRule := none
  low := { prog := [{
      locals := [("o", "Outer", .own)],
      nodes := [
        nd [.init "o" (.leaf (lit (strct [strct [u 1], u 2])))] [1],
        nd [.call 1 [.ref (B "o")] [] none false] [2],
        nd [.scopeExit [["o"]]] [3],
        nd [retStatus 0] []] },
    { params := [("r", "Outer", .ref)], locals := [("local", "Outer", .own), ("s", "Inner", .ref)],
      row := [rowReads "r"],
      nodes := [
        nd [.formRef "s" (via "r" [.field 0])] [1],
        nd [.init "local" (.leaf (lit (strct [strct [u 3], u 4])))] [2],
        nd [.formRef "r" (B "local")] [3],
        nd [.scopeExit [["local", "s"]]] [4],
        nd [retUnit] []] }] }

/-- `f(&w, &w[1])` on a window of two, where `f(p, r)` assigns a window of
length 1 through `p^` and never reaches `r` [EFF-5]: the call compares only
the paths the callee's row names. -/
def paramUnderParam : Case where
  id := none
  kind := "accept"
  modelRule := none
  low := { prog := [{
      locals := [("w", "Slots<u64>", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (full [u 1, u 2])))] [1],
        nd [.call 1 [.ref (B "w"), .ref (at_ "w" [.index "Slots<u64>" 1])] [B "w"] none false] [2],
        nd [.scopeExit [["w"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", "Slots<u64>", .ref), ("r", "u64", .ref)], row := [rowWrites "p"],
      nodes := [
        nd [.assign (via "p") (.leaf (lit (storage 1 2 0 [some (u 1), none]))), .scopeExit []] [1],
        nd [retUnit] []] }] }

/-- `step(true, &x, &y)`, whose body copies `src^.0` into `dst^.0` and
transfers to `step(false, &dst^, &src^)`, the two reference parameters
exchanged [FN-10, EFF-5]. Its row writes both, since the transfer passes
`&src^` as the written `dst` [EFF-2], and the transfer's node answers that
the two are apart (`Query.apart`). -/
def exchangeTransfer : Case where
  id := none
  kind := "accept"
  modelRule := none
  low := {
    prog := [{
      locals := [("x", "Pair", .own), ("y", "Pair", .own)],
      nodes := [
        nd [.init "x" (.agg false 0 [lit (u 1), lit (u 2)])] [1],
        nd [.init "y" (.agg false 0 [lit (u 3), lit (u 4)])] [2],
        nd [.call 1 [.own (lit (bool true)), .ref (B "x"), .ref (B "y")] [B "x", B "y"] none false] [3],
        nd [.scopeExit [["x", "y"]]] [4],
        nd [retStatus 0] []] },
    { params := [("more", "bool", .own), ("src", "Pair", .ref), ("dst", "Pair", .ref)],
      locals := [("v", "u64", .own)], row := [rowWrites "src", rowWrites "dst"],
      nodes := [
        nd [.branch (B "more")] [1, 5],
        nd [.init "v" (.leaf (bare (via "src" [.field 0])))] [2],
        nd [.assign (via "dst" [.field 0]) (.leaf (bare (B "v"))), .scopeExit []] [3],
        nd [.call 1 [.own (lit (bool false)), .ref (via "dst"), .ref (via "src")] [via "dst", via "src"] none true,
          .scopeExit [["v"], ["more", "src", "dst"]]] [4],
        nd [.transfer 1 3] [],
        nd [.scopeExit [["more", "src", "dst"]]] [6],
        nd [retUnit] []] }],
    facts := apartBoth 1 ⟨.refParam "src", []⟩ ⟨.refParam "dst", []⟩ }

/-- `f(&x, &y)`, whose row is `writes(p^), reads(r^)`, passes both on as
`g(&p^, &r^)`, whose row is `writes(q^), reads(s^)`, and `g` writes `q^.0`
from `s^.0` [EFF-5]. The call's node in `f` answers that `p^` and `r^` are
apart. -/
def delegatePair : Case where
  id := none
  kind := "accept"
  modelRule := none
  low := {
    prog := [{
      locals := [("x", "Pair", .own), ("y", "Pair", .own)],
      nodes := [
        nd [.init "x" (.agg false 0 [lit (u 1), lit (u 2)])] [1],
        nd [.init "y" (.agg false 0 [lit (u 3), lit (u 4)])] [2],
        nd [.call 1 [.ref (B "x"), .ref (B "y")] [B "x"] none false] [3],
        nd [.scopeExit [["x", "y"]]] [4],
        nd [retStatus 0] []] },
    { params := [("p", "Pair", .ref), ("r", "Pair", .ref)], row := [rowWrites "p", rowReads "r"],
      nodes := [
        nd [.call 2 [.ref (via "p"), .ref (via "r")] [via "p"] none false] [1],
        nd [retUnit] []] },
    { params := [("q", "Pair", .ref), ("s", "Pair", .ref)], row := [rowWrites "q", rowReads "s"],
      nodes := [
        nd [.assign (via "q" [.field 0]) (.leaf (bare (via "s" [.field 0]))), .scopeExit []] [1],
        nd [retUnit] []] }],
    facts := apartBoth 1 ⟨.refParam "p", []⟩ ⟨.refParam "r", []⟩ }

/-- `f(&x, &y)`, whose row is `writes(p^), reads(r^)`, calls `g(&p^)`, which
writes through its parameter, then reads `r^.0` [EFF-5]. The call's write of
`p^` ends `r` unless `f`'s nodes answer that `p^` and `r^` are apart [REF-2],
as its row does. -/
def writeThenRead : Case where
  id := none
  kind := "accept"
  modelRule := none
  low := {
    prog := [{
      locals := [("x", "Pair", .own), ("y", "Pair", .own)],
      nodes := [
        nd [.init "x" (.agg false 0 [lit (u 1), lit (u 2)])] [1],
        nd [.init "y" (.agg false 0 [lit (u 3), lit (u 4)])] [2],
        nd [.call 1 [.ref (B "x"), .ref (B "y")] [B "x"] none false] [3],
        nd [.scopeExit [["x", "y"]]] [4],
        nd [retStatus 0] []] },
    { params := [("p", "Pair", .ref), ("r", "Pair", .ref)], row := [rowWrites "p", rowReads "r"],
      nodes := [
        nd [.call 2 [.ref (via "p")] [via "p"] none false] [1],
        nd [.read (via "r" [.field 0])] [2],
        nd [retUnit] []] },
    { params := [("q", "Pair", .ref)], row := [rowWrites "q"],
      nodes := [
        nd [.assign (via "q" [.field 0]) (.leaf (lit (u 5))), .scopeExit []] [1],
        nd [retUnit] []] }],
    facts := apartBoth 1 ⟨.refParam "p", []⟩ ⟨.refParam "r", []⟩ }

/-- `f(&x, &x.1)`, whose row is `writes(p^.0), reads(r^)`: `f` writes `p^.0`
from `r^`, beside the field its other argument selects [EFF-5]. -/
def fieldBeside : Case where
  id := none
  kind := "accept"
  modelRule := none
  low := { prog := [{
      locals := [("x", "Pair", .own)],
      nodes := [
        nd [.init "x" (.agg false 0 [lit (u 1), lit (u 2)])] [1],
        nd [.call 1 [.ref (B "x"), .ref (at_ "x" [.field 1])] [at_ "x" [.field 0]] none false] [2],
        nd [.scopeExit [["x"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", "Pair", .ref), ("r", "u64", .ref)], row := [rowWrites "p" [.field 0], rowReads "r"],
      nodes := [
        nd [.assign (via "p" [.field 0]) (.leaf (bare (via "r"))), .scopeExit []] [1],
        nd [retUnit] []] }] }

/-- `fieldBeside`'s call, where `f` passes both on as `g(&p^, &r^)`, whose
row is `writes(q^.0), reads(s^)` [EFF-5]. The call's node in `f` answers
that `p^.0` and `r^` are apart. -/
def narrowRowDelegate : Case where
  id := none
  kind := "accept"
  modelRule := none
  low := {
    prog := [{
      locals := [("x", "Pair", .own)],
      nodes := [
        nd [.init "x" (.agg false 0 [lit (u 1), lit (u 2)])] [1],
        nd [.call 1 [.ref (B "x"), .ref (at_ "x" [.field 1])] [at_ "x" [.field 0]] none false] [2],
        nd [.scopeExit [["x"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", "Pair", .ref), ("r", "u64", .ref)], row := [rowWrites "p" [.field 0], rowReads "r"],
      nodes := [
        nd [.call 2 [.ref (via "p"), .ref (via "r")] [via "p" [.field 0]] none false] [1],
        nd [retUnit] []] },
    { params := [("q", "Pair", .ref), ("s", "u64", .ref)], row := [rowWrites "q" [.field 0], rowReads "s"],
      nodes := [
        nd [.assign (via "q" [.field 0]) (.leaf (bare (via "s"))), .scopeExit []] [1],
        nd [retUnit] []] }],
    facts := apartBoth 1 ⟨.refParam "p", [.field 0]⟩ ⟨.refParam "r", []⟩ }

/-- `f(true, &bytes[0..4])`, whose row writes `bytes^`: `f` passes the
sub-range `bytes^[1..2]` on to itself by a self transfer [FN-10, REF-1], a
place strictly below its parameter's target, and the next activation writes
the first element of what it was passed. -/
def subRangeTransfer : Case where
  id := none
  kind := "accept"
  modelRule := none
  low := {
    prog := [{
        locals := [("bytes", "Array<u8>", .own)],
        nodes := [
          nd [.init "bytes" (.leaf (lit (full [.int 8 false 3, .int 8 false 3, .int 8 false 3,
            .int 8 false 3])))] [1],
          nd [.call 1 [.own (lit (bool true)), .ref (at_ "bytes" [.range "Array<u8>" 0 4])]
            [at_ "bytes" [.range "Array<u8>" 0 4]] none false] [2],
          nd [.scopeExit [["bytes"]]] [3],
          nd [retStatus 0] []] },
      { params := [("more", "bool", .own), ("bytes", "Range<u8>", .ref)], row := [rowWrites "bytes"],
        nodes := [
          nd [.branch (B "more")] [1, 3],
          nd [.call 1 [.own (lit (bool false)), .ref (via "bytes" [.range "Range<u8>" 1 2])]
            [via "bytes" [.range "Range<u8>" 1 2]] none true, .scopeExit [["more", "bytes"]]] [2],
          nd [.transfer 1 2] [],
          nd [.assign (via "bytes" [.index "Range<u8>" 0]) (.leaf (lit (.int 8 false 9))), .scopeExit []] [4],
          nd [.scopeExit [["more", "bytes"]]] [5],
          nd [retUnit] []] }],
    facts := [(0, .le 0 4), (0, .leLen 4 (B "bytes")), (1, .le 1 2), (1, .leLen 2 ⟨.refParam "bytes", []⟩)] }

/-- `r = &x.0`, then `f(&x)`, whose row writes `p^.0`, then a read of `r^`:
the call writes the place `r` selects, a write that keeps `r` [REF-2], and
`main` reads through `r` the value `f` wrote. -/
def heldAtWrite : Case where
  id := none
  kind := "accept"
  modelRule := none
  low := { prog := [{
      locals := [("x", "Pair", .own), ("r", "u64", .ref), ("seen", "u64", .own)],
      nodes := [
        nd [.init "x" (.agg false 0 [lit (u 1), lit (u 2)])] [1],
        nd [.formRef "r" (at_ "x" [.field 0])] [2],
        nd [.call 1 [.ref (B "x")] [at_ "x" [.field 0]] none false] [3],
        nd [.init "seen" (.leaf (bare (via "r")))] [4],
        nd [.scopeExit [["x", "r", "seen"]]] [5],
        nd [retStatus 0] []] },
    { params := [("p", "Pair", .ref)], row := [rowWrites "p" [.field 0]],
      nodes := [
        nd [.assign (via "p" [.field 0]) (.leaf (lit (u 5))), .scopeExit []] [1],
        nd [retUnit] []] }] }

/-- `exchange(&r, 0, 1)` on a window of two boxes, whose body exchanges
`window^[i]` and `window^[j]`, both through its reference parameter and
neither proved apart from the other [OP-11]; the caller then reads
`r[0].inner`. The callee's row is `writes(window^)`, which covers the case's
two entries `writes(window[i])` and `writes(window[j])`, since a row entry
names no index step; the two `place_back` calls are written as the window
they leave, and the test of `front`, which passes, is left out. -/
def swapSamePlace : Case where
  id := some "op11-pos-swap-same-place-admission"
  kind := "accept"
  oldRules := ["OP-11", "EFF-5", "EFF-1"]
  modelRule := none
  low := {
    prog := [{
      locals := [("r", "Slots<Box<u64>>", .own), ("front", "u64", .own)],
      nodes := [
        nd [.init "r" (.leaf (lit (full [boxed (u 1), boxed (u 2)])))] [1],
        nd [.call 1 [.ref (B "r"), .own (lit (u 0)), .own (lit (u 1))] [B "r"] none false] [2],
        nd [.init "front" (.leaf (bare (at_ "r" [.index "Slots<Box<u64>>" 0, .field 0])))] [3],
        nd [.scopeExit [["r", "front"]]] [4],
        nd [retStatus 0] []] },
      { params := [("window", "Slots<Box<u64>>", .ref), ("i", "u64", .own), ("j", "u64", .own)],
        row := [rowWrites "window"],
        syms := [(100, "i"), (101, "j")],
        nodes := [
          nd [.swap (via "window" [.index "Slots<Box<u64>>" 100]) (via "window" [.index "Slots<Box<u64>>" 101]),
            .scopeExit []] [1],
          nd [retUnit] []] }],
    facts := [(0, .ltLen 0 (B "r")), (1, .ltLen 100 ⟨.refParam "window", []⟩),
      (1, .ltLen 101 ⟨.refParam "window", []⟩)] }

/-- Every transcribed case and probe. -/
def cases : List Case :=
  [viewMove, moveOfCopy, useAfterRelease, carriedOwner, branchesDisagree, releaseLinear, partiallyConsumed,
   slotMove, overwriteLinear, refToRef, useAfterMove, dangle, pagedRangeBound,
   releaseBox, affineCall, revives, loopRestores, setReleasesOld, fieldMove, contentWrite, arrayView,
   twoReads, indexResult, disjointFields, disjointIndexWrite, selfTransfer, selfTransferRange,
   prefixWrite, ringRelease false, ringRelease true, liveSlot, holeRead, duplicatedHandle,
   loopEntryDisagrees, rangeArgUnproved, updateRuns, updateConsumesArg, updateCopy, updateThroughParam,
   rebindParam, paramUnderParam, exchangeTransfer, delegatePair, writeThenRead, fieldBeside, narrowRowDelegate,
   subRangeTransfer, heldAtWrite, swapSamePlace]

/-! ## The form of the cases' nodes -/

/-- The cases whose programs are not of the construct table's form
(`programFormed`): nodes formed, scopes that agree where edges meet, and
results a control writes over places that own nothing. -/
def unformed : List String :=
  (cases.filter fun c => !programFormed cells c.low.pr c.low.prog).map fun c => c.id.getD "probe"

/-- A field consumed as a call's argument: the step that calls would owe the
release of the owner it leaves [WIN-3], so that node is not formed. -/
def fieldArgProg : OwnProgram T := [{
    locals := [("value", "Box<u64>", .own), ("holder", "Holder", .own)],
    nodes := [
      nd [.init "value" (.leaf (lit (boxed (u 1))))] [1],
      nd [.init "holder" (.agg false 0 [mv (B "value")])] [2],
      nd [.call 1 [.own (mv (at_ "holder" [.field 0]))] [] none false] [3],
      nd [.scopeExit [["value", "holder"]]] [4],
      nd [retStatus 0] []] },
  releaseFn "Box<u64>"]

/-- A scope exit before another event of its node, whose releases its step
would not owe, so that node is not formed. -/
def earlyExitProg : OwnProgram T := [{
    locals := [("value", "Box<u64>", .own), ("n", "u64", .own)],
    nodes := [
      nd [.init "value" (.leaf (lit (boxed (u 1))))] [1],
      nd [.scopeExit [["value"]], .init "n" (.leaf (lit (u 0)))] [2],
      nd [.scopeExit [["n"]]] [3],
      nd [retStatus 0] []] }]

#guard !programFormed cells (fun _ _ _ => false) fieldArgProg
#guard !programFormed cells (fun _ _ _ => false) earlyExitProg

/-! ## Calls whose arguments are apart

`RealizesProgram` requires every call and update to keep an argument that
consumes its place apart from its other arguments, the part of EFF-5's
comparison a run needs, and every possible pair of an exchange's targets to be
equal or disjoint, as OP-11 does (`programArgsApart`). Chapter 7
alone accepts the two programs below, and EFF-5 refuses them; their runs read
a place an argument consumed. `probeAncestorExchange` (`OwnershipProbes.lean`)
is an exchange chapter 7 alone accepts and OP-11 refuses. -/

/-- The accepted cases whose calls do not keep a consumed argument apart, or
whose exchanges have a target that may be a proper ancestor of the other. -/
def unapart : List String :=
  (cases.filter fun c => c.kind == "accept" && !programArgsApart cells c.low.pr c.low.prog).map
    fun c => c.id.getD "probe"

/-- `set cell = keep_first(move cell, cell.inner)`: the second argument reads
the target whose old value the first argument consumes [OP-12, EFF-5]. -/
def updateReadsTarget : Lowered := { prog := [{
    locals := [("cell", "Box<u64>", .own), ("seen", "u64", .own)],
    nodes := [
      nd [.init "cell" (.leaf (lit (boxed (u 1))))] [1],
      nd [.update (B "cell") 1 [.own (bare (at_ "cell" [.field 0]))] []] [2],
      nd [.init "seen" (.leaf (bare (at_ "cell" [.field 0])))] [3],
      nd [.scopeExit [["cell", "seen"]]] [4],
      nd [retStatus 0] []] },
  { params := [("old", "Box<u64>", .own), ("more", "u64", .own)], result := some "Box<u64>",
    nodes := [nd [.ret (some (.leaf (mv (B "old")))) none] []] }] }

/-- `peek(r: &x.inner, owner: move x)`: a reference argument names a place
the next argument consumes [EFF-5]. -/
def refThenMove : Lowered := { prog := [{
    locals := [("x", "Box<u64>", .own)],
    nodes := [
      nd [.init "x" (.leaf (lit (boxed (u 1))))] [1],
      nd [.call 1 [.ref (at_ "x" [.field 0]), .own (mv (B "x"))] [] none false] [2],
      nd [retStatus 0] []] },
  { params := [("r", "u64", .ref), ("owner", "Box<u64>", .own)],
    nodes := [nd [.scopeExit [["owner"]]] [1], nd [retUnit] []] }] }

#guard accepted cells updateReadsTarget.pr updateReadsTarget.prog &&
  !programArgsApart cells updateReadsTarget.pr updateReadsTarget.prog &&
  (checkRun updateReadsTarget).stuck updateReadsTarget
#guard accepted cells refThenMove.pr refThenMove.prog &&
  !programArgsApart cells refThenMove.pr refThenMove.prog

/-! ## References to an update's target

After `set p = f(move p)` a reference to the target itself reads the value
the update committed, and one into it is ended [REF-2, OP-12]: the same for a
target in a slot, beside a slot no fact tells from it, and for one a joined
reference names. -/

/-- The callee of the updates below. -/
private def renewed : Body T :=
  { params := [("old", "Box<u64>", .own)], result := some "Box<u64>",
    nodes := [nd [.ret (some (.leaf (mv (B "old")))) none] []] }

/-- `turn(&v, 0, 1)`, whose body forms a reference to `v^[j]`, or to its
content where `inside`, updates `v^[i]`, and reads the content through the
reference. -/
private def updateBesideSlot (inside : Bool) : Lowered := {
  prog := [{
      locals := [("v", "Slots<Box<u64>>", .own)],
      nodes := [
        nd [.init "v" (.leaf (lit (full [boxed (u 1), boxed (u 2)])))] [1],
        nd [.call 1 [.ref (B "v"), .own (lit (u 0)), .own (lit (u 1))] [B "v"] none false] [2],
        nd [.scopeExit [["v"]]] [3],
        nd [retStatus 0] []] },
    { params := [("v", "Slots<Box<u64>>", .ref), ("i", "u64", .own), ("j", "u64", .own)],
      locals := [("r", if inside then "u64" else "Box<u64>", .ref), ("seen", "u64", .own)],
      row := [rowWrites "v"],
      syms := [(100, "i"), (101, "j")],
      nodes := [
        nd [.formRef "r" (via "v" (.index "Slots<Box<u64>>" 101 :: if inside then [.field 0] else []))] [1],
        nd [.update (via "v" [.index "Slots<Box<u64>>" 100]) 2 [] []] [2],
        nd [.init "seen" (.leaf (bare (via "r" (if inside then [] else [.field 0]))))] [3],
        nd [.scopeExit [["seen", "r", "i", "j", "v"]]] [4],
        nd [retUnit] []] },
    renewed],
  facts := [(1, .ltLen 100 ⟨.refParam "v", []⟩), (1, .ltLen 101 ⟨.refParam "v", []⟩)] }

/-- An update of what `r` names, `x` or `w` as a branch chose, and then a
read of the target through `r`, or through a reference to the content of `x`
formed before where `inside`. -/
private def updateJoined (inside : Bool) : Lowered := {
  prog := [{
      locals := [("x", "Box<u64>", .own), ("w", "Box<u64>", .own), ("c", "bool", .own), ("r", "Box<u64>", .ref),
        ("part", "u64", .ref), ("seen", "u64", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (boxed (u 1))))] [1],
        nd [.init "w" (.leaf (lit (boxed (u 2))))] [2],
        nd [.init "c" (.leaf (lit (bool true)))] [3],
        nd [.formRef "part" (at_ "x" [.field 0])] [4],
        nd [.formRef "r" (B "x")] [5],
        nd [.branch (B "c")] [6, 7],
        nd [.formRef "r" (B "w")] [7],
        nd [.update (via "r") 1 [] []] [8],
        nd [.init "seen" (.leaf (bare (if inside then via "part" else via "r" [.field 0])))] [9],
        nd [.scopeExit [["x", "w", "c", "r", "part", "seen"]]] [10],
        nd [retStatus 0] []] },
    renewed] }

/-- The rules of the rejections the model gives a program. -/
private def rejectedBy (low : Lowered) : List String := (checkOwnership cells low.pr low.prog).map (·.rule)

#guard (rejectedBy (updateBesideSlot false)) == []
#guard (rejectedBy (updateBesideSlot true)) == ["REF-2"]
#guard (rejectedBy (updateJoined false)) == []
#guard (rejectedBy (updateJoined true)) == ["REF-2"]

/- An accepted case exchanges a place it reaches through a reference as the
exchange's second operand (`swapSamePlace`). -/
#guard cases.any fun c => c.kind == "accept" && c.low.prog.any fun b => b.nodes.any fun n => n.evs.any fun
  | .swap _ q => q.steps.contains .deref
  | _ => false

/-! ## The model's verdicts -/

/-- Each case with its place in `cases` and its manifest case, for a check's
message. -/
def labeled : List (String × Case) :=
  ((List.range cases.length).zip cases).map fun (i, c) => (s!"{i} {c.id.getD "probe"}", c)

/-- Fails the module's build with `what` and each problem, unless there is
none. -/
def expectNone (what : String) (problems : List String) : IO Unit :=
  if problems.isEmpty then pure () else throw (IO.userError s!"{what}: {problems}")

/-- Fails the module's build with `what`, the value a check gave and the
value expected, unless they are equal. -/
def expectEq {α : Type} [BEq α] [ToString α] (what : String) (actual expected : α) : IO Unit :=
  if actual == expected then pure () else throw (IO.userError s!"{what}: {actual}, expected {expected}")

/-- The cases whose verdict the model does not give as recorded. -/
def disagreeing : List String :=
  (labeled.filter (!·.2.agrees)).map fun (n, c) => s!"{n}: {c.verdict}"

#eval expectNone "cases whose verdict the model does not give as recorded" disagreeing

/-- The functions of a program whose header summaries do not settle within
`summaryFuel`, read against the cells `tc`: bodies `HeaderSummaryConverges`
would not hold of. -/
def unsettledIn (tc : TypeCells T) (L : Lowered) : List Nat :=
  (List.range L.prog.length).filter fun f =>
    match L.prog[f]? with
    | some b => !(analyzeBody tc (L.pr f) b).converged
    | none => false

/-- The cases, accepted and rejected, with a body whose header summaries do
not settle; a case's verdict reads its rejections alone. -/
def unsettled : List String :=
  labeled.filterMap fun (n, c) =>
    let fs := unsettledIn cells c.low
    if fs.isEmpty then none else some s!"{n}: functions {fs}"

#eval expectNone "cases with a body whose header summaries do not settle" unsettled

#eval expectNone "cases whose nodes are not formed" unformed

#eval expectNone "accepted cases whose calls or exchanges do not keep their arguments apart" unapart

/-- The premises of `RealizesProgram` and `RunPremises` beside the
judgment, the nodes' form and the consumed arguments' apartness.
These checks cover events and the steps of
their places typed (`callsTyped`), self-tail calls that pass no storage
of their own activation (`tailArgsFromParams`), rows that cover what the
bodies reach (`rowsCover`), calls that record their callees' substituted
`writes` entries (`writesFromRows`), written entries kept apart from another
parameter's (`refArgsApart`), distinct call bindings and no machine name
declared or named (`namesFormed`), and the named constants held
by the store the execution starts with (`constantsHeld`). -/
def dischargedPremises (L : Lowered) (cells : TypeCells T := OwnFixture.cells) : List (String × Bool) :=
  [("callsTyped", callsTyped cells L.prog), ("tailArgsFromParams", tailArgsFromParams cells L.pr L.prog),
   ("rowsCover", rowsCover cells L.pr L.prog), ("writesFromRows", writesFromRows L.prog),
   ("refArgsApart", refArgsApart cells L.pr L.prog), ("namesFormed", namesFormed L.prog),
   ("constantsHeld", constantsHeld cells L.prog (Machine.start L).store)]

/-- The premises of `dischargedPremises` program `L` misses. -/
def premisesMissed (L : Lowered) : List String :=
  (dischargedPremises L).filterMap fun (p, ok) => if ok then none else some p

/-- The accepted cases and the premises they miss (`premisesMissed`). -/
def untyped : List String :=
  labeled.filterMap fun (n, c) =>
    let missed := premisesMissed c.low
    if c.kind == "accept" && !missed.isEmpty then some s!"{n}: {missed}" else none

#eval expectNone "accepted cases that miss a realization or run premise" untyped

/-! ## Runs of the accepted cases

Each accepted case's lowered code realizes it at every step of its run, its
run ends, with its status where it returns one, each step keeps the captured
symbols the frames' agreement reads (`CapturesKept`), every frame agrees with
the analysis at every step (`FramesAgree`), and the conclusions of
`ConsumedNotReused`, `ValidReferenceExists`, `StaticValidityIsRefValid`,
`NoHoleObserved` and `ReleasedExactlyOnce` hold at every step. -/

/-- A run of an accepted case that ends, with the status `code` where one is
given, and has no finding. -/
def runsClean (c : Case) (code : Option Nat) : Bool :=
  let r := checkRun c.low
  r.machine.ended.isSome && (code.isNone || r.exit == code) && r.findings.isEmpty && r.releasedOnce

/-- The accepted cases with the status each run ends with; `disjointFields`'
entry returns unit. -/
def acceptedRuns : List (String × Case × Option Nat) :=
  [("releaseBox", releaseBox, some 0), ("affineCall", affineCall, some 0), ("revives", revives, some 0),
   ("loopRestores", loopRestores, some 0), ("setReleasesOld", setReleasesOld, some 0),
   ("fieldMove", fieldMove, some 42), ("contentWrite", contentWrite, some 0), ("arrayView", arrayView, some 0),
   ("twoReads", twoReads, some 14), ("indexResult", indexResult, some 0), ("liveSlot", liveSlot, some 0),
   ("ringRelease false", ringRelease false, some 0), ("ringRelease true", ringRelease true, some 0),
   ("selfTransfer", selfTransfer, some 0), ("selfTransferRange", selfTransferRange, some 0),
   ("disjointFields", disjointFields, none),
   ("disjointIndexWrite", disjointIndexWrite, some 0), ("updateRuns", updateRuns, some 0),
   ("updateCopy", updateCopy, some 0), ("updateThroughParam", updateThroughParam, some 0),
   ("rebindParam", rebindParam, some 0), ("paramUnderParam", paramUnderParam, some 0),
   ("exchangeTransfer", exchangeTransfer, some 0), ("delegatePair", delegatePair, some 0),
   ("writeThenRead", writeThenRead, some 0), ("fieldBeside", fieldBeside, some 0),
   ("narrowRowDelegate", narrowRowDelegate, some 0), ("subRangeTransfer", subRangeTransfer, some 0),
   ("heldAtWrite", heldAtWrite, some 0), ("swapSamePlace", swapSamePlace, some 0)]

/-- The accepted cases whose run is not clean, with what the run gave. -/
def unclean : List String :=
  acceptedRuns.filterMap fun (n, c, code) =>
    if runsClean c code then none else
    let r := checkRun c.low
    some s!"{n}: ended {r.machine.ended.isSome}, exit {r.exit}, findings {r.findings.take 4}, released once {r.releasedOnce}"

#eval expectNone "accepted cases whose run is not clean" unclean

/-- Whether the model rejects a case's program at a point. -/
def rejectedAt (c : Case) (pt : Pt) : Bool :=
  match c.low.prog[pt.1]? with
  | some b => (analyzeBody cells (c.low.pr pt.1) b).rejections.any (·.node == pt.2)
  | none => false

/-- The root strand and its running frame. -/
def rootFrame (m : Machine Pt) : Option (Strand Pt × Frame Pt) :=
  match m.strands with
  | st :: _ =>
    match st.frames with
    | f :: _ => some (st, f)
    | [] => none
  | [] => none

/-- The rejected cases whose lowered code does not realize their nodes at a
step it takes up to the first step at a node the model rejects, that step
judged by its own actions, its accesses and its control (`stepActs`). Past
that step the analysis state describes no execution: a rejected program has
none, and the analysis goes on only to report further rejections, leaving a
rejected formation's reference unbound, for one. The clauses on what a step
leaves (`stepLeaves`) read the state after the rejected event, and the step
does what the rejection refuses: it consumes a binding the state still holds
live, leaves a window with a vacant slot below its length, or binds a
reference the state never bound. -/
def unrealized : List String :=
  labeled.filterMap fun (n, c) =>
    if c.kind == "accept" then none else
    let r := checkRunUntil c.low (rejectedAt c)
    let leavesAtStop : Option String :=
      (rootFrame r.machine).bind fun (_, f) =>
        if rejectedAt c f.point then some s!"function {f.point.1} node {f.point.2}: what it leaves" else none
    let bad := (r.of "realizes").filter fun x => some x != leavesAtStop
    if bad.isEmpty then none else some s!"{n}: {bad.take 3}"

#eval expectNone "rejected cases whose lowering does not realize them" unrealized

/-- At the first step of `c`'s run at `pt`, whether the root frame agrees
with the analysis's state on entry to its node (`frameAgrees`), in the
machine's store with `edit` applied to it. -/
def agreesAt (c : Case) (pt : Pt) (edit : ActId → Store → Store) : Bool :=
  let m := (checkRunUntil c.low (· == pt)).machine
  match rootFrame m, c.low.prog[pt.1]? with
  | some (st, f), some b =>
    match ((analyzeBody cells (c.low.pr pt.1) b).pass.ins[pt.2]?).bind id with
    | some a =>
      f.point == pt && frameAgrees cells (valOf [] f.act) (edit f.act m.store) m.trace
        (stackRootTy c.low.prog { node := fun p => some p } st.frames (edit f.act m.store)) b f.act [] [] a
    | none => false
  | _, _ => false

/- `FramesAgree`'s check: before `seen = view^[0]`, the frame agrees; with
`view` rewritten to a reference to the whole of `values`, which its location
`values[0..2]` does not select, it does not. -/
#guard agreesAt arrayView (0, 3) fun _ s => s
#guard !agreesAt arrayView (0, 3) fun act s => s.setRoot (.binding act "view") (some (.ref (Place.binding act "values")))

/- Before the transfer of `selfTransfer`, the frame agrees; with the owned
temporary `$arg1` rewritten to a `u64`, which `right: Box<u64>` does not take,
it does not. -/
#guard agreesAt selfTransfer (1, 5) fun _ s => s
#guard !agreesAt selfTransfer (1, 5) fun act s => s.setRoot (.binding act "$arg1") (some (.owned (u 5)))

/-- At the first step of `c`'s run at `pt`, whether the root frame agrees,
after its row's events, with the analysis's state after its node, but at the
place its control writes later and the places it releases (the conclusion of
`RowEventsAgree`). -/
def afterRowAgreesAt (c : Case) (pt : Pt) : Bool :=
  let m := (checkRunUntil c.low (· == pt)).machine
  match rootFrame m, c.low.prog[pt.1]? with
  | some (st, f), some b =>
    match ((analyzeBody cells (c.low.pr pt.1) b).pass.outs[pt.2]?).bind id,
        execRow st.reach (c.low.rowAt pt f.act) m.store [] with
    | some o, .ok store evs ctl =>
      f.point == pt && frameAgrees cells (valOf [] f.act) store (m.afterRow st.id store evs).trace
        (stackRootTy c.low.prog { node := fun p => some p } st.frames store) b f.act ctl.pendingDest ctl.releasedPlaces o
    | _, _ => false
  | _, _ => false

/- The transfer of `selfTransfer` writes the parameters `left` and `right`,
boxes, which the state after its node holds dead, since the analysis's
transfer changes no state: after its row the frame does not agree with that
state, so `RowEventsAgree` leaves a transfer's node out, and the step goes on
with the entry's state. The scope exit before it agrees after its row. -/
#guard !afterRowAgreesAt selfTransfer (1, 5)
#guard afterRowAgreesAt selfTransfer (1, 4)

/- At the same point `spare`, which left scope at the node before, is dead:
the frame still agrees with it rewritten to a `u64`, whose release does no
work, and does not with it rewritten to a box, which only a live own-mode
binding may own (`ownersLive`). -/
#guard agreesAt selfTransfer (1, 5) fun act s => s.setRoot (.binding act "spare") (some (.owned (u 5)))
#guard !agreesAt selfTransfer (1, 5) fun act s => s.setRoot (.binding act "spare") (some (.owned (boxed (u 5))))

/- At the callee's entry in `disjointFields`, the frame agrees; with the
caller's `object`, the target of `other`, which its row reaches, rewritten to
a `u64`, which `Pair` does not take, it does not. -/
#guard agreesAt disjointFields (1, 0) fun _ s => s
#guard !agreesAt disjointFields (1, 0) fun _ s => s.setRoot (.binding ([], 0) "object") (some (.owned (u 1)))

/-- At the first step of `c`'s run at `pt`, whether the root frame's store,
with `edit` applied to it, holds what `frameAgrees` reads of its references
(`heldWellFormed`). -/
def heldAt (c : Case) (pt : Pt) (edit : ActId → Store → Store) : Bool :=
  let m := (checkRunUntil c.low (· == pt)).machine
  match rootFrame m with
  | some (_, f) => f.point == pt && heldWellFormed (edit f.act m.store) f.act
  | none => false

/- At the callee's entry in `disjointFields`, the targets its parameters were
passed lie outside its activation; with the entry of `other` rewritten to the
callee's own binding `frame`, they do not. In `arrayView`, the range `view`
holds two distinct slots of `values`; rewritten to hold slot 0 twice, it does
not. -/
#guard heldAt disjointFields (1, 0) fun _ s => s
#guard !heldAt disjointFields (1, 0) fun act s =>
  s.setRoot (.binding act (entryName "other")) (some (.ref (Place.binding act "frame")))
#guard heldAt arrayView (0, 3) fun _ s => s
#guard !heldAt arrayView (0, 3) fun act s =>
  let v := Place.binding act "values"
  s.setRoot (.binding act "view") (some (.range v.run [v.below [Layout.slots, 0], v.below [Layout.slots, 0]]))

/-- At the first step of `c`'s run at `pt`, the findings of the strand's
frames (`stackChecks`), in the machine's store with `edit` applied to it. -/
def stackAt (c : Case) (pt : Pt) (edit : Store → Store) : List Finding :=
  let m := (checkRunUntil c.low (· == pt)).machine
  match m.strands with
  | st :: _ => stackChecks c.low [] { m with store := edit m.store } st.frames st.frames [] [] none
  | [] => [("stackAt", "no strand")]

/-- A store with the place `q` holding `v`, or the store where it cannot. -/
def putAt (q : Place) (v : Owned) (s : Store) : Store := (s.put q (some (.owned v))).getD s

/- After the self transfer of `selfTransferRange`, the strand's frames
agree: the callee's `bytes`, and the target it was passed (`$inbytes`), hold
the elements of `main`'s `bytes` its argument `bytes[0..4]` selects, each a
`u8` in an `Array<u8>`. With both rewritten to a reference to the whole of
`main`'s `bytes`, the callee's frame does not agree: its entry target selects
a place of type `Array<u8>`, no `Range<u8>` (`refsTyped`). -/
#eval expectEq "selfTransferRange's frames after the transfer" (stackAt selfTransferRange (1, 3) id) []
#eval expectEq "selfTransferRange's frames with `bytes` and its entry target rewritten"
  (stackAt selfTransferRange (1, 3) fun s =>
    ["bytes", entryName "bytes"].foldl (fun s x => s.setRoot (.binding ([], 1) x)
      (some (.ref (Place.binding ([], 0) "bytes")))) s)
  [("FrameAgrees", "function 1 node 3")]

/- While the update's callee runs in `updateThroughParam`, `main`'s `o.0`
holds no value, pending: the strand's frames agree, and still agree with a
value of another shape written at `o.0`, which the update's return
overwrites; with one written at `o.1`, the frames of `bump` and `main`, which
reach it, do not agree. -/
#eval expectEq "updateThroughParam's frames in the update's callee" (stackAt updateThroughParam (2, 0) id) []
#eval expectEq "updateThroughParam's frames with `o.0` rewritten"
  (stackAt updateThroughParam (2, 0) (putAt ⟨.binding ([], 0) "o", [0]⟩ (u 9))) []
#eval expectEq "updateThroughParam's frames with `o.1` rewritten"
  (stackAt updateThroughParam (2, 0) (putAt ⟨.binding ([], 0) "o", [1]⟩ (strct [u 9])))
  [("FrameAgrees", "function 1 node 1"), ("FrameAgrees", "function 0 node 2")]

/- While the callee of `taken = take(move c)` runs in `loopRestores`, `main`
waits with `taken`, live at the node it resumes at, as the place the return
writes: its frame agrees with a `u64` written there, and does not with a
handle, which the return would overwrite (`ownersLive`). -/
#eval expectEq "loopRestores's frames in the call's callee" (stackAt loopRestores (1, 0) id) []
#eval expectEq "loopRestores's frames with `taken` holding a u64"
  (stackAt loopRestores (1, 0) fun s => s.setRoot (.binding ([], 0) "taken") (some (.owned (u 5)))) []
#eval expectEq "loopRestores's frames with `taken` holding a handle"
  (stackAt loopRestores (1, 0) fun s => s.setRoot (.binding ([], 0) "taken") (some (.owned (.handle ([], 0)))))
  [("FrameAgrees", "function 0 node 5")]

/-- Case `c` with function `fn`'s effect row removed, which the analysis
does not read. -/
def withoutRow (c : Case) (fn : Nat) : Case :=
  { c with low := { c.low with prog := ((List.range c.low.prog.length).zip c.low.prog).map fun (i, b) =>
      if i == fn then { b with row := [] } else b } }

/-- At the first step of `c`'s run at `pt`, whether the root frame's
reference parameters' entries are apart (`rowsApartHeld`), in the machine's
store with `edit` applied to it. -/
def rowsApartAt (c : Case) (pt : Pt) (edit : ActId → Store → Store) : Bool :=
  let m := (checkRunUntil c.low (· == pt)).machine
  match rootFrame m, c.low.prog[pt.1]? with
  | some (_, f), some b => f.point == pt && rowsApartHeld (edit f.act m.store) b f.act
  | _, _ => false

/-- `f`'s reference parameter `r` and the target it was passed both
rewritten to `main`'s `x`, which `p` was passed. -/
def rToX (act : ActId) (s : Store) : Store :=
  ["r", entryName "r"].foldl (fun s x => s.setRoot (.binding act x) (some (.ref (Place.binding ([], 0) "x")))) s

/- At `f`'s entry in `delegatePair`, its row's entries are apart and the
frame agrees. With `r` and its entry target rewritten to `x`, which `p`'s
`writes` entry selects, the entries are not apart, and the frame does not
agree; with `f`'s row removed, it agrees, so `rowsApartHeld` is what refuses
it. -/
#guard agreesAt delegatePair (1, 0) fun _ s => s
#guard rowsApartAt delegatePair (1, 0) fun _ s => s
#guard !rowsApartAt delegatePair (1, 0) rToX
#guard !agreesAt delegatePair (1, 0) rToX
#guard agreesAt (withoutRow delegatePair 1) (1, 0) rToX

/- At `f`'s entry in `paramUnderParam` with `f`'s row removed, so that no
reference parameter is reached and no conjunct on values reads `main`'s `w`,
the frame agrees. With `w`'s slot 1, the target of the valid reference
parameter `r: &u64`, rewritten to a struct, which `u64` does not take, it does
not: a valid reference holds a place of its type's shape. -/
#guard agreesAt (withoutRow paramUnderParam 1) (1, 0) fun _ s => s
#guard !agreesAt (withoutRow paramUnderParam 1) (1, 0) fun _ s =>
  putAt ⟨.binding ([], 0) "w", [Layout.slots, 1]⟩ (strct [u 9]) s

/-- The number of `.apart` answers of a program's derivation that name places
not under entries of two different reference parameters of the function's
row, one of them a `writes` entry: only such a pair has every caller compared
[EFF-5]. -/
def apartOffRowIn (L : Lowered) : Nat :=
  let answers := (L.facts.map fun (fn, q) => ((fn, 0), q)) ++ L.nodeFacts
  (answers.filter fun ((fn, j), q) =>
    match q, L.prog[fn]? with
    | .apart p p', some b =>
      let under := fun (w : Bool) (r : RPlace T) => underRow cells (L.pr fn j) b.row w (.path r)
      let differ :=
        match p.root, p'.root with
        | .refParam x, .refParam y => x != y
        | _, _ => false
      !(differ && under false p && under false p' && (under true p || under true p'))
    | .apart _ _, none => true
    | _, _ => false).length

/-- The cases with an `.apart` answer off their rows (`apartOffRowIn`). -/
def apartOffRow : List String :=
  labeled.filterMap fun (n, c) =>
    let k := apartOffRowIn c.low
    if k == 0 then none else some s!"{n}: {k} answers"

#eval expectNone "cases whose `.apart` answers are not under two parameters' row entries, one written" apartOffRow

/-- `delegatePair` with `f`'s row reading both its parameters. -/
def delegatePairReads : Lowered :=
  { delegatePair.low with
    prog := delegatePair.low.prog.set 1 { (delegatePair.low.prog.getD 1 {}) with row := [rowReads "p", rowReads "r"] } }

/- The check counts an answer off the row: with `f`'s row removed, both of
`delegatePair`'s answers are, and with only `reads` entries, both are. -/
#guard apartOffRowIn (withoutRow delegatePair 1).low == 2
#guard apartOffRowIn delegatePairReads == 2

/- Each case whose `.apart` answer a call needs: without it, the call's
written entry and the other argument's entry are not apart. -/
#guard [exchangeTransfer, delegatePair, narrowRowDelegate].all fun c =>
  refArgsApart cells c.low.pr c.low.prog && !refArgsApart cells (fun _ _ _ => false) c.low.prog

/-! ## The statements' instances

Each pair puts one statement's conclusion to the machine: on the accepted
case's run it holds (`runsClean` above), and the rejected case's lowered code
violates it in the machine. -/

/- `ConsumedNotReused`: after `released` is consumed, the read of
`released.inner.len` finds no value, and the run is stuck. -/
#guard (let r := checkRun useAfterRelease.low; r.exit == none && r.stuck useAfterRelease.low)

/- `ValidReferenceExists` and `StaticValidityIsRefValid`: after `v` is
consumed, `p` is not valid by the trace, and the read through it is stuck. -/
#guard (let r := checkRun useAfterMove.low; r.stuck useAfterMove.low && !r.refValidAt ([], 0) "p")

/- `StaticValidityIsRefValid`: a reference parameter is valid by the trace
at the callee's return, and not once its activation has returned, its roots
having left scope, before the caller's scope exit releases the storage it
selects. -/
#guard (checkRunUntil indexResult.low (· == (1, 1))).refValidAt ([], 1) "values" &&
  !(checkRunUntil indexResult.low (· == (0, 3))).refValidAt ([], 1) "values"

/- `NoHoleObserved`: after the removal, the slot at offset 1 holds no value
though `1 < s.len` was stated, and the read of it is stuck. -/
#guard (let r := checkRun holeRead.low; !(r.of "NoHoleObserved").isEmpty && r.stuck holeRead.low)

/- `ReleasedExactlyOnce`: the two bindings that hold one handle are both
released, and the second end of the handle is stuck, the first having ended
it. -/
#guard (let r := checkRun duplicatedHandle.low; r.stuck duplicatedHandle.low && r.handleEnds == [([], 0)])

/- `ReleasedExactlyOnce`, its allocations: where the predecessors of a loop's
head disagree, the scope exit the joined liveness gives does not release the
box the run's edge left live, and the return leaves it in its activation. -/
#guard (checkRun loopEntryDisagrees.low).of "ReleasedExactlyOnce" ==
  ["function 0 node 7: a scope exit ends an owner it does not release",
   "function 0 node 8: a return leaves an owner in its activation"]

/- `ReleaseWalkOrder`: the ring's release ends its handles in logical order
from `head`, slot 1 before slot 0, at its scope exit and at the end of life
of the shared object whose state it is. -/
#guard (checkRun (ringRelease false).low).handleEnds == [([], 1), ([], 0)]
#guard (checkRun (ringRelease true).low).handleEnds == [([], 2), ([], 1), ([], 0)]

/- `NodropNeverReleased`: the lowered `release::<Ticket>` releases its
parameter, whose type lacks drop, at its scope exit. -/
#guard (checkRun releaseLinear.low).machine.trace.toList.any fun e =>
  match e.kind with
  | .access a => a.kind == .consume && a.place == Place.binding ([], 1) "value"
  | _ => false

/-- The frees and the writes of `left` in the transferring activation, in
the order of the self transfer's run. -/
def transferMarks : List String :=
  (checkRun selfTransfer.low).machine.trace.toList.filterMap fun e =>
    match e.kind with
    | .free _ => some "free"
    | .access a => if a.kind == .write && a.place == Place.binding ([], 1) "left" then some "write" else none
    | _ => none

/- The self transfer releases `spare` before it writes the parameters of
the next iteration: the first free precedes the first write of `left` in the
transferring activation. -/
#guard (transferMarks.take 2 == ["free", "write"])

end OwnFixture
