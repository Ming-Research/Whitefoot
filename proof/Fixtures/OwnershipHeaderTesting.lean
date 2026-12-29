import Fixtures.OwnershipCounterexamples

/-!
# Tests of the loop-header summaries of part L4 against REF-1 and REF-2

Each check states what a sentence of `spec/kernel-spec.md` gives of a
loop-carried reference, and the build fails where the model gives another
answer. REF-1: a header's description of a reference variable is seeded with
the entering paths and joined with what its continuing paths deliver, the
contributions propagate "through aliases, joins and nested loops, until no
header description changes", and validity "meet[s] over all entering and
executable backedges". REF-2: a reference is used only while it is valid.

The bodies are a validity ended inside an inner loop and read at the outer
head, a validity ended by one loop and carried through a second loop whose
own summary of the variable is valid, a validity ended and then regained by
a rebinding in one loop body, a cursor descended three loops deep, and a
reference that an inner loop lazily rebinds below a descending cursor, whose
verdict depends on what a header's summary keeps of an earlier round. The
last sections give the header's opaque identities to a variable an inner
loop rebinds, or one that a path breaking out of an inner loop rebinds, and
not to one rebound only on a path that breaks out of the loop, and give one
identity to one position under two alternatives, those that enter the loop
together included. Two more take a binding whose scope ends before the
backedge and a projection of another variable's cover into a header.
-/

namespace OwnHeaderTesting

open Kernel OwnFixture OwnCounter

/-- The model's rejections of a program under the cells `tc`, each as its
rule and node. -/
def rejectionsIn (tc : TypeCells T) (L : Lowered) : List String :=
  (checkOwnership tc L.pr L.prog).map fun r => s!"{r.rule} at node {r.node}"

/-- Whether every body of the program settles within `summaryFuel`. -/
def settlesIn (tc : TypeCells T) (L : Lowered) : Bool :=
  (List.range L.prog.length).all fun f =>
    match L.prog[f]? with
    | some b => (analyzeBody tc (L.pr f) b).converged
    | none => true

/-- A run's exit code, its first findings and whether each node was
released once. -/
def runOf (L : Lowered) : Option Nat × List Finding × Bool :=
  let r := checkRun L
  (r.exit, r.findings.take 3, r.releasedOnce)

/-! ## A validity an inner loop ends, read at the outer head

`r = &w[1]`; an outer loop whose head reads `r^`, whose body holds an inner
loop that takes `w`'s last element once [OP-10 ends `r`], and that runs
twice. The second arrival at the outer head reads the emptied slot. The
outer backedge leaves through the inner head, whose state must carry the
inner summary's ended validity; the outer head then meets it [REF-1] and the
read is refused [REF-2]. -/

def nestedEnd : Lowered :=
  { prog := [{
      locals := [("w", "Slots<u64>", .own), ("more", "bool", .own), ("inner", "bool", .own),
        ("r", "u64", .ref), ("y", "u64", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (storage 2 4 0 [some (u 1), some (u 2), none, none])))] [1],
        nd [.init "more" (.leaf (lit (bool true))), .init "inner" (.leaf (lit (bool true))),
            .formRef "r" (at_ "w" [.index "Slots<u64>" 1])] [2],
        nd [.read (via "r"), .branch (B "more")] [3, 6],
        nd [.branch (B "inner")] [4, 5],
        nd [.pop (B "w") "y", .assign (B "inner") (.leaf (lit (bool false))), .scopeExit [["y"]]] [] (some 3),
        nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 2),
        nd [.scopeExit [["w", "more", "inner", "r"]]] [7],
        nd [retStatus 0] []] }] }

#eval expectEq "nestedEnd: the model's rejections" (rejectionsIn cells nestedEnd) ["REF-2 at node 2"]
#guard settlesIn cells nestedEnd

/-! ## A validity one loop ends, through a loop whose summary holds it valid

`r = &w[1]`; loop A takes `w`'s last element once; loop B rebinds `r = &z` on
a path its run never takes; loop C's head reads `r^`. B's backedge delivers
`r` both ways, so B's header has a description of `r` of its own; the
entering edge from A holds `r` invalid once A's summary has settled, and
validity meets over the entering edge and the backedges [REF-1]: B's head,
and the edge it leaves by for C, hold `r` invalid, and C's read is refused
[REF-2]. The run reads the slot A emptied and is stuck there. -/

def chainEnd : Lowered :=
  { prog := [{
      locals := [("w", "Slots<u64>", .own), ("z", "u64", .own), ("a", "bool", .own), ("b", "bool", .own),
        ("f", "bool", .own), ("c", "bool", .own), ("r", "u64", .ref), ("y", "u64", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (storage 2 4 0 [some (u 1), some (u 2), none, none]))),
            .init "z" (.leaf (lit (u 9)))] [1],
        nd [.init "a" (.leaf (lit (bool true))), .init "b" (.leaf (lit (bool true))),
            .init "f" (.leaf (lit (bool false))), .init "c" (.leaf (lit (bool false))),
            .formRef "r" (at_ "w" [.index "Slots<u64>" 1])] [2],
        nd [.branch (B "a")] [3, 4],
        nd [.pop (B "w") "y", .assign (B "a") (.leaf (lit (bool false))), .scopeExit [["y"]]] [] (some 2),
        nd [.branch (B "b")] [5, 9],
        nd [.branch (B "f")] [6, 7],
        nd [.formRef "r" (B "z")] [8],
        nd [] [8],
        nd [.assign (B "b") (.leaf (lit (bool false))), .scopeExit []] [] (some 4),
        nd [.read (via "r"), .branch (B "c")] [10, 11],
        nd [] [] (some 9),
        nd [.scopeExit [["w", "z", "a", "b", "f", "c", "r"]]] [12],
        nd [retStatus 0] []] }] }

#eval expectEq "chainEnd: the model's rejections" (rejectionsIn cells chainEnd) ["REF-2 at node 9"]
#guard settlesIn cells chainEnd
#guard (checkRun chainEnd).stuck chainEnd

/-! ## A validity ended and regained in one loop body

`r = &w[1]`; a loop whose body takes `w`'s last element, which ends `r`
[OP-10], and then rebinds `r = &z`; after the loop `r^` is read. Validity is
established where a reference is formed [REF-2], so every backedge delivers
`r` valid, and validity meets over the entering edge and the backedges
[REF-1]: the read is accepted, and the run reads `z` or `w[1]` while each is
there. -/

def regainLoop : Lowered :=
  { prog := [{
      locals := [("w", "Slots<u64>", .own), ("z", "u64", .own), ("more", "bool", .own), ("r", "u64", .ref),
        ("y", "u64", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (storage 2 4 0 [some (u 1), some (u 2), none, none]))),
            .init "z" (.leaf (lit (u 9)))] [1],
        nd [.init "more" (.leaf (lit (bool true))), .formRef "r" (at_ "w" [.index "Slots<u64>" 1])] [2],
        nd [.branch (B "more")] [3, 4],
        nd [.pop (B "w") "y", .formRef "r" (B "z"), .assign (B "more") (.leaf (lit (bool false))),
            .scopeExit [["y"]]] [] (some 2),
        nd [.read (via "r")] [5],
        nd [.scopeExit [["w", "z", "more", "r"]]] [6],
        nd [retStatus 0] []] }] }

#guard premisesHold regainLoop
#eval expectEq "regainLoop: its run's exit and findings" (runOf regainLoop) (some 0, [], true)

/-! ## Types of the cursor programs

`Rec` holds a key, a value window and the next node's box, as a linked
record list's node does. -/

def hrows : List TRow := [
  { name := "Rec", fields := ["u64", "Slots<u64>", "Box<Rec>"] },
  { name := "Box<Rec>", fields := ["Rec"], cell := true, releaseAction := true }]

/-- The row of a type, from `hrows` and the fixtures'. -/
def hrow (t : T) : TRow := ((hrows ++ rows).find? (·.name == t)).getD { name := t }

/-- The cells chapter 7 reads, from `hrow`. -/
def hcells : TypeCells T where
  copy t := (hrow t).copy
  dropStatus t := (hrow t).dropStatus
  fields t := (hrow t).fields
  variants t := (hrow t).variants
  elem t := (hrow t).elem
  window t := (hrow t).window
  subscript := subscriptOf
  rangeKind t := (hrow t).rangeKind
  pageSize t := (hrow t).pageSize
  segmentExtent _ _ _ := none
  segmented t := (hrow t).segmented
  handle t := (hrow t).handle
  primitive t := (hrow t).primitive
  scalar := scalarOf
  cell t := (hrow t).cell
  releaseAction t := (hrow t).releaseAction
  word := "u64"
  size t := (hrow t).size
  noValue t := (hrow t).run
  run t := (hrow t).run

/-! ## A cursor descended three loops deep

`r = &root^`, three nested loops, and the innermost reads `r^.key` and
descends `r = &r^.next^`. A loop-carried rebinding may extend its path
through itself [REF-1], and the procedure "runs to completion without a pass
count": every header settles within `summaryFuel`, and nothing is
refused. -/

def deepCursor : Lowered := { prog := [{
    locals := [("root", "Box<Rec>", .own), ("g1", "bool", .own), ("g2", "bool", .own), ("g3", "bool", .own),
      ("r", "Rec", .ref)],
    nodes := [
      nd [.init "root" (.leaf (lit (boxed (strct [u 1, storage 0 1 0 [none]]))))] [1],
      nd [.init "g1" (.leaf (lit (bool false))), .init "g2" (.leaf (lit (bool false))),
          .init "g3" (.leaf (lit (bool false))), .formRef "r" (at_ "root" [.field 0])] [2],
      nd [.branch (B "g1")] [3, 8],
      nd [.branch (B "g2")] [4, 7],
      nd [.branch (B "g3")] [5, 6],
      nd [.read (via "r" [.field 0]), .formRef "r" (via "r" [.field 2, .field 0])] [] (some 4),
      nd [] [] (some 3),
      nd [] [] (some 2),
      nd [.scopeExit [["root", "g1", "g2", "g3", "r"]]] [9],
      nd [retStatus 0] []] }] }

#eval expectEq "deepCursor: the model's rejections" (rejectionsIn hcells deepCursor) []
#guard settlesIn hcells deepCursor

/-! ## A reference an inner loop rebinds below a descending cursor

`r = &root^`; an outer loop whose body forms `k = &x`, holds an inner loop
that replaces `r^.val`, reads `k^` and rebinds `k = &r^.key`, and then
descends `r = &r^.next^`. At run time `k` names `x` or the key of `r`'s
current node, whose value field the write replaces: a sibling of the key
below one captured target, so the write ends nothing [REF-1, REF-2], as
`probeInnerKeeps` (`Fixtures/OwnershipProbes.lean`) has it for a `k` formed
before the inner loop.

In the first round of the summaries the outer head holds `r` as the static
shape `root^`, so the inner backedge delivers `k` as `root^.key`; from the
second on it holds the cover `root^.**`, and the inner backedge delivers
`k` as the key of the cover's current target. The header fold keeps the
first round's shape, which joins with the later location into a cover of
the inner header's own (REF-1's "does not narrow the settled header"), and
the write may then be a proper prefix of `k`'s target. Settling the inner
loop again from its seed, with the outer summary as settled, adds the later
location at a root the inner header does not hold for `k`, and the header
takes a delivered cover there as `k`'s own, at its anchor with the inner
header's identity and no suffix (`Loc.asOwn`) [REF-1]: the summaries are the
settled ones, and the same read is refused. Before #922 the header added the
location as delivered, under the outer header's identity, and under that
pass nothing was refused (`research/investigations/spec-redesign/LEAN-L4.md`,
block C's corrections). -/

def staleKey : Lowered := { prog := [{
    locals := [("root", "Box<Rec>", .own), ("x", "u64", .own), ("go", "bool", .own), ("again", "bool", .own),
      ("r", "Rec", .ref), ("k", "u64", .ref)],
    nodes := [
      nd [.init "root" (.leaf (lit (boxed (strct [u 1, storage 0 1 0 [none]]))))] [1],
      nd [.init "x" (.leaf (lit (u 5))), .init "go" (.leaf (lit (bool false))),
          .init "again" (.leaf (lit (bool false))), .formRef "r" (at_ "root" [.field 0])] [2],
      nd [.branch (B "go")] [3, 7],
      nd [.formRef "k" (B "x")] [4],
      nd [.branch (B "again")] [5, 6],
      nd [.assign (via "r" [.field 1]) (.leaf (lit (storage 0 1 0 [none]))), .read (via "k"),
          .formRef "k" (via "r" [.field 0])] [] (some 4),
      nd [.formRef "r" (via "r" [.field 2, .field 0]), .scopeExit [["k"]]] [] (some 2),
      nd [.scopeExit [["root", "x", "go", "again", "r"]]] [8],
      nd [retStatus 0] []] }] }

/-- `staleKey`'s one body. -/
def staleBody : Body T := match staleKey.prog with
  | b :: _ => b
  | [] => {}

/-- The summaries settled from none, as the analysis settles them. -/
def staleSettled : PassOut T × List (Nat × List (Holder T)) × Bool :=
  settle hcells (staleKey.pr 0) staleBody (summaryFuel staleBody) []

/-- The settled summaries with the inner header's (node 4) emptied: its loop
settled again from its seed. -/
def staleReseeded : PassOut T × List (Nat × List (Holder T)) × Bool :=
  settle hcells (staleKey.pr 0) staleBody (summaryFuel staleBody)
    (staleSettled.2.1.map fun (h, hs) => if h == 4 then (h, []) else (h, hs))

/-- A settled pass's rejections, as `analyzeBody` gives them. -/
def passRejections (po : PassOut T) : List String :=
  (po.rejections ++ loopRejections hcells (staleKey.pr 0) staleBody po).map fun r => s!"{r.rule} at node {r.node}"

#guard staleSettled.2.2 && staleReseeded.2.2
#eval expectEq "staleKey: the model's rejections" (rejectionsIn hcells staleKey) ["REF-2 at node 5"]
#eval expectEq "staleKey: the rejections under the inner loop settled again from its seed"
  (passRejections staleReseeded.1) ["REF-2 at node 5"]
#guard staleReseeded.2.1 == staleSettled.2.1

/-! ## Rebinding on a nested or breaking path, and one position under two alternatives

REF-1 gives a loop header's opaque identities to each reference variable that
a structurally continuing body path of the loop may rebind, one "for each
loop, holder, root, endpoint and sequence of step kinds". A rebinding inside an inner loop's body is
on a continuing path of both loops (`nestedRecapture`), and so is one on a
path that breaks out of the inner loop and goes on to the outer backedge
(`breakInnerAlias`), while one on a path that breaks out of the loop is on no
continuing path of it (`breakOnlyRebind`). One position under a variable's two
alternatives has one identity (`sharedPosition`, `sharedEntry`).

`nestedRecapture`: `r = &y`, then an outer loop of two iterations whose inner
loop forms `r = &x[i]` once, after which `i` is set to 1. The formation reads
`i` again in the second outer iteration while `r` holds what the first
selected, so a header that kept the formation's symbol would have it move
while a valid reference names it [REF-1]. The program is accepted and its run
is clean, every captured symbol kept (`CapturesKept`). -/

/-- `r = &y`, then an outer loop (head 2) of two iterations whose inner loop
(head 4) runs once and forms `r = &x[i]`, with `i` 0 and then 1. -/
def nestedRecapture : Lowered :=
  { prog := [{
      locals := [("x", "Array<u64>", .own), ("y", "u64", .own), ("i", "u64", .own), ("more", "bool", .own),
        ("again", "bool", .own), ("go", "bool", .own), ("r", "u64", .ref)],
      syms := [(10, "i")],
      nodes := [
        nd [.init "x" (.leaf (lit (full [u 1, u 2]))), .init "y" (.leaf (lit (u 0))), .init "i" (.leaf (lit (u 0))),
          .init "more" (.leaf (lit (bool true))), .init "again" (.leaf (lit (bool true))),
          .init "go" (.leaf (lit (bool true)))] [1],
        nd [.formRef "r" (B "y")] [2],
        nd [.branch (B "more")] [3, 10],
        nd [.assign (B "go") (.leaf (lit (bool true))), .scopeExit []] [4],
        nd [.branch (B "go")] [5, 7],
        nd [.formRef "r" (at_ "x" [.index "Array<u64>" 10])] [6],
        nd [.assign (B "go") (.leaf (lit (bool false))), .scopeExit []] [] (some 4),
        nd [.read (via "r"), .assign (B "i") (.leaf (lit (u 1))), .scopeExit []] [8],
        nd [.assign (B "more") (.leaf (bare (B "again"))), .scopeExit []] [9],
        nd [.assign (B "again") (.leaf (lit (bool false))), .scopeExit []] [] (some 2),
        nd [.scopeExit [["x", "y", "i", "more", "again", "go", "r"]]] [11],
        nd [retStatus 0] []] }],
    facts := [(0, .ltLen 10 (B "x"))] }

#eval expectEq "nestedRecapture's rejections" (rejectionsOf nestedRecapture) []
#guard premisesHold nestedRecapture
#eval expectEq "nestedRecapture's run" ((checkRun nestedRecapture).findings, (checkRun nestedRecapture).exit)
  ([], some 0)

/-! `breakInnerAlias`: `staleAlias`'s loop (`OwnershipCounterexamples.lean`)
with the formation `r = &x[i].0` moved into an inner loop (head 10) that it
leaves by a break. The formation is on no continuing path of the inner loop,
and on one of the outer loop (head 8), which therefore describes `r` with its
own identity `ι` in place of the formation's symbol [REF-1]. `q = &r^` takes
`x[ι].0` from the outer head, the write of `x[j]` with `i != j` is not judged
apart from it, and the read through `q` after the write is refused [REF-2]: in
the second iteration `q` holds the element the first selected, which the
write replaces. An outer header that kept the formation's symbol would judge
the write apart by the fact and accept the program. With the read before the
write (`breakInnerAliasReadFirst`) the program is accepted and its run is
clean. -/

/-- Symbol 0 is read from `i` and symbol 1 from `j`; the outer loop runs
twice, with `i`, `j` as 0, 2 and then 1, 0; the inner loop always breaks. -/
def breakInnerAlias : Lowered :=
  { prog := [{
      locals := [("x", "Slots<Box<u64>>", .own), ("y", "Box<u64>", .own), ("i", "u64", .own), ("j", "u64", .own),
        ("more", "bool", .own), ("again", "bool", .own), ("brk", "bool", .own), ("r", "u64", .ref),
        ("q", "u64", .ref)],
      syms := [(0, "i"), (1, "j")],
      nodes := [
        nd [.init "x" (.leaf (lit (full [boxed (u 1), boxed (u 2), boxed (u 3)])))] [1],
        nd [.init "y" (.leaf (lit (boxed (u 0))))] [2],
        nd [.init "i" (.leaf (lit (u 0)))] [3],
        nd [.init "j" (.leaf (lit (u 2)))] [4],
        nd [.init "more" (.leaf (lit (bool true)))] [5],
        nd [.init "again" (.leaf (lit (bool true)))] [6],
        nd [.init "brk" (.leaf (lit (bool true)))] [7],
        nd [.formRef "r" (at_ "y" [.field 0])] [8],
        nd [.branch (B "more")] [9, 19],
        nd [.formRef "q" (via "r")] [10],
        nd [.branch (B "brk")] [11, 12],
        nd [.formRef "r" (at_ "x" [.index "Slots<Box<u64>>" 0, .field 0])] [13],
        nd [.assign (B "brk") (.leaf (lit (bool true))), .scopeExit []] [] (some 10),
        nd [.assign (at_ "x" [.index "Slots<Box<u64>>" 1]) (.leaf (lit (boxed (u 9)))), .scopeExit []] [14],
        nd [.read (via "q")] [15],
        nd [.assign (B "i") (.leaf (lit (u 1))), .scopeExit []] [16],
        nd [.assign (B "j") (.leaf (lit (u 0))), .scopeExit []] [17],
        nd [.assign (B "more") (.leaf (bare (B "again"))), .scopeExit []] [18],
        nd [.assign (B "again") (.leaf (lit (bool false))), .scopeExit [["q"]]] [] (some 8),
        nd [.scopeExit [["x", "y", "i", "j", "more", "again", "brk", "r"]]] [20],
        nd [retStatus 0] []] }],
    facts := [(0, .ltLen 0 (B "x")), (0, .ltLen 1 (B "x")), (0, .ne 0 1)] }

#eval expectEq "breakInnerAlias's rejections" (rejectionsOf breakInnerAlias) ["REF-2 at node 14"]
#guard factsHoldAt breakInnerAlias fun j => decide (8 ≤ j) && decide (j < 19)

/-- `breakInnerAlias` with the read through `q` before the write of `x[j]`. -/
def breakInnerAliasReadFirst : Lowered :=
  let b := breakInnerAlias.prog.getD 0 {}
  let nodes := (b.nodes.set 13 (nd [.read (via "q")] [14])).set 14
    (nd [.assign (at_ "x" [.index "Slots<Box<u64>>" 1]) (.leaf (lit (boxed (u 9)))), .scopeExit []] [15])
  { breakInnerAlias with prog := [{ b with nodes }] }

#eval expectEq "breakInnerAliasReadFirst's rejections" (rejectionsOf breakInnerAliasReadFirst) []
#guard premisesHold breakInnerAliasReadFirst
#eval expectEq "breakInnerAliasReadFirst's run"
  ((checkRun breakInnerAliasReadFirst).findings, (checkRun breakInnerAliasReadFirst).exit) ([], some 0)

/-! `breakOnlyRebind`: `r = &x[i].0` before a loop (head 2) that writes `x[j]`
with `i != j`, reads through `r`, and rebinds `r = &y.0` only on the path that
breaks out of it. No continuing path of the loop rebinds `r`, so the head
keeps the formation's symbol, the write is judged apart from `r` by the fact,
and the program is accepted with a clean run [REF-1, REF-2]. A header that
took the breaking path for a continuing one would give `r` its identity and
refuse the read at node 4. -/

/-- Symbol 0 is read from `i` and symbol 1 from `j`; the loop writes `x[2]`,
then `x[1]`, and breaks in its second iteration. -/
def breakOnlyRebind : Lowered :=
  { prog := [{
      locals := [("x", "Slots<Box<u64>>", .own), ("y", "Box<u64>", .own), ("i", "u64", .own), ("j", "u64", .own),
        ("more", "bool", .own), ("stop", "bool", .own), ("r", "u64", .ref)],
      syms := [(0, "i"), (1, "j")],
      nodes := [
        nd [.init "x" (.leaf (lit (full [boxed (u 1), boxed (u 2), boxed (u 3)]))),
          .init "y" (.leaf (lit (boxed (u 0)))), .init "i" (.leaf (lit (u 0))), .init "j" (.leaf (lit (u 2))),
          .init "more" (.leaf (lit (bool true))), .init "stop" (.leaf (lit (bool false)))] [1],
        nd [.formRef "r" (at_ "x" [.index "Slots<Box<u64>>" 0, .field 0])] [2],
        nd [.branch (B "more")] [3, 9],
        nd [.assign (at_ "x" [.index "Slots<Box<u64>>" 1]) (.leaf (lit (boxed (u 9)))), .scopeExit []] [4],
        nd [.read (via "r")] [5],
        nd [.branch (B "stop")] [6, 7],
        nd [.formRef "r" (at_ "y" [.field 0])] [9],
        nd [.assign (B "j") (.leaf (lit (u 1))), .scopeExit []] [8],
        nd [.assign (B "stop") (.leaf (lit (bool true))), .scopeExit []] [] (some 2),
        nd [.read (via "r")] [10],
        nd [.scopeExit [["x", "y", "i", "j", "more", "stop", "r"]]] [11],
        nd [retStatus 0] []] }],
    facts := [(0, .ltLen 0 (B "x")), (0, .ltLen 1 (B "x")), (0, .ne 0 1)] }

#eval expectEq "breakOnlyRebind's rejections" (rejectionsOf breakOnlyRebind) []
#guard premisesHold breakOnlyRebind
#eval expectEq "breakOnlyRebind's run" ((checkRun breakOnlyRebind).findings, (checkRun breakOnlyRebind).exit)
  ([], some 0)

/-! `sharedPosition`: `r = &x[k].0.0` enters a loop (head 2) whose body
rebinds `r` to `x[i].0.0` in one iteration and to `x[j].1` in the next. The
two alternatives' index selectors stand at one position, `x[_]`, so they have
one identity `ι`; the backedge's `x[ι].1` is not among the entering shapes, so
the head takes their longest common definitely identical prefix `x[ι]` and
appends `**` [REF-1]. The program is accepted and its run is clean. -/

/-- Symbols 20, 21 and 22 are read from `k`, `i` and `j`, which are 2, 0
and 1. -/
def sharedPosition : Lowered :=
  { prog := [{
      locals := [("x", "Array<Outer>", .own), ("i", "u64", .own), ("j", "u64", .own), ("k", "u64", .own),
        ("more", "bool", .own), ("again", "bool", .own), ("pick", "bool", .own), ("r", "u64", .ref)],
      syms := [(20, "k"), (21, "i"), (22, "j")],
      nodes := [
        nd [.init "x" (.leaf (lit (full [outerOf 1, outerOf 2, outerOf 3]))), .init "i" (.leaf (lit (u 0))),
          .init "j" (.leaf (lit (u 1))), .init "k" (.leaf (lit (u 2))), .init "more" (.leaf (lit (bool true))),
          .init "again" (.leaf (lit (bool true))), .init "pick" (.leaf (lit (bool true)))] [1],
        nd [.formRef "r" (at_ "x" [.index "Array<Outer>" 20, .field 0, .field 0])] [2],
        nd [.branch (B "more")] [3, 9],
        nd [.branch (B "pick")] [4, 5],
        nd [.formRef "r" (at_ "x" [.index "Array<Outer>" 21, .field 0, .field 0])] [6],
        nd [.formRef "r" (at_ "x" [.index "Array<Outer>" 22, .field 1])] [6],
        nd [.read (via "r"), .assign (B "pick") (.leaf (lit (bool false))), .scopeExit []] [7],
        nd [.assign (B "more") (.leaf (bare (B "again"))), .scopeExit []] [8],
        nd [.assign (B "again") (.leaf (lit (bool false))), .scopeExit []] [] (some 2),
        nd [.read (via "r")] [10],
        nd [.scopeExit [["x", "i", "j", "k", "more", "again", "pick", "r"]]] [11],
        nd [retStatus 0] []] }],
    facts := [(0, .ltLen 20 (B "x")), (0, .ltLen 21 (B "x")), (0, .ltLen 22 (B "x"))] }

#eval expectEq "sharedPosition's rejections" (rejectionsOf sharedPosition) []
#guard premisesHold sharedPosition
#eval expectEq "sharedPosition's run" ((checkRun sharedPosition).findings, (checkRun sharedPosition).exit)
  ([], some 0)

/-! The descriptions and rebound variables the sections above give, by
REF-1: each head describes `r` by its own identity, the inner head of
`breakInnerAlias` rebinds nothing and its outer head both `q` and `r`, and
`breakOnlyRebind`'s head rebinds nothing. -/

/-- The single body of a lowering. -/
def bodyOf (L : Lowered) : Body T := L.prog.getD 0 {}

#eval expectEq "nestedRecapture's variables the outer and inner loops may rebind"
  (reboundAt (bodyOf nestedRecapture) 2, reboundAt (bodyOf nestedRecapture) 4) (["r"], ["r"])
#eval expectEq "the symbols nestedRecapture's references valid at the outer head name"
  (heldSymsAt nestedRecapture (0, 2)) [.header 2 "r" (.binding "x") [.index] 0]
#eval expectEq "the symbols nestedRecapture's references valid at the inner head name"
  (heldSymsAt nestedRecapture (0, 4)) [.header 4 "r" (.binding "x") [.index] 0]
#eval expectEq "breakInnerAlias's variables the outer and inner loops may rebind"
  (reboundAt (bodyOf breakInnerAlias) 8, reboundAt (bodyOf breakInnerAlias) 10) (["q", "r"], [])
#eval expectEq "breakOnlyRebind's variables its loop may rebind" (reboundAt (bodyOf breakOnlyRebind) 2) []
#eval expectEq "the symbols breakOnlyRebind's references valid at its head name"
  (heldSymsAt breakOnlyRebind (0, 2)) [0]

/-- Whether a location is a cover anchored at the place of binding `root`
and steps `steps`. -/
def coverAt (root : String) (steps : List (StepR T)) : Loc T → Bool
  | .cover a _ _ _ => a.root == .binding root && a.steps == steps
  | .path _ => false

#eval expectEq "sharedPosition's identities at its head" (heldSymsAt sharedPosition (0, 2))
  [.header 2 "r" (.binding "x") [.index] 0]
#eval expectEq "sharedPosition's description of r under x at its head, as covers anchored at x[ι]"
  (((locationsAt sharedPosition 2 "r").filter (·.root == .binding "x")).map
    (coverAt "x" [.index "Array<Outer>" (.header 2 "r" (.binding "x") [.index] 0)])) [true]

/-! `sharedEntry`: `r` enters a loop (head 4) as the join of two locations and
the body rebinds it to `x[k].1`. Two locations of `x` that differ in the
captured index share the identity `ι` of that index, and a location of `y`
beside one of `x`, in either order, leaves it as it is, so under `x` the head
holds the one cover `x[ι].**` [REF-1]. Identities that counted a variable's
alternatives would lose the element step in the first case, and in one of the
two orders. -/

/-- Symbols 20, 21 and 22 are read from `i`, `j` and `k`, which are 0, 1
and 2. The run takes the first location and one iteration. -/
def sharedEntry (first second : RPlace T) : Lowered :=
  { prog := [{
      locals := [("x", "Array<Outer>", .own), ("y", "Array<Outer>", .own), ("i", "u64", .own), ("j", "u64", .own),
        ("k", "u64", .own), ("more", "bool", .own), ("pick", "bool", .own), ("r", "u64", .ref)],
      syms := [(20, "i"), (21, "j"), (22, "k")],
      nodes := [
        nd [.init "x" (.leaf (lit (full [outerOf 1, outerOf 2, outerOf 3]))),
          .init "y" (.leaf (lit (full [outerOf 4, outerOf 5, outerOf 6]))), .init "i" (.leaf (lit (u 0))),
          .init "j" (.leaf (lit (u 1))), .init "k" (.leaf (lit (u 2))), .init "more" (.leaf (lit (bool true))),
          .init "pick" (.leaf (lit (bool true)))] [1],
        nd [.branch (B "pick")] [2, 3],
        nd [.formRef "r" first] [4],
        nd [.formRef "r" second] [4],
        nd [.branch (B "more")] [5, 7],
        nd [.formRef "r" (at_ "x" [.index "Array<Outer>" 22, .field 1])] [6],
        nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 4),
        nd [.read (via "r")] [8],
        nd [.scopeExit [["x", "y", "i", "j", "k", "more", "pick", "r"]]] [9],
        nd [retStatus 0] []] }],
    facts := [(0, .ltLen 20 (B "x")), (0, .ltLen 21 (B "x")), (0, .ltLen 22 (B "x")), (0, .ltLen 20 (B "y")),
      (0, .ltLen 21 (B "y"))] }

/-- The three pairs of entering locations: two elements of `x`, then an
element of `x` and one of `y` in both orders. -/
def sharedEntries : List Lowered :=
  let leaf := fun (x : String) (i : Nat) => at_ x [.index "Array<Outer>" i, .field 0, .field 0]
  [sharedEntry (leaf "x" 20) (leaf "x" 21), sharedEntry (leaf "x" 20) (leaf "y" 21),
    sharedEntry (leaf "y" 20) (leaf "x" 21)]

#eval expectEq "sharedEntry's rejections" (sharedEntries.map rejectionsOf) [[], [], []]
#guard sharedEntries.all premisesHold
#eval expectEq "sharedEntry's runs" (sharedEntries.map fun L => ((checkRun L).findings, (checkRun L).exit))
  [([], some 0), ([], some 0), ([], some 0)]
#eval expectEq "sharedEntry's description of r under x at its head, as covers anchored at x[ι]"
  (sharedEntries.map fun L => ((locationsAt L 4 "r").filter (·.root == .binding "x")).map
    (coverAt "x" [.index "Array<Outer>" (.header 4 "r" (.binding "x") [.index] 0)]))
  [[true], [true], [true]]

/-! `replacedRebinding`: `x = &e`, then a loop whose body uses `x^`, declares
`y`, binds `x = &y` and then `x = &e` again, and leaves `y`'s scope at the
backedge. The backedge delivers `x` on `e` alone, so the head's description
names no binding that is dead there and `x` is valid: the program is accepted
whether the use reads or writes [REF-1]. In `carriedRebinding` the last
rebinding is left out, the backedge delivers `x` on `y`, whose scope ends on
that edge, and the use is refused [REF-2]. -/

/-- The loop with `use` as its use of `x^` and `last` as the body's last
rebinding of `x`; it runs twice. -/
def rebindingLoop (use : Ev T) (last : List (Ev T)) : Lowered :=
  { prog := [{
      locals := [("e", "u64", .own), ("total", "u64", .own), ("more", "bool", .own), ("again", "bool", .own),
        ("y", "u64", .own), ("x", "u64", .ref)],
      nodes := [
        nd [.init "e" (.leaf (lit (u 7))), .init "total" (.leaf (lit (u 0))),
          .init "more" (.leaf (lit (bool true))), .init "again" (.leaf (lit (bool true)))] [1],
        nd [.formRef "x" (B "e")] [2],
        nd [.branch (B "more")] [3, 9],
        nd [use, .scopeExit []] [4],
        nd [.init "y" (.leaf (lit (u 5)))] [5],
        nd [.formRef "x" (B "y")] [6],
        nd last [7],
        nd [.assign (B "more") (.leaf (bare (B "again"))), .scopeExit []] [8],
        nd [.assign (B "again") (.leaf (lit (bool false))), .scopeExit [["y"]]] [] (some 2),
        nd [.scopeExit [["e", "total", "more", "again", "x"]]] [10],
        nd [retStatus 0] []] }] }

/-- `total = x^` and `x^ = 1`. -/
def loopUses : List (Ev T) :=
  [.assign (B "total") (.leaf (bare (via "x"))), .assign (via "x") (.leaf (lit (u 1)))]

def replacedRebinding : List Lowered := loopUses.map (rebindingLoop · [.formRef "x" (B "e")])
def carriedRebinding : List Lowered := loopUses.map (rebindingLoop · [])

#eval expectEq "replacedRebinding's rejections, read and write" (replacedRebinding.map rejectionsOf) [[], []]
#guard replacedRebinding.all premisesHold
#eval expectEq "replacedRebinding's runs"
  (replacedRebinding.map fun L => ((checkRun L).findings, (checkRun L).exit)) [([], some 0), ([], some 0)]
#guard replacedRebinding.all fun L => (locationsAt L 2 "x").map (·.root) == [.binding "e"]
#eval expectEq "carriedRebinding's rejections, read and write" (carriedRebinding.map rejectionsOf)
  [["REF-2 at node 3"], ["REF-2 at node 3"]]

/-! `enteringProjection`: the outer head (1) describes `q` as a cover of `e`.
The inner loop (head 8) is entered with `x` on `q^.0` or `z.0`, and its body
writes through `x`, reads `q^.1` and rebinds `x = &z.0`, a shape `x` entered
with. The inner head holds `x` as its own cover of `e`, with no suffix below
`q`'s target [REF-1], so the write may replace a proper prefix of the place
`q` names and the read after it is refused [REF-2]. With a read of `x^` in
place of the write the program is accepted and its run is clean. The write is
refused too where `x` enters on `q^.0` alone, although it then never reaches a
prefix of the place `q` names: the inner head's description keeps no relation
to `q`'s target, a loss of precision REF-1 has (`LEAN-L4.md`, "What a header's
cover forgets"). -/

/-- `use` is the inner body's use of `x`, and `second` the location the
untaken arm enters `x` on. -/
def enteringProjection (use : Ev T) (second : RPlace T := at_ "z" [.field 0]) : Lowered :=
  { prog := [{
      locals := [("e", "OuterPair", .own), ("z", "Outer", .own), ("more", "bool", .own), ("first", "bool", .own),
        ("pick", "bool", .own), ("inner", "bool", .own), ("q", "Outer", .ref), ("x", "Inner", .ref)],
      nodes := [
        nd [.init "e" (.leaf (lit (strct [outerOf 1, outerOf 2]))), .init "z" (.leaf (lit (outerOf 3))),
          .init "more" (.leaf (lit (bool true))), .init "first" (.leaf (lit (bool true))),
          .init "pick" (.leaf (lit (bool true))), .init "inner" (.leaf (lit (bool true))),
          .formRef "q" (at_ "e" [.field 0])] [1],
        nd [.branch (B "more")] [2, 15],
        nd [.branch (B "first")] [3, 5],
        nd [.formRef "q" (at_ "e" [.field 1])] [4],
        nd [.assign (B "first") (.leaf (lit (bool false))), .scopeExit []] [] (some 1),
        nd [.branch (B "pick")] [6, 7],
        nd [.formRef "x" (via "q" [.field 0])] [8],
        nd [.formRef "x" second] [8],
        nd [.branch (B "inner")] [9, 13],
        nd [use, .scopeExit []] [10],
        nd [.read (via "q" [.field 1])] [11],
        nd [.formRef "x" (at_ "z" [.field 0])] [12],
        nd [.assign (B "inner") (.leaf (lit (bool false))), .scopeExit []] [] (some 8),
        nd [.formRef "q" (at_ "e" [.field 0])] [14],
        nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit [["x"]]] [] (some 1),
        nd [.scopeExit [["e", "z", "more", "first", "pick", "inner", "q"]]] [16],
        nd [retStatus 0] []] }] }

#eval expectEq "enteringProjection's rejections with the write"
  (rejectionsOf (enteringProjection (.assign (via "x") (.leaf (lit (strct [u 9])))))) ["REF-2 at node 10"]
#eval expectEq "enteringProjection's rejections with the write, entered below q's target alone"
  (rejectionsOf (enteringProjection (.assign (via "x") (.leaf (lit (strct [u 9])))) (via "q" [.field 0])))
  ["REF-2 at node 10"]
#eval expectEq "enteringProjection's rejections with the read"
  (rejectionsOf (enteringProjection (.read (via "x" [.field 0])))) []
#guard premisesHold (enteringProjection (.read (via "x" [.field 0])))
#eval expectEq "enteringProjection's run with the read"
  ((checkRun (enteringProjection (.read (via "x" [.field 0])))).findings,
    (checkRun (enteringProjection (.read (via "x" [.field 0])))).exit) ([], some 0)

/-! `reboundAt` over bodies with no events but the bindings, read against
REF-1's structurally continuing body paths: a `continue` of the outer loop
from inside an inner loop is a continuing path of the outer loop and leaves
the inner one; a binding at the head is on every continuing path; a binding
before or after the loop is on none; and a node that is no head rebinds
none. -/

/-- Outer loop 1 (backedges from 4 and 6), inner loop 2 (backedge from 5); 4
continues the outer loop from inside the inner one; 7 follows the outer
loop. -/
def continueOuter : Body T :=
  { nodes := [
      nd [.formRef "a" (B "v")] [1],
      nd [] [2, 7],
      nd [] [3, 6],
      nd [] [4, 5],
      nd [.formRef "c" (B "v")] [] (some 1),
      nd [.formRef "d" (B "v")] [] (some 2),
      nd [.formRef "e" (B "v")] [] (some 1),
      nd [.formRef "f" (B "v")] [8],
      nd [] []] }

#eval expectEq "continueOuter's variables loops 1 and 2 may rebind, and node 3's"
  (reboundAt continueOuter 1, reboundAt continueOuter 2, reboundAt continueOuter 3)
  (["c", "d", "e"], ["d"], [])

/-- A loop at 1 whose head binds `n` by a selection and whose body forms a
range `w`. -/
def headBinds : Body T :=
  { nodes := [
      nd [] [1],
      nd [.selectRef (B "v") 0 [("n", 0)]] [2, 3],
      nd [.formRange "w" (B "v") 0 1] [] (some 1),
      nd [] []] }

#eval expectEq "headBinds's variables its loop may rebind" (reboundAt headBinds 1) ["n", "w"]

end OwnHeaderTesting
