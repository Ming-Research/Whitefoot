import Fixtures.OwnershipCounterexamples

/-!
# Tests of the loop-header summaries of part L4 against REF-1 and REF-2

Each check states what a sentence of `spec/next/kernel-spec.md` gives of a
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
verdict depends on what a header's summary keeps of an earlier round.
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
  { name := "Box<Rec>", fields := ["Rec"], releaseAction := true }]

/-- The row of a type, from `hrows` and the fixtures'. -/
def hrow (t : T) : TRow := ((hrows ++ rows).find? (·.name == t)).getD { name := t }

/-- The cells chapter 7 reads, from `hrow`. -/
def hcells : TypeCells T where
  copy t := (hrow t).copy
  drop t := (hrow t).drop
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
  releaseAction t := (hrow t).releaseAction
  word := "u64"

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

end OwnHeaderTesting
