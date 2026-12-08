import Fixtures.OwnershipCounterexamples

/-!
# Probes of part L4's block E (#818): edges, loop heads, scope exits and owed steps

Each section holds one program the model accepts and the run of its lowering,
with what the run shows of a statement block E proves (`EdgeKeepsAgreement`,
`ScopeExitStepAgrees`, `OwedStepAgrees`) or of the invariant they keep
(`FramesAgree`). An `#eval expectEq` fails the build with the value the run
gave where it is not the value written here, so a build that passes confirms
each value. `research/investigations/spec-redesign/LEAN-L4.md` records what
each probe showed; the work that corrects the statements moves the confirmed
instances into `OwnershipCounterexamples.lean` and deletes this file.
-/

namespace OwnJoinProbe

open Kernel OwnFixture OwnCounter

/-- The machine, and the values its run gave the captured symbols, at the
`n`th step, counting from 0, that a strand's running frame takes at point
`pt`. -/
def arrivalFrom (L : Lowered) (pt : Pt) : Nat → Nat → Machine Pt → Vals → Option (Machine Pt × Vals)
  | 0, _, _, _ => none
  | fuel + 1, n, m, vals =>
    if m.ended.isSome then none else
    let vals := stepVals L m vals
    let here := stepsAt m (· == pt)
    if here && n == 0 then some (m, vals) else
    match pick L {} m with
    | some m' => arrivalFrom L pt fuel (if here then n - 1 else n) m' vals
    | none => none

/-- The machine at the `n`th step at point `pt` of a run from its start. -/
def arrival (L : Lowered) (pt : Pt) (n : Nat := 0) : Option (Machine Pt × Vals) :=
  arrivalFrom L pt 400 n (Machine.start L) []

/-- Whether the root frame, at its `n`th step at point `pt`, agrees with the
analysis's state after node `j` of its function, and whether it agrees with
the state on entry to node `k`: the two sides of `EdgeKeepsAgreement` for the
edge from `j` to `k`, in the store and the trace of that machine. -/
def agreesAt (L : Lowered) (pt : Pt) (j k : Nat) (n : Nat := 0) : Option (Bool × Bool) :=
  match arrival L pt n, L.prog[pt.1]? with
  | some (m, vals), some b =>
    match rootFrame m with
    | some (_, f) =>
      let an := analyzeBody cells (L.pr pt.1) b
      match (an.pass.outs[j]?).bind id, (an.pass.ins[k]?).bind id with
      | some o, some a =>
        let val := valOf vals f.act
        some (frameAgrees cells val m.store m.trace b f.act [] o,
          frameAgrees cells val m.store m.trace b f.act [] a)
      | _, _ => none
    | none => none
  | _, _ => none

/-- Whether the root frame of machine `m` agrees with the analysis's state on
entry to its node, under a valuation. -/
def rootAgrees (L : Lowered) (m : Machine Pt) (val : ActId → Valuation) : Bool :=
  match rootFrame m with
  | some (_, f) =>
    match L.prog[f.point.1]? with
    | some b =>
      match ((analyzeBody cells (L.pr f.point.1) b).pass.ins[f.point.2]?).bind id with
      | some a => frameAgrees cells (val f.act) m.store m.trace b f.act [] a
      | none => false
    | none => false
  | none => false

/-- Each machine a run passes, with the values the run gave the captured
symbols so far. -/
def machinesFrom (L : Lowered) : Nat → Machine Pt → Vals → List (Machine Pt × Vals)
  | 0, _, _ => []
  | fuel + 1, m, vals =>
    if m.ended.isSome then [] else
    let vals := stepVals L m vals
    match pick L {} m with
    | some m' => (m, vals) :: machinesFrom L fuel m' vals
    | none => [(m, vals)]

/-- The machines of a run at which the root frame is at point `pt`: the
number of steps the strand owes there, and whether the frame agrees with the
analysis's state on entry to its node. -/
def trailAt (L : Lowered) (pt : Pt) : List (Nat × Bool) :=
  (machinesFrom L 400 (Machine.start L) []).filterMap fun (m, vals) =>
    match rootFrame m with
    | some (st, f) => if f.point == pt then some (st.pending.length, rootAgrees L m (valOf vals)) else none
    | none => none

/-- The conjuncts of `RealizesProgram` that judge the program alone and that a
program misses, the two conditions of `programFormed` on edges and written
places apart. -/
def missedConjuncts (L : Lowered) : List String :=
  let cs : List (String × Bool) :=
    [("accepted", accepted cells L.pr L.prog), ("programNodesFormed", programNodesFormed cells L.pr L.prog),
     ("programArgsApart", programArgsApart cells L.pr L.prog), ("callsTyped", callsTyped cells L.prog),
     ("tailArgsFromParams", tailArgsFromParams cells L.pr L.prog),
     ("edgesFormed", L.prog.all (·.edgesFormed)), ("placesFormed", L.prog.all (·.placesFormed))]
  (cs.filterMap fun (n, ok) => if ok then none else some n) ++ rowsMissed L

/-! ## A successor edge that does not go forward

Node 1 moves `x` and names itself as its successor. Its state on entry joins
its forward predecessors only (`preds`), so it holds `x` live, and the state
after it does not. -/

/-- `x` initialized, then `y = move x` in a node that is its own successor. -/
def backSucc : Lowered :=
  { prog := [{
      locals := [("x", "Box<u64>", .own), ("y", "Box<u64>", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (boxed (u 1))))] [1],
        nd [.init "y" (.leaf (mv (B "x")))] [1]] }] }

#eval expectEq "backSucc: the conjuncts it misses" (missedConjuncts backSucc) ["edgesFormed"]
#eval expectEq "backSucc: steps that do not realize their node" ((checkRun backSucc).of "realizes") []
#eval expectEq "backSucc: the edge from node 1 to node 1" (agreesAt backSucc (0, 1) 1 1 1) (some (true, false))
#eval expectEq "backSucc: ConsumedNotReused" ((checkRun backSucc).of "ConsumedNotReused") ["function 0 node 1: x"]

/-! ## A reference variable bound on one edge into a join

`r` is bound on the branch's true edge only; the run takes the false edge.
`joinHolders` keeps a holder that one input lacks, valid. -/

/-- A branch on `c`, false, whose true edge forms `r = &x`, then the join. -/
def oneSided : Lowered :=
  { prog := [{
      locals := [("x", "u64", .own), ("c", "bool", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit (u 1)))] [1],
        nd [.init "c" (.leaf (lit (bool false)))] [2],
        nd [.branch (B "c")] [3, 4],
        nd [.formRef "r" (B "x")] [4],
        nd [.scopeExit [["x", "c", "r"]]] [5],
        nd [retStatus 0] []] }] }

#eval expectEq "oneSided: the conjuncts it misses" (missedConjuncts oneSided) []
#eval expectEq "oneSided: steps that do not realize their node" ((checkRun oneSided).of "realizes") []
#eval expectEq "oneSided: the edge from node 2 to node 4" (agreesAt oneSided (0, 4) 2 4) (some (true, false))
#eval expectEq "oneSided: StaticValidityIsRefValid" ((checkRun oneSided).of "StaticValidityIsRefValid")
  ["function 0 node 4: r"]
#eval expectEq "oneSided: FrameAgrees" ((checkRun oneSided).of "FrameAgrees") ["function 0 node 4"]

/-! ## A reference variable that leaves scope on a backedge

`r` is in scope at the loop's head, and the body's scope exit names it.
`headerHolders` leaves a head's holder that a backedge's state lacks as it
is. -/

/-- `r = &x`, then a loop whose body ends `r`'s scope before its backedge. -/
def exitedInLoop : Lowered :=
  { prog := [{
      locals := [("x", "u64", .own), ("more", "bool", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit (u 1)))] [1],
        nd [.init "more" (.leaf (lit (bool true)))] [2],
        nd [.formRef "r" (B "x")] [3],
        nd [.branch (B "more")] [4, 5],
        nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit [["r"]]] [] (some 3),
        nd [.scopeExit [["x", "more"]]] [6],
        nd [retStatus 0] []] }] }

#eval expectEq "exitedInLoop: the conjuncts it misses" (missedConjuncts exitedInLoop) []
#eval expectEq "exitedInLoop: steps that do not realize their node" ((checkRun exitedInLoop).of "realizes") []
#eval expectEq "exitedInLoop: the states of the backedge, in the store before r is bound"
  (agreesAt exitedInLoop (0, 2) 4 3) (some (true, false))
#eval expectEq "exitedInLoop: the head's machines" (trailAt exitedInLoop (0, 3)) [(0, true), (1, false), (0, false)]
#eval expectEq "exitedInLoop: StaticValidityIsRefValid" ((checkRun exitedInLoop).of "StaticValidityIsRefValid")
  ["function 0 node 3: r", "function 0 node 5: r"]

/-! ## A second loop entered after a loop that moves a cursor

The first loop rebinds `r` below itself, so its head's summary is a cover of
`o`. The second loop's head was first given `r`'s entering path `o`, and
`overrideHolders` then puts that summary in place of what the entering edge
gives in every later round. After the loops a write of `o.0` ends the
reference by the trace and not by the judgment. -/

/-- `r = &o`; a loop that sets `r = &r^.0.0`; a second loop; then `o.0` is
assigned. -/
def twoLoops : Lowered :=
  { prog := [{
      locals := [("o", "Outer", .own), ("more", "bool", .own), ("r", "Outer", .ref)],
      nodes := [
        nd [.init "o" (.leaf (lit (strct [strct [u 1], u 2])))] [1],
        nd [.init "more" (.leaf (lit (bool true)))] [2],
        nd [.formRef "r" (B "o")] [3],
        nd [.branch (B "more")] [4, 5],
        nd [.assign (B "more") (.leaf (lit (bool false))), .formRef "r" (via "r" [.field 0, .field 0]),
            .scopeExit []] [] (some 3),
        nd [.branch (B "more")] [6, 7],
        nd [] [] (some 5),
        nd [.assign (at_ "o" [.field 0]) (.leaf (lit (strct [u 9]))), .scopeExit []] [8],
        nd [.scopeExit [["o", "more", "r"]]] [9],
        nd [retStatus 0] []] }] }

#eval expectEq "twoLoops: the conjuncts it misses" (missedConjuncts twoLoops) []
#eval expectEq "twoLoops: steps that do not realize their node" ((checkRun twoLoops).of "realizes") []
#eval expectEq "twoLoops: the edge from node 3 to node 5" (agreesAt twoLoops (0, 5) 3 5) (some (true, false))
#eval expectEq "twoLoops: StaticValidityIsRefValid" ((checkRun twoLoops).of "StaticValidityIsRefValid")
  ["function 0 node 8: r"]
#eval expectEq "twoLoops: the first frame that does not agree" ((checkRun twoLoops).of "FrameAgrees").head?
  (some "function 0 node 5")

/-! ## A loop whose head is node 0

`runPass` gives node 0 the entry state whatever its summary, so a reference
parameter the loop rebinds is held, at the head, as naming its entry
target. -/

/-- `f(r, y, flag)`: a loop from node 0 that sets `r = &y` once. -/
def entryHead : Lowered :=
  { prog := [
    { locals := [("x", "u64", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (u 1)))] [1],
        nd [.call 1 [.ref (B "x"), .own (lit (u 5)), .own (lit (bool true))] [] none false] [2],
        nd [.scopeExit [["x"]]] [3],
        nd [retStatus 0] []] },
    { params := [("r", "u64", .ref), ("y", "u64", .own), ("flag", "bool", .own)],
      nodes := [
        nd [.branch (B "flag")] [1, 2],
        nd [.assign (B "flag") (.leaf (lit (bool false))), .formRef "r" (B "y"), .scopeExit []] [] (some 0),
        nd [.scopeExit [["y", "flag"]]] [3],
        nd [retUnit] []] }] }

#eval expectEq "entryHead: the conjuncts it misses" (missedConjuncts entryHead) []
#eval expectEq "entryHead: steps that do not realize their node" ((checkRun entryHead).of "realizes") []
#eval expectEq "entryHead: the backedge from node 1 to node 0" (agreesAt entryHead (1, 0) 1 0 1) (some (true, false))
#eval expectEq "entryHead: StaticValidityIsRefValid" ((checkRun entryHead).of "StaticValidityIsRefValid")
  ["function 1 node 3: r"]
#eval expectEq "entryHead: the first frame that does not agree" ((checkRun entryHead).of "FrameAgrees").head?
  (some "function 1 node 0")

/-! ## A range reference carried around a loop that slices it again

The head's summary of `part` is a cover whose anchor `a[0..4]` selects the
range's elements. `locHolds` asks that a place the anchor selects cover the
reference's base `a`, which no element does. -/

/-- `part = &a[0..4]`, then a loop that sets `part = &part^[1..3]`. -/
def resliced : Lowered :=
  { prog := [{
      locals := [("a", "Array<u8>", .own), ("more", "bool", .own), ("part", "Array<u8>", .ref)],
      nodes := [
        nd [.init "a" (.leaf (lit (full [.int 8 false 0, .int 8 false 0, .int 8 false 0, .int 8 false 0])))] [1],
        nd [.init "more" (.leaf (lit (bool true)))] [2],
        nd [.formRange "part" (B "a") 0 4] [3],
        nd [.branch (B "more")] [4, 5],
        nd [.assign (B "more") (.leaf (lit (bool false))), .formRange "part" (via "part") 1 3, .scopeExit []] []
          (some 3),
        nd [.scopeExit [["a", "more", "part"]]] [6],
        nd [retStatus 0] []] }],
    facts := [(0, .le 0 4), (0, .leLen 4 (B "a")), (0, .le 1 3),
      (0, .leLen 3 (at_ "a" [.range "Array<u8>" 0 4])), (0, .leLen 3 (via "part"))] }

#eval expectEq "resliced: the conjuncts it misses" (missedConjuncts resliced) []
#eval expectEq "resliced: the edge from node 2 to node 3" (agreesAt resliced (0, 3) 2 3) (some (true, true))
#eval expectEq "resliced: FrameAgrees" ((checkRun resliced).of "FrameAgrees") []
#eval expectEq "resliced: the first step that does not realize its node" (firstUnrealized resliced) none

/-! ## A formation that captures its index again

`r = &y` enters the loop, whose body forms `r = &x[i]`. The head's summary
adds the root `x` with the path `x[i]`, whose captured symbol the formation
captures again in the next iteration, while `r` holds the element the last
one selected. -/

/-- `r = &y`, then a loop that forms `r = &x[i]` twice, with `i` 0 and 1. -/
def recaptured : Lowered :=
  { prog := [{
      locals := [("x", "Array<u64>", .own), ("y", "u64", .own), ("i", "u64", .own), ("more", "bool", .own),
        ("again", "bool", .own), ("r", "u64", .ref)],
      syms := [(10, "i")],
      nodes := [
        nd [.init "x" (.leaf (lit (full [u 1, u 2])))] [1],
        nd [.init "y" (.leaf (lit (u 0)))] [2],
        nd [.init "i" (.leaf (lit (u 0)))] [3],
        nd [.init "more" (.leaf (lit (bool true)))] [4],
        nd [.init "again" (.leaf (lit (bool true)))] [5],
        nd [.formRef "r" (B "y")] [6],
        nd [.branch (B "more")] [7, 11],
        nd [.formRef "r" (at_ "x" [.index "Array<u64>" 10])] [8],
        nd [.assign (B "i") (.leaf (lit (u 1))), .scopeExit []] [9],
        nd [.assign (B "more") (.leaf (bare (B "again"))), .scopeExit []] [10],
        nd [.assign (B "again") (.leaf (lit (bool false))), .scopeExit []] [] (some 6),
        nd [.scopeExit [["x", "y", "i", "more", "again", "r"]]] [12],
        nd [retStatus 0] []] }],
    facts := [(0, .ltLen 10 (B "x"))] }

#eval expectEq "recaptured: the conjuncts it misses" (missedConjuncts recaptured) []
#eval expectEq "recaptured: steps that do not realize their node" ((checkRun recaptured).of "realizes") []
#eval expectEq "recaptured: the formation's machines" (trailAt recaptured (0, 7)) [(0, true), (0, false)]
#eval expectEq "recaptured: FrameAgrees" ((checkRun recaptured).of "FrameAgrees") ["function 0 node 7"]

/-! ## The valuation at a machine that owes a step

`r = &x[i]` captures `i` as 0, and the next node sets `i` to 1 and owes a
release. At the machine that owes it the frame agrees under the run's
valuation and does not under one that gives the symbol `i`'s value there. No
premise of a statement reads the valuation at such a machine: `RealizesProgram`
and `ProvesHolds` read it at a running frame, whose strand owes nothing. -/

/-- `r = &x[i]` with `i` 0, then `i = 1`. -/
def capturedThenOwed : Lowered :=
  { prog := [{
      locals := [("x", "Array<u64>", .own), ("i", "u64", .own), ("r", "u64", .ref)],
      syms := [(10, "i")],
      nodes := [
        nd [.init "x" (.leaf (lit (full [u 1, u 2])))] [1],
        nd [.init "i" (.leaf (lit (u 0)))] [2],
        nd [.formRef "r" (at_ "x" [.index "Array<u64>" 10])] [3],
        nd [.assign (B "i") (.leaf (lit (u 1))), .scopeExit []] [4],
        nd [.scopeExit [["x", "i", "r"]]] [5],
        nd [retStatus 0] []] }],
    facts := [(0, .ltLen 10 (B "x"))] }

/-- Whether the root frame agrees at the first machine of the run at point
`pt` that owes a step: under the run's valuation, and under that valuation
with symbol `s` given the value `v`. -/
def owedUnder (L : Lowered) (pt : Pt) (s : Sym) (v : Nat) : Option (Bool × Bool) :=
  let ms := (machinesFrom L 400 (Machine.start L) []).filter fun (m, _) =>
    match rootFrame m with
    | some (st, f) => f.point == pt && !st.pending.isEmpty
    | none => false
  ms.head?.map fun (m, vals) =>
    (rootAgrees L m (valOf vals), rootAgrees L m fun act x => if x == s then v else valOf vals act x)

#eval expectEq "capturedThenOwed: the conjuncts it misses" (missedConjuncts capturedThenOwed) []
#eval expectEq "capturedThenOwed: steps that do not realize their node" ((checkRun capturedThenOwed).of "realizes") []
#eval expectEq "capturedThenOwed: FrameAgrees" ((checkRun capturedThenOwed).of "FrameAgrees") []
#eval expectEq "capturedThenOwed: the machine that owes the release" (owedUnder capturedThenOwed (0, 4) 10 1)
  (some (true, false))

/-! ## A reference to an object's state that outlives the handle's scope

`r = &h.state` is accepted outside an atomic statement, and the scope exit of
`h` ends no reference whose root is the state its handle names
(`staticRel.rootIs`). The steps the strand then owes release the handle, end
the object's life and release its state. -/

/-- A shared object `h`, `r` naming its state, then `h` leaves scope. -/
def stateOutlives : Lowered :=
  { prog := [{
      locals := [("x", "u64", .own), ("h", "Shared", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit (u 1)))] [1],
        nd [.share "h" (.leaf (lit (u 7))) "u64"] [2],
        nd [.formRef "r" ⟨.state "h", []⟩] [3],
        nd [.scopeExit [["h"]]] [4],
        nd [.scopeExit [["x", "r"]]] [5],
        nd [retStatus 0] []] }] }

#eval expectEq "stateOutlives: the conjuncts it misses" (missedConjuncts stateOutlives) ["placesFormed"]
#eval expectEq "stateOutlives: steps that do not realize their node" ((checkRun stateOutlives).of "realizes") []
#eval expectEq "stateOutlives: the machines after the scope exit" (trailAt stateOutlives (0, 4))
  [(1, true), (1, false), (1, false), (0, false)]
#eval expectEq "stateOutlives: StaticValidityIsRefValid" ((checkRun stateOutlives).of "StaticValidityIsRefValid")
  ["function 0 node 4: r"]

/-! ## A reference to the temporary an assignment displaces its old value into

`r = &$old0` names the binding a later assignment's step puts the displaced
value in, which the step's control releases. No judgment ends a reference to
a binding the body does not declare. -/

/-- `r` names the displaced-value temporary, then `b` is assigned. -/
def tempRef : Lowered :=
  { prog := [{
      locals := [("b", "Box<u64>", .own), ("r", "Box<u64>", .ref)],
      nodes := [
        nd [.init "b" (.leaf (lit (boxed (u 1))))] [1],
        nd [.formRef "r" (B (tempName "old" 0))] [2],
        nd [.assign (B "b") (.leaf (lit (boxed (u 2)))), .scopeExit []] [3],
        nd [.scopeExit [["b", "r"]]] [4],
        nd [retStatus 0] []] }] }

#eval expectEq "tempRef: the conjuncts it misses" (missedConjuncts tempRef) ["placesFormed"]
#eval expectEq "tempRef: steps that do not realize their node" ((checkRun tempRef).of "realizes") []
#eval expectEq "tempRef: the machines after the assignment" (trailAt tempRef (0, 3)) [(1, true), (0, false)]
#eval expectEq "tempRef: StaticValidityIsRefValid" ((checkRun tempRef).of "StaticValidityIsRefValid")
  ["function 0 node 3: r"]

/-! ## An alias of a loop-carried indexed reference, after its index is read again

`r` carries `&x[i].0` around the loop, so the head's summary names the path
`x[s].0` with the formation's own symbol `s`. In the body `q = &r^` takes that
path, the formation `r = &x[i].0` reads `s` again, and a write of `x[j]`, with
`i != j` true and proved there, is judged apart from `q`'s `x[s].0`, while `q`
holds the element the last iteration selected, which the write replaces. The
judgment accepts the read through `q` that follows, and the trace has ended
`q`. Under the run's valuation `q`'s location no longer selects what `q`
holds, so the frame does not agree from the write's node on and the read's
step does not realize its node: no statement's premises hold of this run.
REF-1 gives the head's index an identity of its own, which no fact about the
index read in the body reaches. -/

/-- Symbol 0 is read from `i` and symbol 1 from `j`; the loop runs twice, with
`i`, `j` as 0, 2 and then 1, 0. -/
def staleAlias : Lowered :=
  { prog := [{
      locals := [("x", "Slots<Box<u64>>", .own), ("y", "Box<u64>", .own), ("i", "u64", .own), ("j", "u64", .own),
        ("more", "bool", .own), ("again", "bool", .own), ("r", "u64", .ref), ("q", "u64", .ref)],
      syms := [(0, "i"), (1, "j")],
      nodes := [
        nd [.init "x" (.leaf (lit (full [boxed (u 1), boxed (u 2), boxed (u 3)])))] [1],
        nd [.init "y" (.leaf (lit (boxed (u 0))))] [2],
        nd [.init "i" (.leaf (lit (u 0)))] [3],
        nd [.init "j" (.leaf (lit (u 2)))] [4],
        nd [.init "more" (.leaf (lit (bool true)))] [5],
        nd [.init "again" (.leaf (lit (bool true)))] [6],
        nd [.formRef "r" (at_ "y" [.field 0])] [7],
        nd [.branch (B "more")] [8, 16],
        nd [.formRef "q" (via "r")] [9],
        nd [.formRef "r" (at_ "x" [.index "Slots<Box<u64>>" 0, .field 0])] [10],
        nd [.assign (at_ "x" [.index "Slots<Box<u64>>" 1]) (.leaf (lit (boxed (u 9)))), .scopeExit []] [11],
        nd [.read (via "q")] [12],
        nd [.assign (B "i") (.leaf (lit (u 1))), .scopeExit []] [13],
        nd [.assign (B "j") (.leaf (lit (u 0))), .scopeExit []] [14],
        nd [.assign (B "more") (.leaf (bare (B "again"))), .scopeExit []] [15],
        nd [.assign (B "again") (.leaf (lit (bool false))), .scopeExit [["q"]]] [] (some 7),
        nd [.scopeExit [["x", "y", "i", "j", "more", "again", "r"]]] [17],
        nd [retStatus 0] []] }],
    facts := [(0, .ltLen 0 (B "x")), (0, .ltLen 1 (B "x")), (0, .ne 0 1)] }

/-- Whether every fact of a lowering holds, under the run's valuation, at
each machine of its run whose root frame is about to step at a node `ask`
names. -/
def factsHoldAt (L : Lowered) (ask : Nat → Bool) : Bool :=
  (machinesFrom L 400 (Machine.start L) []).all fun (m, vals) =>
    match rootFrame m with
    | some (st, f) =>
      !(st.pending.isEmpty && ask f.point.2) ||
        L.facts.all fun (g, q) => g != f.point.1 || q.holds cells (valOf vals f.act) m.store f.act
    | none => true

#eval expectEq "staleAlias: its rejections"
  ((checkOwnership cells staleAlias.pr staleAlias.prog).map fun r => s!"{r.rule} at node {r.node}: {r.payload}") []
#eval expectEq "staleAlias: the conjuncts it misses" (missedConjuncts staleAlias) []
#eval expectEq "staleAlias: its facts hold at every step of the loop"
  (factsHoldAt staleAlias fun j => decide (7 ≤ j) && decide (j < 16)) true
#eval expectEq "staleAlias: StaticValidityIsRefValid" ((checkRun staleAlias).of "StaticValidityIsRefValid").head?
  (some "function 0 node 11: q")
#eval expectEq "staleAlias: the frame at the write's node does not agree"
  (((checkRun staleAlias).of "FrameAgrees").contains "function 0 node 10") true
#eval expectEq "staleAlias: steps that do not realize their node" ((checkRun staleAlias).of "realizes")
  ["function 0 node 11"]

/-! ## A binding in scope on one edge into a join

The branch's true edge initializes `x` and reaches the join without a scope
exit. `joinLive` keeps the bindings in scope on every edge and judges the
liveness of those only, so the join holds `x` neither in scope nor live, no
edge after it releases `x`, and the return leaves its allocation in the
activation. -/

/-- A branch on `c`, true, whose true edge initializes `x`, then the join. -/
def leftInArm : Lowered :=
  { prog := [{
      locals := [("c", "bool", .own), ("x", "Box<u64>", .own)],
      nodes := [
        nd [.init "c" (.leaf (lit (bool true)))] [1],
        nd [.branch (B "c")] [2, 3],
        nd [.init "x" (.leaf (lit (boxed (u 1))))] [3],
        nd [.scopeExit [["c"]]] [4],
        nd [retStatus 0] []] }] }

#eval expectEq "leftInArm: its rejections"
  ((checkOwnership cells leftInArm.pr leftInArm.prog).map fun r => s!"{r.rule} at node {r.node}: {r.payload}") []
#eval expectEq "leftInArm: the conjuncts it misses" (missedConjuncts leftInArm) []
#eval expectEq "leftInArm: steps that do not realize their node" ((checkRun leftInArm).of "realizes") []
#eval expectEq "leftInArm: FrameAgrees" ((checkRun leftInArm).of "FrameAgrees") []
#eval expectEq "leftInArm: the return leaves x's allocation"
  (((checkRun leftInArm).of "ReleasedExactlyOnce").contains
    "function 0 node 4: a return leaves an owner in its activation") true

end OwnJoinProbe
