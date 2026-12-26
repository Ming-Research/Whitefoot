import Fixtures.OwnershipCases
import Fixtures.FirstCaseExecution

/-!
# Realization for several strands: starts and joins (#1221)

Programs that start strands and join them [WAIT-3], written as the bodies
chapter 7 judges and run through the fixtures' lowering at every machine of
every interleaving (`checkWalk`): each strand is judged in its mode, a strand
that runs rows by `machineChecks` (its step realizes its node, with
`joinsTakeUnboundStarts`, and its frames agree with the analysis), a strand
waiting at a join by its frames' agreement with the state on entry to the
join's node, and every machine by the shape of its strands
(`shapeFindings`, the shape `Strands.reached_strands` proves).

The accepted programs: F1 starts a function, binds its result, joins it and
uses the result; F2 starts two calls as whole statements and joins them at
the return; F3's started function calls another function in a loop; F4 closes
the scope of a bound start's binding before its join; F5 makes a self
transfer with a bound start unjoined and joins it after the transfer; F6 joins
onto a live binding a reference names; F7 starts a function whose entry node is
a loop's head. Each keeps a started function, and the starter's stretch between a start and its
join, to a few steps: the walk follows a tree of interleavings.

The refused programs, each by what must refuse it: R1, a lowering whose join
writes another binding, by `stepRealizes`; R2, a lowering whose start passes
a reference, by the argument check, and a start of a function with a
reference parameter, by `callsTyped`, without which a frame check fails; R3,
a use of the result before its join, by the analysis; R4, a bound start of a
function whose result has release work joined only by a join of every
strand, by `joinsTakeUnboundStarts`, without which a frame check fails after
the joining step, and whose waiting strand is the only one out of the shape;
R5, a join node that initializes a binding of a type with
release work before its join, by `nodeFormed`, without which the only
finding is at the strand waiting at the join; R6, a join of one binding onto a
live binding that is not primitive, by `resultsLandDead`.

The real rows: `controlMatches` holds of the start control the construct
table's row of the first case ends with and of the join of one binding a
machine of the first case's execution runs, against a body that transcribes
the two statements, and not of the start control against a body whose start
names another destination.
-/

namespace OwnFixture

open Kernel

/-- No derivation answer. -/
def noFacts : Nat → Nat → Query T → Bool := fun _ _ _ => false

/-- The problem a check names when `ok` fails. -/
def problem (ok : Bool) (what : String) : List String := if ok then [] else [what]

/-- What `checkWalk` found, for a message. -/
def WalkReport.text (r : WalkReport) : String :=
  s!"findings {r.findings.eraseDups.take 6}, machines {r.machines}, paths {r.paths}, exits {r.exits.eraseDups}"

/-- A started function: it returns its parameter. -/
def echo : Body T :=
  { params := [("n", "u64", .own)], result := some "u64",
    nodes := [nd [.ret (some (.leaf (bare (B "n")))) none] []] }

/-! ## Accepted -/

/-- F1: `let x = spawn echo(n: 3)`, a statement, the join of `x` and a use of
`x`. -/
def f1 : Lowered := { prog := [
  { locals := [("z", "u64", .own), ("x", "u64", .own), ("y", "u64", .own)],
    nodes := [
      nd [.start 1 [lit (u 3)] (some "x")] [1],
      nd [.init "z" (.leaf (lit (u 1)))] [2],
      nd [.joinOne "x"] [3],
      nd [.init "y" (.leaf (bare (B "x")))] [4],
      nd [.scopeExit [["z", "x", "y"]]] [5],
      nd [retStatus 0] []] },
  echo] }

/-- F2: two whole-statement starts, joined at the return. -/
def f2 : Lowered := { prog := [
  { nodes := [
      nd [.start 1 [lit (u 1)] none] [1],
      nd [.start 1 [lit (u 2)] none] [2],
      nd [.join] [3],
      nd [retStatus 0] []] },
  echo] }

/-- F3: the started function calls `echo` in a loop whose body runs twice. -/
def f3 : Lowered := { prog := [
  { locals := [("x", "u64", .own)],
    nodes := [
      nd [.start 1 [lit (u 3)] (some "x")] [1],
      nd [.joinOne "x"] [2],
      nd [.scopeExit [["x"]]] [3],
      nd [retStatus 0] []] },
  { params := [("n", "u64", .own)],
    locals := [("i", "u64", .own), ("more", "bool", .own), ("again", "bool", .own), ("got", "u64", .own)],
    result := some "u64",
    nodes := [
      nd [.init "i" (.leaf (lit (u 0)))] [1],
      nd [.init "more" (.leaf (lit (bool true)))] [2],
      nd [.init "again" (.leaf (lit (bool true)))] [3],
      nd [.branch (B "more")] [4, 6] none (some "i"),
      nd [.call 2 [.own (lit (u 1))] [] (some "got") false] [5],
      nd [.assign (B "more") (.leaf (bare (B "again"))), .assign (B "again") (.leaf (lit (bool false))),
        .scopeExit [["got"]]] [] (some 3),
      nd [.scopeExit [["i", "more", "again"]]] [7],
      nd [.ret (some (.leaf (bare (B "n")))) none] []] },
  echo] }

/-- F4: the scope of `x` closes before its join, which binds it again. -/
def f4 : Lowered := { prog := [
  { locals := [("z", "u64", .own), ("x", "u64", .own)],
    nodes := [
      nd [.start 1 [lit (u 3)] (some "x")] [1],
      nd [.init "z" (.leaf (lit (u 1)))] [2],
      nd [.scopeExit [["z", "x"]]] [3],
      nd [.joinOne "x"] [4],
      nd [.scopeExit [["x"]]] [5],
      nd [retStatus 0] []] },
  echo] }

/-- F5: function 1 starts `echo` into `x`, makes a self transfer with the
start unjoined, and joins `x` after it. -/
def f5 : Lowered := { prog := [
  { locals := [("r", "u64", .own)],
    nodes := [
      nd [.call 1 [.own (lit (bool true))] [] (some "r") false] [1],
      nd [.scopeExit [["r"]]] [2],
      nd [retStatus 0] []] },
  { params := [("more", "bool", .own)], locals := [("x", "u64", .own)], result := some "u64",
    nodes := [
      nd [.branch (B "more")] [1, 4],
      nd [.start 2 [lit (u 3)] (some "x")] [2],
      nd [.call 1 [.own (lit (bool false))] [] none true, .scopeExit [["more"]]] [3],
      nd [.transfer 1 1] [],
      nd [.joinOne "x"] [5],
      nd [.ret (some (.leaf (bare (B "x")))) none] []] },
  echo] }

/-- F6: `x` is live and `r` references it when the join binds it again: the
join writes the whole binding, so `r` stays valid and reads the result. -/
def f6 : Lowered := { prog := [
  { locals := [("x", "u64", .own), ("r", "u64", .ref), ("y", "u64", .own)],
    nodes := [
      nd [.init "x" (.leaf (lit (u 1)))] [1],
      nd [.formRef "r" (B "x")] [2],
      nd [.start 1 [lit (u 3)] (some "x")] [3],
      nd [.joinOne "x"] [4],
      nd [.init "y" (.leaf (bare (via "r")))] [5],
      nd [.scopeExit [["x", "r", "y"]]] [6],
      nd [retStatus 0] []] },
  echo] }

/-- F7: the started function's entry node is a loop's head. -/
def f7 : Lowered := { prog := [
  { nodes := [
      nd [.start 1 [lit (u 0), lit (bool true)] none] [1],
      nd [.join] [2],
      nd [retStatus 0] []] },
  { params := [("i", "u64", .own), ("more", "bool", .own)], result := some "u64",
    nodes := [
      nd [.branch (B "more")] [1, 2] none (some "i"),
      nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 0),
      nd [.ret (some (.leaf (bare (B "i")))) none] []] }] }

/-- The accepted programs. -/
def acceptedStrands : List (String × Lowered) := [("F1", f1), ("F2", f2), ("F3", f3), ("F4", f4), ("F5", f5),
  ("F6", f6), ("F7", f7)]

/-- What keeps the program `L`, whose walk gave `r`, from being clean: an
accepted program is accepted and has the form and typing the relation takes,
and every interleaving ends with status 0 and has no finding. -/
def walkProblems (n : String) (L : Lowered) (r : WalkReport) : List String :=
  problem (accepted cells L.pr L.prog) s!"{n}: not accepted, {((checkOwnership cells L.pr L.prog).map (·.rule)).take 2}" ++
    problem (programFormed cells L.pr L.prog) s!"{n}: not formed" ++
    problem (callsTyped cells L.prog) s!"{n}: not typed" ++
    problem (r.findings.isEmpty && r.exits.all (· == some 0) && decide (0 < r.paths)) s!"{n}: {r.text}"

/-- `walkProblems` of the walk of `L`. -/
def walksClean (n : String) (L : Lowered) : List String := walkProblems n L (checkWalk L)

#eval expectNone "accepted programs whose walk is not clean"
  (acceptedStrands.flatMap fun (n, L) => walksClean n L)

-- The walk is not vacuous: F1's meets a machine with two strands that have
-- not completed and one with a strand waiting at a join, along more than one
-- interleaving.
#eval expectNone "F1's walk"
  (let r := checkWalk f1
   problem r.twoLive "no machine with two live strands" ++ problem r.joining "no strand waiting at a join" ++
     problem (decide (1 < r.paths)) s!"one interleaving: {r.text}")

/-! ## Refused -/

/-- F1's lowering with the control at `pt` changed by `g`. -/
def patched (L : Lowered) (pt : Pt) (g : Control Pt → Control Pt) : Lowered :=
  { L with patch := [(pt, patchRow (fun _ v => v) g)] }

/-- R1: the join writes `y`, not `x`. -/
def r1 : Lowered := patched f1 (0, 2) fun
  | .joinOne _ n => .joinOne (Place.binding ([], 0) "y") n
  | c => c

/-- R2: the start passes a reference. -/
def r2 : Lowered := patched f1 (0, 0) fun
  | .start e args d n w => .start e (args.map fun (x, _) => (x, .ref (Place.binding ([], 0) "z"))) d n w
  | c => c

/-- R2: a start of a function with a reference parameter. -/
def r2ref : Lowered := { prog := [
  { locals := [("a", "u64", .own)],
    nodes := [
      nd [.init "a" (.leaf (lit (u 1)))] [1],
      nd [.start 1 [bare (B "a")] none] [2],
      nd [.join] [3],
      nd [.scopeExit [["a"]]] [4],
      nd [retStatus 0] []] },
  { params := [("r", "u64", .ref)], result := some "u64",
    nodes := [nd [.ret (some (.leaf (bare (via "r")))) none] []] }] }

/-- R3: `x` is used before its join. -/
def r3 : Lowered := { prog := [
  { locals := [("y", "u64", .own), ("x", "u64", .own)],
    nodes := [
      nd [.start 1 [lit (u 3)] (some "x")] [1],
      nd [.init "y" (.leaf (bare (B "x")))] [2],
      nd [.joinOne "x"] [3],
      nd [.scopeExit [["y", "x"]]] [4],
      nd [retStatus 0] []] },
  echo] }

/-- A started function whose result has release work. -/
def makeBox : Body T :=
  { result := some "Box<u64>", nodes := [nd [.ret (some (.leaf (lit (boxed (u 1))))) none] []] }

/-- R4: `let x = spawn make_box()` joined only by a join of every strand. -/
def r4 : Lowered := { prog := [
  { locals := [("x", "Box<u64>", .own)],
    nodes := [
      nd [.start 1 [] (some "x")] [1],
      nd [.join] [2],
      nd [retStatus 0] []] },
  makeBox] }

/-- R5: a join node that initializes `y`, whose type has release work, before
its join. -/
def r5 : Lowered := { prog := [
  { locals := [("y", "Box<u64>", .own)],
    nodes := [
      nd [.start 1 [lit (u 3)] none] [1],
      nd [.init "y" (.leaf (lit (boxed (u 1)))), .join] [2],
      nd [.scopeExit [["y"]]] [3],
      nd [retStatus 0] []] },
  echo] }

/-- R6: the join of `x` while `x` holds a box. -/
def r6 : Lowered := { prog := [
  { locals := [("x", "Box<u64>", .own)],
    nodes := [
      nd [.init "x" (.leaf (lit (boxed (u 1))))] [1],
      nd [.start 1 [] (some "x")] [2],
      nd [.joinOne "x"] [3],
      nd [.scopeExit [["x"]]] [4],
      nd [retStatus 0] []] },
  makeBox] }

/-- The node of a program a finding's place names. -/
def at_node (fn j : Nat) (w : String) : Bool := w.startsWith s!"function {fn} node {j}"

#eval expectNone "R1, the join writes another binding"
  (let r := checkWalk r1
   problem ((r.of "realizes").any (at_node 0 2)) s!"no realization finding at the join: {r.text}")

#eval expectNone "R2, the start passes a reference"
  (let r := checkWalk r2
   problem ((r.of "realizes").any (at_node 0 0)) s!"no realization finding at the start: {r.text}")

#eval expectNone "R2, a start of a function with a reference parameter"
  (let r := checkWalk r2ref
   problem (!callsTyped cells r2ref.prog) "typed" ++
     problem (!(r.of "FrameAgrees").isEmpty) s!"no frame finding without the typing: {r.text}")

#eval expectNone "R3, a use of the result before its join"
  (problem (match r3.prog[0]? with
    | some b => (analyzeBody cells (r3.pr 0) b).rejections.any (·.node == 1)
    | none => false) s!"not rejected at the use: {((checkOwnership cells r3.pr r3.prog).map (·.rule)).take 2}")

#eval expectNone "R4, a bound start joined by a join of every strand"
  (let r := checkWalk r4
   problem (accepted cells r4.pr r4.prog && programFormed cells r4.pr r4.prog && callsTyped cells r4.prog)
       "refused by the program's form" ++
     problem ((r.of "JoinsTakeUnboundStarts").any (at_node 0 1)) s!"the join is not refused: {r.text}" ++
     problem ((r.of "realizes").isEmpty) s!"a realization finding: {r.text}" ++
     problem ((r.of "FrameAgrees").any (at_node 0 2)) s!"no frame finding after the joining step: {r.text}" ++
     problem (!(r.of "StrandsShape").isEmpty && (r.of "StrandsShape").all (·.endsWith "waiting at a join"))
       s!"not only the waiting strand out of shape: {r.text}")

#eval expectNone "R5, a join node that initializes a binding before its join"
  (let r := checkWalk r5
   problem (match nodeAt? cells r5.prog r5.pr 0 1 with
     | some (c, st0, node) => !nodeFormed c st0 node.evs
     | none => false) "the join node is formed" ++
     problem (accepted cells r5.pr r5.prog && callsTyped cells r5.prog) "refused otherwise" ++
     problem (!r.findings.isEmpty && r.findings.all (·.1 == "FrameAgrees joining"))
       s!"not only the waiting strand's finding: {r.text}")

#eval expectNone "R6, the join of a live binding"
  (problem (!resultsLandDead cells r6.pr r6.prog) "results land dead")

/-! ## The construct table's rows of the first case -/

/-- The binding the first case's starting call binds. -/
def pendingName : String := binderName "pending" [1, 0, 1]

/-- The two statements of the first case, the starting call that binds
`pending` and its join, transcribed as chapter 7 judges them, the start
naming the destination `dest`. -/
def realProg (dest : String) : OwnProgram T := [
  { params := [("handle", "Shared", .own)], locals := [(pendingName, "unit", .own)],
    nodes := [
      nd [.start 1 [mv (B "handle")] (some dest)] [1],
      nd [.joinOne pendingName] [2],
      nd [retStatus 0] []] },
  { params := [("cell", "Shared", .own)], result := some "unit", nodes := [nd [retUnit] []] }]

/-- The points of the first case's code the transcription's nodes stand for,
by hand: the callee's entry, the start's next point and the join's. -/
def realNodeOf (p : SourcePt) : Option (Nat × Nat) :=
  if p == FirstCaseProbe.sp "wait_until_set" [0] then some (1, 0)
  else if p == FirstCaseProbe.sp "main" [1, 0, 2] then some (0, 1)
  else if p == FirstCaseProbe.sp "main" [1, 0, 1] 6 then some (0, 2)
  else none

/-- The control the row at the first case's starting call ends with once it
has consumed the moved handle. -/
def realStart : Option (Control SourcePt) :=
  match Code.rowAt firstCaseCode (FirstCaseProbe.sp "main" [1, 0, 1]) ([], 0) with
  | .consume _ k _ =>
    match k (.owned (.handle ([], 0))) with
    | .finish c => some c
    | _ => none
  | _ => none

/-- The join of one binding a machine of the first case's execution runs,
with the activation of the frame that runs it. -/
def realJoin : Option (ActId × Control SourcePt) :=
  FirstCaseProbe.firstMachines.findSome? fun m =>
    match m.strand? [] with
    | some st =>
      match st.mode, st.pending, st.frames with
      | .run, [], f :: _ =>
        match execRow st.reach (Code.rowAt firstCaseCode f.point f.act) m.store [] with
        | .ok _ _ (.joinOne d n) => some (f.act, .joinOne d n)
        | _ => none
      | _, _, _ => none
    | none => none

/-- `controlMatches` of a control at node `j` of the transcription's entry
function, in activation `act`. -/
def realMatches (dest : String) (j : Nat) (act : ActId) (ctl : Control SourcePt) : Bool :=
  match nodeAt? cells (realProg dest) noFacts 0 j with
  | some (c, st0, node) => controlMatches c 0 (realProg dest) realNodeOf (fun _ => 0) st0 node.evs {} act ctl
  | none => false

#eval expectNone "the first case's rows"
  (match realStart, realJoin with
   | some s, some (act, j) =>
     problem (match s with
       | .start .. => true
       | _ => false) "the starting call's row does not end with a start" ++
     problem (realMatches pendingName 0 ([], 0) s) "the start does not match" ++
     problem (!realMatches "other" 0 ([], 0) s) "the start matches another destination" ++
     problem (realMatches pendingName 1 act j) s!"the join does not match, at activation {act}"
   | _, _ => ["no start or join row"])

end OwnFixture
