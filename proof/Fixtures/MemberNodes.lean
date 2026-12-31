import Fixtures.LentAccess
import Fixtures.ProgramCalls

/-! Which node gives the path of a member's access to what its function was
passed. The program is read with its launches (`readChapters`) and run with the
same sites. The node of a launch contributes nothing. The running member's own
node contributes the access, and its parameter selects the storage only where
it is read at the activation that was passed it (`CallProof.MemberPath`). -/

namespace MemberNodes

open Kernel DerivedSites MemberProbe LentAccess

structure Case where
  body : List String
  others : List String := []
  sites : List SourceSite

def Case.program (x : Case) : MemberProbe.Program :=
  { name := "a function that writes the array it was passed"
    source := MemberProbe.given (array "a" 3) "&Array<u64, 3>) -> result: unit writes(r)" x.body x.others
    watch := [], sites := some x.sites }

def Case.text (x : Case) : String :=
  "\n".intercalate (x.others ++ ["fn f(r: &Array<u64, 3>) -> result: unit writes(r) {"] ++ x.body ++
    ["  return unit;", "}", "fn main() -> result: unit pure { return unit; }", ""])

/-- What the node at each point of `f` contributes, where there is one. -/
def Case.nodes (x : Case) : Option (SPos × Nat → Option (List PathAccess)) := do
  let src := ReadProgram.Fixtures.bundle x.text
  let plain := ReadProgram.readChapters ReadProgram.Fixtures.given src []
  let f ← plain.built.callables.find? (·.inst.fn.name == "f")
  let data ← (ReadProgram.readChapters ReadProgram.Fixtures.given src
    (x.sites.map fun s => { s with fn := f.name })).calls.toOption
  let rd ← data.readings.lookup f.name
  return fun p => (data.points.bodies.nodeAt f.name p).map fun n => rd.view.contributes n.2

def writesParameter (xs : List PathAccess) : Bool := xs.any fun a => a.write && a.path.root == .refParam "r"

/-- Whether a node stands at one of the points, and whether one contributes a
write at `r`. -/
def among (nodes : SPos × Nat → Option (List PathAccess)) (points : List (SPos × Nat)) : Bool × Bool :=
  let found := points.filterMap nodes
  (!found.isEmpty, found.any writesParameter)

def phases (pos : SPos) : List (SPos × Nat) := (List.range 32).map (pos, ·)

/-- The frame that runs in a turn. -/
def frameAt (steps : List Turn) (t : Nat) : Option (Frame SourcePt) := do
  let turn ← steps[t]?
  (← turn.pre.strand? turn.who).frames.head?

/-- `A`, and the starters above it as long as each was launched as a member. A
call ends the chain (`RunsWithin`). -/
def above (steps : List Turn) : Nat → ActId → List ActId
  | 0, A => [A]
  | n + 1, A =>
    match steps.zipIdx.find? fun (t, _) => A.2 == 0 && (t.post.members.lookup A.1).isSome && (t.pre.members.lookup A.1).isNone with
    | none => [A]
    | some (_, j) => A :: ((frameAt steps j).map fun g => above steps n g.act).getD []

/-- The writes of the array that `main` passed, each with its turn and the
running frame. -/
def writes (steps : List Turn) : List (Nat × Frame SourcePt × Store × Access) :=
  steps.zipIdx.flatMap fun (turn, t) =>
    match frameAt steps t with
    | none => []
    | some fr => (stepAccesses turn.pre turn.post).filterMap fun (_, a) =>
        if a.writes && a.place.root == (main "a" [0]).root && fr.point.fn != "main" then some (t, fr, turn.pre.store, a) else none

def selects (S : Store) (A : ActId) (name : String) (q : Place) : Bool :=
  match rootSel S A (.refParam name) with
  | some (.one z) => z.covers q
  | _ => false

/-- What the checks say of a write: whether the running frame's own node
contributes it, whether `r` selects its place at the running activation, and
whether it does at one that the activation runs statements for. -/
def judge (nodes : SPos × Nat → Option (List PathAccess)) (steps : List Turn)
    (w : Nat × Frame SourcePt × Store × Access) : Bool × Bool × Bool :=
  let (_, fr, S, a) := w
  ((nodes (fr.point.pos, fr.point.phase)).any writesParameter, selects S fr.act "r" a.place,
    (above steps 8 fr.act).any fun A => selects S A "r" a.place)

def ways : List Bool := [true, false]

def steps (x : Case) (overlapped : Bool) : List Turn := run x.program overlapped

/-! ## A loop -/

def loop : Case :=
  { body := times 3 ["    set r^[i] = 1_u64;"], sites := [{ fn := "f", first := [0], count := 1, form := .loop }] }

#guard ways.all fun way => (loop.nodes.map fun nodes =>
  let ws := writes (steps loop way)
  among nodes [([0], ReadBodies.loopLaunchPhase)] == (true, false) &&
    ws.length == 3 && ws.all fun w => judge nodes (steps loop way) w == (true, false, true)).getD false

/-! ## A run of statements, the later one included -/

def group : Case :=
  { body := ["  set r^[0_u64] = 1_u64;", "  set r^[1_u64] = 2_u64;"]
    sites := [{ fn := "f", first := [0], count := 2 }] }

#guard ways.all fun way => (group.nodes.map fun nodes =>
  let ws := writes (steps group way)
  among nodes [([0], ReadBodies.runLaunchPoint)] == (true, false) &&
    ws.length == 2 && [[0], [1]].all (ws.map (·.2.1.point.pos)).contains &&
    ws.all fun w => judge nodes (steps group way) w == (true, false, true)).getD false

/-! ## Nodes that give no path -/

/-- The branch is never taken. -/
def branch : Case :=
  { body := times 3 ["    if i == 9_u64 {", "      set r^[0_u64] = 5_u64;", "    }", "    set r^[i] = 1_u64;"]
    sites := [{ fn := "f", first := [0], count := 1, form := .loop }] }

-- Its statement contributes a write at `r`, but no frame stands at that node.
#guard ways.all fun way => (branch.nodes.map fun nodes =>
  let all := steps branch way
  let ws := writes all
  among nodes (phases [0, 0, 0, 0, 0]) == (true, true) &&
    (List.range all.length).all (fun t => (frameAt all t).all fun fr => !(fr.point.fn == "f" && fr.point.pos == [0, 0, 0, 0, 0])) &&
    ws.length == 3 && ws.all fun w => w.2.1.point.pos == [0, 0, 1] && judge nodes all w == (true, false, true)).getD false

/-- Each iteration calls a function that makes the write. -/
def across : Case :=
  { body := times 3 ["    g(p: &r^[i]);"]
    others := ["fn g(p: &u64) -> result: unit writes(p) {", "  set p^ = 1_u64;", "  return unit;", "}"]
    sites := [{ fn := "f", first := [0], count := 1, form := .loop }] }

-- The write is of the called function's frame, whose own parameter selects it.
-- `r` would select it at the caller, which the chain does not reach past the call.
#guard ways.all fun way =>
  let all := steps across way
  let ws := writes all
  ws.length == 3 && ws.all fun (_, fr, S, a) =>
    fr.point.fn == "g" && above all 8 fr.act == [fr.act] && selects S fr.act "p" a.place &&
      !selects S fr.act "r" a.place &&
      all.any fun turn => turn.pre.strands.any fun st => st.frames.any fun h =>
        h.point.fn == "f" && selects S h.act "r" a.place

end MemberNodes
