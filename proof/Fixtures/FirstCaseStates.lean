import Fixtures.FirstCase
import Whitefoot.RootPlaces
import Whitefoot.FactsStep
import Whitefoot.FirstCaseDivisionFacts
import Whitefoot.FirstCasePredicted

/-!
# The first concurrent case's states at its arrivals

`Whitefoot/FirstCaseState.lean` gives the first case's symbolic code,
`firstCaseSym`. These guards run two executions of the case on the machine,
the one `run` picks, the first schedule of `FirstCaseReachable`, and one
that passes the second, and decide STATE-1 at every arrival `arrivalsOf`
reads from each execution's start, with the machine's stores as the oracle,
by the step of the kernel's facts closure (`factsStep`,
`Whitefoot/FactsStep.lean`) folded along each execution (`walkCovers`): at
each arrival the activation's witness is what the edge it took gives
(`SrcCode.arrive`, `witnessOver`), each value of its own and each version
with no cases read from the store at the place of the root that holds it,
the parameters' versions at entry from the activation's entry store, and
each root reached through a reference placed where the reference its binding
holds points (`placesAt` under `referentBinding`). Every arrival's point has
a state and is reached over an edge of the code from the activation's last
point, and `checkCovers` finds no problem; at every machine every ready
strand, arrived there or not, meets its state.

Six controls change one rule of the code each and find the problem it
causes: without the scope end of the atomic statement's state, main's state
keeps the object's state after the started context wrote it; a guard
holding on the wrong edge, binder facts on the wrong edges, no atomic
statement's edges, a moved handle not consumed, and a starting call's result
bound where it starts and not at its join. Shape checks then read the
states: the guard's fact over the object's state, the scope ends, the
counted loop's header and its update, the join points and predecessors, and
a declared call's result as a value of its own; and an atomic statement
whose guard is a declared call has no edge.
-/

namespace FirstCaseStates

open Kernel FirstCaseProbe

abbrev σ1 := firstCaseStateSetting

/-- Whether `sub` occurs in `s`. -/
def has (s sub : String) : Bool := (s.splitOn sub).length > 1

/-- The machines an execution passes through as `steps` names its strands,
from `m`, up to the first step that is not defined. -/
def stepsThrough {C P : Type} [Code C P] (c : C) (env : Env) : List StrandId → Machine P → List (Machine P)
  | [], m => [m]
  | s :: ss, m =>
    match stepBy c env m s with
    | some m' => m :: stepsThrough c env ss m'
    | none => [m]

/-- An execution that passes the second schedule: the root context's nine
steps through its atomic statement, then the started context's begin, then
`run`'s picks to the end. -/
def secondMachines : List (Machine SourcePt) :=
  let pre := stepsThrough firstCaseCode firstCaseEnv (beginsAtOneSchedule ++ [[0]]) (Machine.start firstCaseCode)
  match pre.getLast? with
  | some m => pre.dropLast ++ picked firstCaseCode firstCaseEnv 2000 m
  | none => []

-- The execution passes the second schedule and not the first, and ends with
-- status 0.
#guard (secondMachines.zip secondMachines.tail).any fun (m, m') => beginsAtOne? m m'
#guard !((secondMachines.zip secondMachines.tail).any fun (m, m') => waitsAtZero? firstCaseEnv m m')
#guard (secondMachines.getLast?.bind (·.ended)) == some (.owned (exitStatusValue 0))

/-- What the facts check reads of the first case under a symbolic code `c`,
`referent` naming the binding that holds the reference a root stands for
(`placesAt`), the library's by default. -/
def factsOf (c : SrcCode σ1) (referent : String → Option String := referentBinding) : FactsSpec σ1 :=
  { src := firstCaseSource, sym := c, derives := firstCaseDerives, hist := fun _ => (), referent }

/-- A problem of the facts check as the fixtures and the state monitor's
comparison read it: its point, then what failed. -/
def problemText (p : FactsProblem) : String :=
  s!"{p.point.fn} at {p.point.pos}, phase {p.point.phase}: {p.text}"

/-- STATE-1 decided at every arrival of an execution, by the facts check's
step (`factsStep`, `Whitefoot/FactsStep.lean`) folded along it: each problem
found where a strand arrived, with the point where it arose. The machines
`ms` are the execution's from its start. -/
def walkCovers (c : SrcCode σ1) (ms : List (Machine SourcePt))
    (referent : String → Option String := referentBinding) : List String :=
  match ms with
  | [] => []
  | m :: rest =>
    ((rest.foldl (factsStep (factsOf c referent)) (factsStart (factsOf c referent) m)).problems.filter
      (·.arrived)).map problemText

-- Every arrival of both executions has a state, is reached over an edge of
-- the code, and meets its state.
#eval show IO Unit from do
  let bad := walkCovers firstCaseSym firstMachines ++ walkCovers firstCaseSym secondMachines
  unless bad.isEmpty do throw (IO.userError ("first case's states: " ++ " | ".intercalate bad))

#guard walkCovers firstCaseSym firstMachines == [] && walkCovers firstCaseSym secondMachines == []

-- At every machine of both executions every ready strand, arrived there or
-- not, meets its state, as the kernel's facts closure checks of every
-- execution.
#guard [firstMachines, secondMachines].all fun ms =>
  match ms with
  | [] => false
  | m :: rest =>
    (rest.foldl (factsStep (factsOf firstCaseSym)) (factsStart (factsOf firstCaseSym) m)).problems.isEmpty

/-! ## Controls -/

/-- Each act list of a transfer, changed by `g`. -/
def Into.mapActs {σ : StateSetting} (g : List (Act σ) → List (Act σ)) : Into σ SPt → Into σ SPt
  | .entry s => .entry s
  | .step p acts => .step p (g acts)
  | .join j f ins => .join j f (ins.map fun (p, acts) => (p, g acts))
  | .header p acts h => .header p (g acts) h
  | .continuation p before info after => .continuation p (g before) info (g after)
  | .invariant p acts inv site => .invariant p (g acts) inv site

/-- The code with every act list changed by `g`, its next-header inputs'
among them. -/
def mapCode (g : List (Act σ1) → List (Act σ1)) (c : SrcCode σ1) : SrcCode σ1 :=
  { c with table := c.table.map (fun (q, i) => (q, Into.mapActs g i)),
           nexts := c.nexts.map fun (h, ins) => (h, ins.map fun (p, acts) => (p, g acts)) }

/-- The first case's code without its roots' scope ends. -/
def noLeave : SrcCode σ1 :=
  mapCode (·.filter fun a => match a with
    | .leave _ => false
    | _ => true) firstCaseSym

/-- The first case's code with each guard holding on the edge where it is
false. -/
def guardInverted : SrcCode σ1 :=
  mapCode (·.map fun a => match a with
    | .branch c t site => if has site "guard holds" then .branch c (!t) site else a
    | _ => a) firstCaseSym

/-- The first case's code with the counted loop's binder facts on each
other's edge. -/
def binderSwapped : SrcCode σ1 :=
  mapCode (·.map fun a => match a with
    | .binder x u inside site => .binder x u (!inside) site
    | _ => a) firstCaseSym

/-- The first case's code with no edge into an atomic statement's block: no
object's state is known. -/
def noAtomic : SrcCode σ1 :=
  srcCode firstCaseParams { stateParamsOf firstCaseParams firstCaseSource with stateOf := fun _ => none }
    firstCaseSource

/-- The first case's code with no moved argument consumed. -/
def notConsumed : SrcCode σ1 :=
  mapCode (·.filter fun a => match a with
    | .write _ _ .consumed ver => !has ver " consumed"
    | _ => true) firstCaseSym

/-- Whether an act binds a starting call's result: its value of its own or
its binding. -/
def bindsResult : Act σ1 → Bool
  | .own n _ => has n "result"
  | .declare _ _ v _ => has v "result"
  | _ => false

/-- The first case's code with the starting call's result bound on the edge
that starts the call, the join binding nothing. -/
def boundAtStart : SrcCode σ1 :=
  let c := firstCaseSym
  let joinPt := SPt.of (sp "main" [1, 0, 1] 6)
  let startPt := SPt.of (sp "main" [1, 0, 2])
  let moved := match c.table.lookup joinPt with
    | some (.step _ acts) => acts.filter bindsResult
    | _ => []
  let owns := ((c.arrive (sp "main" [1, 0, 1] 5) (sp "main" [1, 0, 1] 6)).head?.map fun (x : Arrive) => x.owns).getD []
  { c with
    table := c.table.map fun (q, i) =>
      if q == joinPt then (q, Into.mapActs (·.filter (!bindsResult ·)) i)
      else if q == startPt then (q, Into.mapActs (· ++ moved) i)
      else (q, i),
    arrivals := c.arrivals.map fun ((s, d), xs) =>
      if s == sp "main" [1, 0, 1] 5 && d == sp "main" [1, 0, 1] 6 then ((s, d), xs.map fun (x : Arrive) => { x with owns := [] })
      else if s == sp "main" [1, 0, 1] && d == sp "main" [1, 0, 2] then ((s, d), xs.map fun (x : Arrive) => { x with owns })
      else ((s, d), xs) }

/-- Whether some problem of a walk is at a point and says what `what` says. -/
def foundAt (ps : List String) (at_ what : String) : Bool :=
  ps.any fun p => p.startsWith at_ && has p what

-- Without the scope end of the atomic statement's state, an arrival of main
-- after the started context's write finds the state's content main wrote.
#guard foundAt (walkCovers noLeave firstMachines) "main at" "the root value@[1, 0, 2, 0]^ does not hold"
#guard foundAt (walkCovers noLeave secondMachines) "main at" "the root value@[1, 0, 2, 0]^ does not hold"
-- A guard holding on the wrong edge is false at the block's entry.
#guard foundAt (walkCovers guardInverted firstMachines) "wait_until_set at [0, 0, 0], phase 0"
  "the fact [0].0 guard holds"
-- The binder's facts on each other's edge: `index >= 1` is false in the body.
#guard foundAt (walkCovers binderSwapped firstMachines) "main at [1, 0, 0], phase 0" "the fact [1].2 inside"
-- With no edge into an atomic statement's block, no run of the code reaches
-- the block, and its arrivals have no state.
#guard foundAt (walkCovers noAtomic firstMachines) "main at [1, 0, 2, 0, 0], phase 0" "no state"
#guard foundAt (walkCovers noAtomic firstMachines) "wait_until_set at [0, 0, 0], phase 0" "no state"
-- A moved handle left in the state is not where the store has nothing.
#guard foundAt (walkCovers notConsumed firstMachines) "main at [1, 0, 2], phase 0"
  "the root handle@[1, 0, 0] does not hold"
-- A starting call's result bound where it starts is not what its join
-- writes.
#guard foundAt (walkCovers boundAtStart firstMachines) "main at [1, 0, 1], phase 6"
  "the root pending@[1, 0, 1] does not hold"

/-! ## Shapes -/

/-- The state at a machine point. -/
def stateIn (c : SrcCode σ1) (p : SourcePt) : Option (State σ1) := stateAt c firstCaseDerives (SPt.of p)

/-- The roots of the state at a machine point. -/
def rootsAt (c : SrcCode σ1) (p : SourcePt) : List String :=
  ((stateIn c p).map fun (st : State σ1) => st.roots.map (·.1)).getD []

/-- The guard's fact at the started context's block entry: a branch's fact
that the read of the object's state root's version there is not 0. -/
def guardFact (c : SrcCode σ1) : Bool :=
  match stateIn c (sp "wait_until_set" [0, 0, 0]) with
  | some st =>
    match st.rootVer (referentName (binderName "value" [0, 0])) with
    | some ver =>
      st.facts.any fun f => f.source == .branch &&
        match f.stated with
        | .rel (.cmp .ne (.name x) (.lit b s z)) =>
          b == 64 && !s && z == 0 &&
            match st.node? x with
            | some ⟨_, .val (.read u []), _⟩ => u == ver
            | _ => false
        | _ => false
    | none => false
  | none => false

/-- Remove the branch that adds the guard's fact, keeping the guard's
evaluation and the block's operations. -/
def noGuardBranch (c : SrcCode σ1) : SrcCode σ1 :=
  mapCode (·.filter fun a => match a with
    | .branch _ _ site => !has site "guard holds"
    | _ => true) c

#guard guardFact firstCaseSym
#guard !guardFact (noGuardBranch firstCaseSym)

/-- OP-17 at the division in the guarded variant's block. -/
def divisionVerdict (c : SrcCode σ1) : Option Verdict :=
  (divisionSiteAt c firstCaseDerives divisionPoint).map fun d =>
    judgeOp17 (Inventory.of []) [] d.derive d.hasFact d.occ

-- The same source still has its division when the symbolic rule loses the
-- guard fact. A missing occurrence or a refuted obligation fails this check.
#guard match divisionVerdict (codeSym guardedDivisionCode),
    divisionVerdict (noGuardBranch (codeSym guardedDivisionCode)) with
  | some .accept, some (.reject "OP-17" .semantic "node"
      (.obligation (.atom "/defined" [_] [0, 1]) .unproved) _) => true
  | _, _ => false

/-- The object's state is a root at main's atomic statement's end and not on
the edge after it. -/
def stateRootEnds (c : SrcCode σ1) : Bool :=
  let r := referentName (binderName "value" [1, 0, 2, 0])
  (rootsAt c (sp "main" [1, 0, 2] 7)).contains r && !(rootsAt c (sp "main" [1, 0, 2] 8)).contains r

/-- At main's return the loop body's bindings, the binder and the captures
are no roots, and `cell` is. -/
def bodyRootsEnd (c : SrcCode σ1) : Bool :=
  let rs := rootsAt c (sp "main" [2])
  rs.contains (binderName "cell" [0]) &&
    [binderName "handle" [1, 0, 0], binderName "pending" [1, 0, 1], binderName "index" [1, 0],
      binderName "%lower" [1], binderName "%upper" [1]].all (!rs.contains ·)

#guard stateRootEnds firstCaseSym && bodyRootsEnd firstCaseSym
#guard !stateRootEnds noLeave && !bodyRootsEnd noLeave

/-- The counted loop's header: its binder's next root is the binder's own,
its state has the binder's lower bound, and its next input, the update,
writes the binder the `+` row's result. -/
def countedHeader (c : SrcCode σ1) : Bool :=
  let H : SPt := { fn := "main", pos := [1], tag := "header" }
  let b := binderName "index" [1, 0]
  (match c.table.lookup H with
   | some (.header _ _ h) =>
     match h.counted with
     | some k => k.next == b && k.root == b
     | none => false
   | _ => false) &&
  (match stateIn c (sp "main" [1] 2) with
   | some st => st.facts.any fun f => f.id == "L[1] binder lower" && f.source == .header
   | none => false) &&
  (SymCode.nextInputs c H).any fun (p, acts) =>
    p == SPt.of (sp "main" [1] 3) &&
      acts.any fun a => match a with
        | .write r [] (.value v) _ => r == b && acts.any fun a' => match a' with
          | .row n "+" _ _ => n == v
          | _ => false
        | _ => false

/-- The first case's code without the update's write of the binder. -/
def noUpdateWrite : SrcCode σ1 :=
  mapCode (·.filter fun a => match a with
    | .write _ _ (.value _) ver => !has ver "binder next"
    | _ => true) firstCaseSym

#guard countedHeader firstCaseSym
#guard !countedHeader noUpdateWrite

-- The binding that holds the object's state's reference; no join point; the
-- header's predecessors, the preheader then the update.
#guard referentBinding (referentName (binderName "value" [1, 0, 2, 0])) == some (binderName "value" [1, 0, 2, 0])
#guard referentBinding (binderName "cell" [0]) == none
#guard (mainPoints ++ childPoints).all fun p => firstCaseSym.joinOf p == none
#guard firstCaseSym.preds (sp "main" [1] 2) == [sp "main" [1], sp "main" [1] 3]

/-- At main's return, `exit_status`'s result is a value of its own of type
`ExitStatus`, and no row's value. -/
def exitStatusOwn (c : SrcCode σ1) : Bool :=
  match stateIn c (sp "main" [2] 4) with
  | some st =>
    st.nodes.any (fun n => match n.kind with
      | .val .own => MT.agrees n.ty (MT.owned exitStatusTy)
      | _ => false) &&
      !(st.nodes.any fun n => match n.kind with
        | .val (.row r _) => r == "std::process::exit_status"
        | _ => false)
  | none => false

#guard exitStatusOwn firstCaseSym
#guard !exitStatusOwn (srcCode firstCaseParams
  { stateParamsOf firstCaseParams firstCaseSource with declared := fun _ => none } firstCaseSource)

/-- The first case's text with the started context's guard a call of
`std::process::exit_status`, a function a declaration names that the rows
carry out where the call stands. The symbolic code reads the tree, not the
guard's type. -/
def declaredGuardText : String :=
  String.join ((firstCaseLines.map fun l =>
    if l == firstCaseGuardLine then "  atomic value = &cell when std::process::exit_status(code: 0_u8) {" else l).map
      (· ++ "\n"))

/-- The edges of `wait_until_set`'s atomic statement in a source. -/
def childAtomicEdges (src : Source) : List (SymEdge σ1) :=
  match src.fn? "wait_until_set" with
  | some f =>
    symEdgesOf firstCaseParams (stateParamsOf firstCaseParams firstCaseSource) src f (sp "wait_until_set" [0])
  | none => []

-- The first case's atomic statement has its edge into the block. With a
-- declared call as its guard it has none: the call is a call [CALL-6], whose
-- result no row's value gives, and an atomic statement's edge carries no
-- call, as no other form has an edge for a construct it does not give.
/-- The source of `declaredGuardText`. -/
def declaredGuardSource : Option Source := sourceOf declaredGuardText

#guard !(childAtomicEdges firstCaseSource).isEmpty
#guard (declaredGuardSource.bind (·.fn? "wait_until_set")).isSome
#guard match declaredGuardSource with
  | some src => (childAtomicEdges src).isEmpty
  | none => false

/-! ## A state in the kernel -/

/-- The first case's source with its started function alone. -/
def childSource : Source :=
  { firstCaseSource with fns := firstCaseSource.fns.filter fun (f : SourceFn) => f.name == "wait_until_set" }

-- The kernel evaluates the started context's code and finds a branch's fact
-- in the state at its block's entry.
example : ((stateAt (srcCode firstCaseParams (stateParamsOf firstCaseParams firstCaseSource) childSource)
    firstCaseDerives
    (SPt.of (sp "wait_until_set" [0, 0, 0]))).map fun (st : State σ1) => st.facts.any (·.source == .branch)) = some true := by
  decide +kernel

-- Roots placed by their binding alone: the object's state is not where the
-- binding `value@..^` is, and the walk finds it.
#guard !(walkCovers firstCaseSym firstMachines (fun _ => none)).isEmpty

/-! ## Row names

A row node's value reads the row's spelling and type arguments from its
name (`rowKeyParts`), which the kernel reduces: the facts check's cover check
evaluates the row nodes of a state, the started context's guard `!=` first
on the first case's first strand's path. -/

-- The split is `String.splitOn " "`'s.
#guard ["!=", "/", "+ u64", "cvt i8 u8", "a  b", "", "x "].all fun s =>
  rowKeyParts s == (match s.splitOn " " with
    | row :: targs => (row, targs)
    | [] => (s, []))

example : rowKeyParts "cvt i8 u8" = ("cvt", ["i8", "u8"]) := by decide +kernel

/-! ## The prediction's checks on the wrong codes

`FirstCasePredicted.lean`'s kernel proof reads the prediction in the first
case's states; each wrong code fails the check that reads what it changed. -/

/-- Whether a code fails the prediction's check of that name. -/
def failsCheck (c : SrcCode σ1) (name : String) : Bool :=
  (predictedChecks c).any fun (n, ok) => n == name && !ok

#guard predictedStates firstCaseSym
-- Without the guard's branch the started context's block entry has no
-- `value^ != 0`.
#guard failsCheck (noGuardBranch firstCaseSym) "child's entry value^ != 0"
-- With the binder's facts on each other's edge the body's entry has no
-- `index < 1` and the loop's exit no `index >= 1`.
#guard failsCheck binderSwapped "body entry index < 1" && failsCheck binderSwapped "exit index >= 1"
-- Without the scope ends each object's state stays a root after its
-- statement.
#guard failsCheck noLeave "no main object state after its end" &&
  failsCheck noLeave "no child object state after its end"
-- With the result bound where the call starts it is a root before the join.
#guard failsCheck boundAtStart "no result before the join"
-- A derivation that derives nothing leaves out the header's upper bound.
#guard ((predictedChecks firstCaseSym).filter (!·.2)).isEmpty &&
  (match stateAt firstCaseSym (fun _ _ => false) (SPt.of (sp "main" [1] 2)) with
   | some st => match st.rootSide predictedBinder with
     | some b => !st.states .le b (.const 1)
     | none => false
   | none => false)

#eval show IO Unit from do
  let guarded := codeSym guardedDivisionCode
  IO.println s!"OP-17 guarded: {repr (divisionVerdict guarded)}"
  IO.println s!"OP-17 branch removed: {repr (divisionVerdict (noGuardBranch guarded))}"
  for (name, c) in [("noGuardBranch", noGuardBranch firstCaseSym), ("binderSwapped", binderSwapped),
                    ("noLeave", noLeave), ("boundAtStart", boundAtStart)] do
    let failed := (predictedChecks c).filterMap fun (n, ok) => if ok then none else some n
    IO.println s!"prediction {name}: {failed}"
  for (name, c) in [("noLeave", noLeave), ("guardInverted", guardInverted),
                    ("binderSwapped", binderSwapped), ("noAtomic", noAtomic),
                    ("notConsumed", notConsumed), ("boundAtStart", boundAtStart)] do
    for (order, ms) in [("first", firstMachines), ("second", secondMachines)] do
      let F := factsOf c
      let m :: rest := ms | throw (IO.userError "empty execution")
      let ps := (rest.foldl (factsStep F) (factsStart F m)).problems
      IO.println s!"fold {name} {order}: {(ps.map problemText).eraseDups.take 4}"

end FirstCaseStates
