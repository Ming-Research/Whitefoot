import Fixtures.FirstCase
import Whitefoot.RootPlaces
import Whitefoot.FirstCaseProof.FactsClosure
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
keeps the object's state after the started context wrote it. A short
execution catches this while main is still at its statement's exit.
The other controls cover a guard holding on the wrong edge, binder facts
on the wrong edges, missing atomic edges, a moved handle left unconsumed,
and a starting call's result bound before its join. Each of these six
changes must also fail the closure at the same point with the same
diagnostic as the fold. A seventh control drops the
counted binder from the first arrival's witness inputs. Shape checks read the
states: the guard's fact over the object's state, the scope ends, the
counted loop's header and its update, the join points and predecessors, and
a declared call's result as a value of its own; and an atomic statement
whose guard is a declared call has no edge.
-/

namespace FirstCaseStates

open Kernel FirstCaseProbe

abbrev σ1 := firstCaseStateSetting

/-! ## Arrival records shared by the fold and the closure

The first case revisits one header. Here two joins alternate. Read the
latest incoming edge of each join in its own activation [STATE-1, STATE-4]
through the same interface as the coverage check. -/

/-- The numbered points below are no overlap member's. -/
instance : PointReading Nat := {}

private def joinAt : Nat → Option String
  | 10 => some "a"
  | 20 => some "b"
  | _ => none

private def incoming : Nat → List Nat
  | 10 => [0, 20]
  | 20 => [10, 1]
  | _ => []

private def visit (w : ArrivalState Nat) (act : ActId) (live : List ActId) (points : List Nat) :=
  arrivalsInto { terminal := joinAt } incoming (fun _ => []) w (points.map fun p =>
    { strand := act.1, frame := { act, point := p, origin := act.1 },
      how := .transfer, stepped := none }) { store := { acts := live } }

private def snapshot (w : ArrivalState Nat) (s : StrandId) (act : ActId) :=
  let a := arrivalRead σ1 ValidityDigest.ofTrace (fun _ => none) (some w) s
    { act, point := 0, origin := act.1 } {}
  (a.entry.acts, a.took "a", a.took "b")

-- A child and a nested activation visit the same points while the caller
-- is at 20. Its next visit to 10 must still come from 20 [EXEC-2].
#guard match (arrivalRecords { terminal := joinAt } incoming (fun _ => []) [{}]).head? with
  | none => false
  | some w =>
    let root : ActId := ([], 0)
    let child : ActId := ([0], 0)
    let call : ActId := ([], 1)
    let first := visit w root [root] [0, 10, 20]
    let other := visit first child [root, child] [1, 20]
    let nested := visit other call [root, child, call] [0, 10]
    let back := visit nested root [root, child] [10]
    let next := visit back root [root, child] [1, 20]
    -- 1 is absent from 10's predecessors. Forget only a, then re-enter it.
    let missing := visit next root [root, child] [1, 10]
    let again := visit missing root [root, child] [0, 10]
    snapshot first [] root == ([root], some 0, some 0) &&
      snapshot back [] root == ([root], some 1, some 0) &&
      snapshot next [] root == ([root], some 1, some 1) &&
      snapshot missing [] root == ([root], none, some 1) &&
      snapshot again [] root == ([root], some 0, some 1) &&
      snapshot again [0] child == ([root, child], none, some 1) &&
      snapshot again [] call == ([root, child, call], some 0, none) &&
      snapshot again [0] root == ([], none, none)

/-! ## Row names and constant comparisons -/

-- Only an ASCII space separates fields, including empty fields at both
-- ends. A tab and a multibyte character stay in the same field.
#guard rowKeyParts "  α\tβ u64 " == ("", ["", "α\tβ", "u64", ""])

-- Check the header's derivation on a strict comparison at its boundary
-- [REL-1, DER-3]. An unknown operand cannot be assumed to be zero.
private def belowOne (t : Term) : Bool :=
  firstCaseDerives {} (.holds .localInvariant 0 (.rel (.cmp .lt t (.lit 64 false 1))) none)

#guard belowOne (.lit 64 false 0)
#guard !belowOne (.lit 64 false 1)
#guard !belowOne (.name "unknown")

/-! ## The two executions -/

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

/-- An execution that passes the second schedule: the root context's ten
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
#guard (secondMachines.getLast?.bind (·.ended)) == some [.owned (exitStatusValue 0)]

/-- What the facts check reads of the first case under a symbolic code `c`,
`referent` naming the binding that holds the reference a root stands for
(`placesAt`), the library's by default. -/
def factsOf (c : SrcCode σ1) (referent : String → Option String := referentBinding) : FactsSpec σ1 :=
  { firstCaseFactsSpec with sym := c, referent := referent }

/-- A problem of the facts check as the fixtures and the state monitor's
comparison read it: its point, then what failed. -/
def problemText (p : FactsProblem) : String :=
  s!"{p.point.fn} at {p.point.pos}, phase {p.point.phase}: {p.text}"

/-- All problems of ready strands while folding `factsStep` from the start,
including those found while a different strand steps. -/
def foldProblems (c : SrcCode σ1) (ms : List (Machine SourcePt))
    (referent : String → Option String := referentBinding) : List FactsProblem :=
  match ms with
  | [] => []
  | m :: rest =>
    let F := factsOf c referent
    (rest.foldl (factsStep F) (factsStart F m)).problems

/-- The problems found at arrivals, with the point where each arose.
The state monitor compares these against the execution's arrivals. -/
def walkCovers (c : SrcCode σ1) (ms : List (Machine SourcePt))
    (referent : String → Option String := referentBinding) : List String :=
  ((foldProblems c ms referent).filter (·.arrived)).map problemText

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
  !ms.isEmpty && (foldProblems firstCaseSym ms).isEmpty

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
  let joinPt := { SPt.of (sp "main" [1, 0, 1] 5) with tag := "call 0" }
  let startPt := SPt.of (sp "main" [1, 0, 2])
  let moved : List (Act σ1) := match c.table.lookup joinPt with
    | some (.continuation _ _ info after) => .own info.result info.resultTy :: after.filter bindsResult
    | _ => []
  let owns := ((c.arrive (sp "main" [1, 0, 1] 5) (sp "main" [1, 0, 1] 6)).head?.map fun (x : Arrive σ1) => x.owns).getD []
  { c with
    table := c.table.map fun (q, i) =>
      if q == joinPt then
        match i with
        | .continuation p before _ after => (q, .step p (before ++ after.filter (!bindsResult ·)))
        | _ => (q, i)
      else if q == startPt then (q, Into.mapActs (· ++ moved) i)
      else (q, i),
    arrivals := c.arrivals.map fun ((s, d), xs) =>
      if s == sp "main" [1, 0, 1] 5 && d == sp "main" [1, 0, 1] 6 then ((s, d), xs.map fun (x : Arrive σ1) => { x with owns := [] })
      else if s == sp "main" [1, 0, 1] && d == sp "main" [1, 0, 2] then ((s, d), xs.map fun (x : Arrive σ1) => { x with owns })
      else ((s, d), xs) }

/-- Only the first edge into the counted header omits the binder from
`owns`. The header and the update edge still give the original binder. -/
def missingBinder : SrcCode σ1 :=
  let entry := (sp "main" [1], sp "main" [1] 2)
  let root := binderName "index" [1, 0]
  let arrivals := firstCaseSym.arrivals.map fun (edge, xs) =>
    if edge == entry then
      (edge, xs.map fun (x : Arrive σ1) => { x with owns := x.owns.filter (·.2 != root) })
    else (edge, xs)
  { firstCaseSym with arrivals }

/-- Whether some problem of a walk is at a point and says what `what` says. -/
def foundAt (ps : List String) (at_ what : String) : Bool :=
  ps.any fun p => p.startsWith at_ && has p what

-- Without the scope end of the atomic statement's state, an arrival of main
-- after the started context's write finds the state's content main wrote.
#guard foundAt (walkCovers noLeave firstMachines) "main at" "the root value@[1, 0, 2, 0]^ does not hold"
#guard foundAt (walkCovers noLeave secondMachines) "main at" "the root value@[1, 0, 2, 0]^ does not hold"

/-- Keep main at the exit of its atomic statement while the child begins
its statement, takes effect and writes 2. -/
def throughChildWrite : List (Machine SourcePt) :=
  stepsThrough firstCaseCode firstCaseEnv (beginsAtOneSchedule ++ [[0], [0], [0]])
    (Machine.start firstCaseCode)

-- The child invalidates the stale root before main moves again. Filtering
-- to arrivals alone would miss the first failure at this point.
#guard (foldProblems firstCaseSym throughChildWrite).isEmpty
#guard (walkCovers noLeave throughChildWrite).isEmpty
#guard match (foldProblems noLeave throughChildWrite).head? with
  | some p => p.strand == [] && !p.arrived && p.point == sp "main" [1, 0, 2] 8 &&
      p.text.startsWith "the root value@[1, 0, 2, 0]^ does not hold"
  | none => false

-- A guard holding on the wrong edge is false at the block's entry.
#guard foundAt (walkCovers guardInverted firstMachines) "wait_until_set at [0, 0, 0], phase 0"
  "the fact [0].0 guard holds"
-- The binder's facts on each other's edge: `index >= 1` is false in the body.
#guard foundAt (walkCovers binderSwapped firstMachines) "main at [1, 0, 0], phase 0" "the fact [1].2 inside"
#guard foundAt (walkCovers missingBinder firstMachines) "main at [1], phase 2"
  "the root index@[1, 0] does not hold the content of its version"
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

/-! ## The same controls over every interleaving -/

/-- Each mutation must first fail a ready strand's check. A key missing from
the list, the start's included, cannot satisfy this control by itself. A key
can have several incoming edges, so compare the strand, point and full
text with the fold, leaving out its arrival flag for the last step. -/
private def checkClosureFailure (name : String) (c : SrcCode σ1) (ms : List (Machine SourcePt))
    (point : SourcePt) (reason : String) : IO Unit := do
  let F := factsOf c
  let env := firstCaseEnv.unordered
  let fix := Machine.fixUp (atomicHeaderAt firstCaseParams firstCaseSource) firstCaseWalk
  let node := envFreeNoCopies firstCaseCode
  let keys := keysAlong F ValidityDigest.step firstCaseCode env fix
    (keyTree F ValidityDigest.step firstCaseCode env fix Machine.sameKeyB 256)
  if closedFacts F ValidityDigest.step firstCaseCode env node fix Machine.sameKeyB keys then
    throw (IO.userError s!"{name} passed the closure")
  let some e := keys.find? (fun k => !keyChecks F ValidityDigest.step firstCaseCode env node fix Machine.sameKeyB keys k)
    | throw (IO.userError s!"{name} failed only at the start key")
  let m := fix e.m
  unless node m do throw (IO.userError s!"{name} failed the node check")
  let some p := (readyProblems F e.records e.past e.wits [] [] m).head?
    | throw (IO.userError s!"{name} first failed on an outgoing edge")
  let some q := (foldProblems c ms).head?
    | throw (IO.userError s!"{name} passed the fold")
  unless p.point == point && p.text.startsWith reason && p.strand == q.strand &&
      p.point == q.point && p.text == q.text do
    throw (IO.userError s!"{name} closure {problemText p}, fold {problemText q}")
  IO.println s!"{name} closure and fold first fail in strand {p.strand} at {problemText p}"

#eval show IO Unit from do
  checkClosureFailure "noLeave" noLeave throughChildWrite (sp "main" [1, 0, 2] 8)
    "the root value@[1, 0, 2, 0]^ does not hold the content of its version"
  checkClosureFailure "guardInverted" guardInverted firstMachines (sp "wait_until_set" [0, 0, 0])
    "the fact [0].0 guard holds (a branch's condition) is not true"
  checkClosureFailure "binderSwapped" binderSwapped firstMachines (sp "main" [1, 0, 0])
    "the fact [1].2 inside (a loop header) is not true"
  checkClosureFailure "noAtomic" noAtomic firstMachines (sp "main" [1, 0, 2, 0, 0]) "no state"
  checkClosureFailure "notConsumed" notConsumed firstMachines (sp "main" [1, 0, 2])
    "the root handle@[1, 0, 0] does not hold the content of its version"
  checkClosureFailure "boundAtStart" boundAtStart firstMachines (sp "main" [1, 0, 1] 6)
    "the root pending@[1, 0, 1] does not hold the content of its version"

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

-- Keep both comparisons in the state. Restricting the guard to a result
-- variant loses its unconditional truth. Relabeling the type facts loses
-- the evidence that the frame read actual content rather than a default.
#guard match stateAt (codeSym guardedDivisionCode) firstCaseDerives (SPt.of divisionPoint) with
  | some st =>
    let routed := st.facts.map fun f =>
      if f.source == .branch then
        { f with route := some ("result", "Ok"), backExit := none, exitClause := by intro _ h; cases h }
      else f
    let untyped := st.facts.map fun f =>
      if f.source == .type then
        { f with source := .row, backExit := none, exitClause := by intro _ h; cases h }
      else f
    let root := referentName valueBinding
    divisorGuarded st root && !divisorGuarded { st with facts := routed } root &&
      !divisorGuarded { st with facts := untyped } root
  | none => false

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
      hiddenName "lower" [1], hiddenName "upper" [1]].all (!rs.contains ·)

#guard stateRootEnds firstCaseSym && bodyRootsEnd firstCaseSym
#guard !stateRootEnds noLeave && !bodyRootsEnd noLeave

-- Both hidden captures must reach the update through the body and the join.
#guard [sp "main" [1, 0, 0], sp "main" [1, 0, 1] 5, sp "main" [1] 3].all fun p =>
  let roots := rootsAt firstCaseSym p
  roots.contains (hiddenName "lower" [1]) && roots.contains (hiddenName "upper" [1])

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

-- Even an empty contract needs the typed arguments and result of its declaration.
#guard (firstCaseDeclared firstCaseSource "std::process::exit_status").any fun d =>
  (d.ctx.params.lookup "code").any (MT.agrees (.owned (.int 8 false))) &&
  (d.ctx.results.lookup "result").any (MT.agrees (.owned exitStatusTy))
#guard (firstCaseDeclared firstCaseSource "wait_until_set").any fun d =>
  (d.ctx.params.lookup "cell").any (MT.agrees (.owned (Ty.prelude "Shared" [.int 64 false]))) &&
  (d.ctx.results.lookup "result").any (MT.agrees (.owned .unit))
-- The fragment reads the same declaration of appendix B in its own types.
#guard ((Fixture.sourceParams { aliases := [], fns := [] } []).declared "std::process::exit_status").any fun d =>
  (d.ctx.params.lookup "code").any (Fixture.sourceStateSetting.sameTy (Whitefoot.Ty.int .u8)) &&
  (d.ctx.results.lookup "result").any
    (Fixture.sourceStateSetting.sameTy (Whitefoot.Ty.named ["std", "process", "ExitStatus"]))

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

end FirstCaseStates
