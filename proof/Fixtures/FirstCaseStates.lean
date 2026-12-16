import Fixtures.FirstCase
import Whitefoot.RootPlaces

/-!
# The first concurrent case's states at its arrivals

`Whitefoot/FirstCaseState.lean` gives the first case's symbolic code,
`firstCaseSym`. These guards run two executions of the case on the machine,
the one `run` picks, the first schedule of `FirstCaseReachable`, and one
that passes the second, and decide STATE-1 at every arrival `arrivalsOf`
reads from each execution's start, with the machine's stores as the oracle:
at each arrival the activation's witness is what the edge it took gives
(`SrcCode.arrive`), each value of its own and each version with no cases
read from the store at the place of the root that holds it, the parameters'
versions at entry from the activation's entry store, and each root reached
through a reference placed by `arrivalsOf` where the reference its binding
holds points (`placesAt` under `referentBinding`). Every
arrival's point has a state and is reached over an edge of the code from the
activation's last point, and `checkCovers` finds no problem.

Six controls change one rule of the code each and find the problem it
causes: without the scope end of the atomic statement's state, main's state
keeps the object's state after the started context wrote it; a guard
holding on the wrong edge, binder facts on the wrong edges, no atomic
statement's edges, a moved handle not consumed, and a starting call's result
bound where it starts and not at its join. A seventh control drops the
counted binder from the first arrival's witness inputs. Shape checks read the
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

/-- One activation's witness: the point it last arrived at, and the content
of each version with no cases and of each value of its own the edges it took
gave. -/
structure Wit where
  last : SourcePt
  base : List (String × Owned) := []
  own : List (String × Held) := []

/-- The witness after an edge: each value of its own and each version with
no cases it makes, by the node's kind in the state it reaches, holds what
the store holds at its root's place, none where it holds nothing. -/
def witnessOver {σ : StateSetting} (st : State σ) (w : Wit) (x : Arrive σ) (place : String → Option Place) (store : Store) : Wit :=
  x.owns.foldl (fun (w : Wit) (nr : String × String) =>
    let (n, r) := nr
    let held := (place r).bind store.get?
    let isBase := match st.node? n with
      | some ⟨_, .ver .base, _⟩ => true
      | _ => false
    let bases := w.base.filter fun (p : String × Owned) => p.1 != n
    let owns := w.own.filter fun (p : String × Held) => p.1 != n
    if isBase then
      let base := match held with
        | some (.owned o) => (n, o) :: bases
        | _ => bases
      { w with base }
    else
      let own := match held with
        | some h => (n, h) :: owns
        | none => owns
      { w with own }) w

/-- On a return the caller's continuation takes its result from the
callee's last step [CALL-6]. This also gives the witness for a discarded
result, which the caller's store need not hold. -/
def returnedValue (code : SourceCodeK) (before : Option (Machine SourcePt)) (sa : StepArrival SourcePt) :
    Option Held := do
  let .back := sa.how | none
  let m ← before
  let f ← sa.stepped
  let st ← m.strand? sa.strand
  match execRow st.reach (Code.rowAt code f.point f.act) m.store [] with
  | .ok _ _ (.ret [v]) => some (.owned v)
  | _ => none

/-- STATE-1 decided at every arrival of an execution of `code` under
the witness its run gives, in setting `σ` with derivation `derives` and the
history `hist` reads: each problem, with the point where it arose. The
machines `ms` are the execution's from its start, and `referent` names the
binding that holds the reference a root stands for (`placesAt`). -/
def walkCoversWith (σ : StateSetting) (derives : State σ → Obligation → Bool) (hist : Array Event → σ.History)
    (code : SourceCodeK) (c : SrcCode σ) (ms : List (Machine SourcePt))
    (referent : String → Option String) : List String :=
  let states := statesOf c derives
  let steps := (List.range ms.length).flatMap fun i =>
    (arrivalsAt ms i).map fun sa => (sa, returnedValue code (ms[i - 1]?) sa)
  let visits := steps.zip (arrivalsOf σ hist c.joinOf c.preds referent ms)
  (visits.foldl (fun (acc : List (ActId × Wit) × List String) ((sa, result), (dst, a)) =>
    let (wits, problems) := acc
    let act := sa.frame.act
    let here := s!"{dst.fn} at {dst.pos}, phase {dst.phase}"
    let others := wits.filter fun (p : ActId × Wit) => p.1 != act
    match states.lookup (SPt.of dst) with
    | none => ((act, { last := dst }) :: others, problems ++ [s!"{here}: no state"])
    | some st =>
      let (w, found) : Wit × List String :=
        match wits.lookup act with
        | none => ({ last := dst }, [])
        | some w =>
          match c.arrive w.last dst with
          | [x] =>
            let w := witnessOver st w x a.place a.store
            match x.result, result with
            | some name, some h => ({ w with own := (name, h) :: w.own.filter (·.1 != name) }, [])
            | _, _ => (w, [])
          | [] => (w, [s!"{here}: no edge of the symbolic code from {w.last.pos}, phase {w.last.phase}"])
          | _ => (w, [s!"{here}: more than one edge from {w.last.pos}, phase {w.last.phase}"])
      let fn := code.source.fn? dst.fn
      let params := (fn.map fun (f : SourceFn) => f.params).getD []
      let refParams := (fn.map fun (f : SourceFn) => f.refParams).getD []
      let base : String → Option Owned := fun x =>
        match entryBaseOf a.entry act params refParams x with
        | some o => some o
        | none => w.base.lookup x
      let v : SValuation := { base, own := fun x => w.own.lookup x, took := a.took, place := a.place }
      let r := checkCovers σ st a v fun _ => ""
      ((act, { w with last := dst }) :: others, problems ++ found ++ r.problems.map (s!"{here}: " ++ ·)))
    ([], [])).2

/-- `walkCoversWith` of the first case: its setting, derivation and source,
with the library's referent bindings by default. -/
def walkCovers (c : SrcCode σ1) (ms : List (Machine SourcePt))
    (referent : String → Option String := referentBinding) : List String :=
  walkCoversWith σ1 firstCaseDerives (fun _ => ()) firstCaseCode c ms referent

-- Every arrival of both executions has a state, is reached over an edge of
-- the code, and meets its state.
#eval show IO Unit from do
  let bad := walkCovers firstCaseSym firstMachines ++ walkCovers firstCaseSym secondMachines
  unless bad.isEmpty do throw (IO.userError ("first case's states: " ++ " | ".intercalate bad))

#guard walkCovers firstCaseSym firstMachines == [] && walkCovers firstCaseSym secondMachines == []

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
  srcCode firstCaseParams { firstCaseStateParams with stateOf := fun _ => none } firstCaseSource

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
  let owns := ((c.arrive (sp "main" [1, 0, 1] 5) (sp "main" [1, 0, 1] 6)).head?.map fun (x : Arrive σ1) => x.owns).getD []
  { c with
    table := c.table.map fun (q, i) =>
      if q == joinPt then (q, Into.mapActs (·.filter (!bindsResult ·)) i)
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

/-- The first case's code without the guard's branch. -/
def noGuardBranch : SrcCode σ1 :=
  mapCode (·.filter fun a => match a with
    | .branch _ _ site => !has site "guard holds"
    | _ => true) firstCaseSym

#guard guardFact firstCaseSym
#guard !guardFact noGuardBranch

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

-- Both hidden captures must reach the update through the body and the join.
#guard [sp "main" [1, 0, 0], sp "main" [1, 0, 1] 5, sp "main" [1] 3].all fun p =>
  let roots := rootsAt firstCaseSym p
  roots.contains (binderName "%lower" [1]) && roots.contains (binderName "%upper" [1])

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
#guard !exitStatusOwn (srcCode firstCaseParams { firstCaseStateParams with declared := fun _ => none } firstCaseSource)

-- Even an empty contract needs the typed arguments and result of its declaration.
#guard (firstCaseDeclared "std::process::exit_status").any fun d =>
  (d.ctx.params.lookup "code").any (MT.agrees (.owned (.int 8 false))) &&
  (d.ctx.results.lookup "result").any (MT.agrees (.owned exitStatusTy))
#guard (firstCaseDeclared "wait_until_set").any fun d =>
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
  | some f => symEdgesOf firstCaseParams firstCaseStateParams src f (sp "wait_until_set" [0])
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
example : ((stateAt (srcCode firstCaseParams firstCaseStateParams childSource) firstCaseDerives
    (SPt.of (sp "wait_until_set" [0, 0, 0]))).map fun (st : State σ1) => st.facts.any (·.source == .branch)) = some true := by
  decide +kernel

end FirstCaseStates
