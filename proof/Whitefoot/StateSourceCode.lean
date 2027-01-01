module

public import Whitefoot.Arrivals
public import Whitefoot.StateSourceEdges
public import Whitefoot.StateSummaries

/-!
# A source's symbolic code (part L8)

The symbolic code (`SymCode`) of a `Source`, read from its derivation tree
beside the construct table's rows (`Whitefoot/Rows.lean`): its points are the
rows' points (`SourcePt`), and its edges are those `sourceRowWith` takes
(`symEdgesOf`). A loop's header, a call's continuation, an invariant
statement and a function's entry are points of their own, which the
machine's walk passes without a step (`Passed`). A counted loop's header
comes before its machine point (phase 2), entered from the preheader with the
update as its next-header input. The end of an activation is a point too,
which no machine reaches: its state is the one a function's postconditions
are read in, and the acts that evaluate the returned value lead to it
(`SrcCode.exits`). Every point's state is then `statesOf`'s,
computed by the library's rules (`stateAtEntry`, `State.perform`, `join`,
`header`, `callContinuation`, `State.localInvariant`).

Each edge also says how an arrival over it sets its activation's valuation
(`Arrive`). It gives the ordered join inputs and local reads, the call's
result, each run of elements it forms and each other value of its own
with the root whose place then holds it, marking where a header's
values begin.
-/

@[expose] public section


namespace Kernel

/-- A point of the symbolic code: a machine point (`tag` empty), a point
the walk passes without a step: a function's entry, a call's continuation,
an invariant statement, a loop's header; or the end of an activation. -/
structure SPt where
  fn : String
  pos : SPos
  phase : Nat := 0
  tag : String := ""
  deriving DecidableEq, Repr, Hashable

/-- The point of the symbolic code at a point of the rows. An overlap member is
its statement: at its entry the statement's point, and at its return the point
after the statement's call, which is the call of its one edge
(`SymEdge.callPoint`). -/
def SPt.of (pt : SourcePt) : SPt :=
  { fn := pt.fn, pos := pt.pos, phase := if pt.callAct?.isSome && pt.phase == memberReturnPhase then 0 else pt.sourcePhase,
    tag := if pt.callAct?.isSome && pt.phase == memberReturnPhase then "call 0" else "" }

/-- A point that is no member's is its own. -/
theorem SPt.of_plain {pt : SourcePt} (h : pt.caller = none) :
    SPt.of pt = { fn := pt.fn, pos := pt.pos, phase := pt.phase } := by
  simp [SPt.of, SourcePt.callAct?, SourcePt.sourcePhase, h]

/-- The point after an edge's call, from which the edge's walk goes on. -/
def SymEdge.callPoint {σ : StateSetting} (e : SymEdge σ) : SPt := { SPt.of e.src with tag := s!"call {e.k}" }

/-- The invariant statements a walk passes from `start`, each a point of its
own, up to a loop's header if it passes one: the points, the last one with
the acts still to make, and the loop and what the walk passes after its
header. -/
def passChain {σ : StateSetting} (f : SourceFn) (inv : SPos → Option LocalInvariant) (base : SPt) (label : String)
    (start : SPt × List (Act σ)) :
    List Passed → Nat → List (SPt × Into σ SPt) →
      List (SPt × Into σ SPt) × (SPt × List (Act σ)) × Option (SPos × List Passed)
  | [], _, pts => (pts, start, none)
  | .header q :: rest, _, pts => (pts, start, some (q, rest))
  | .invariant ipos :: rest, j, pts =>
    match inv ipos with
    | some i =>
      let v : SPt := { base with tag := s!"{label} invariant {j}" }
      -- A single edge can pass proofs at successive block ends. Leave
      -- each root only after the last proof still in its scope [REL-3].
      let live := rootsBefore f ipos
      let (later, now) := start.2.partition fun
        | .leave r => live.contains r
        | _ => false
      passChain f inv base label (v, later) rest (j + 1)
        (pts ++ [(v, .invariant start.1 now i s!"invariant {ipos}")])
    | none => passChain f inv base label start rest (j + 1) pts

/-- A state in which a relation is read before it enters a state: the point
before it with the acts that reach it, the relations read, and the steps of a
local invariant's certificate, which are judged in the same state [PRF-1], or
at a counted loop's header those of its separation certificate [PAR-3]. A
step's reads are made for chapter 7 alone (`InvariantReadsListed`): no state
keeps what a step states. The machine
passes an invariant statement or a loop's header without stopping, so the
reads are made in the state at the end of the edge that reaches it. -/
structure ReadSite (σ : StateSetting) where
  input : SPt × List (Act σ)
  clauses : List Stated
  steps : List ProofUse := []

/-- The local invariants among a chain's points, each read in the state
before it. -/
def localReads {σ : StateSetting} (pts : List (SPt × Into σ SPt)) : List (ReadSite σ) :=
  pts.filterMap fun (_, into) =>
    match into with
    | .invariant p acts inv _ =>
      some { input := (p, acts), clauses := [.rel inv.rel], steps := inv.certificate.getD [] }
    | _ => none

/-- A header supplies a version for each written root whose binding it does
not summarize and, in a counted loop, the binder. Each value is paired with the
root that holds it. -/
def HeaderInfo.owns (h : HeaderInfo) : List (String × String) :=
  h.overlayRoots.map (fun r => (h.name ++ " " ++ r, r)) ++
    (h.counted.toList.map fun b => (b.value, b.root))

/-- A reference to a run that an edge forms [REF-4], by its name and the
edge's source with the acts that form it. Its length is the state's own value,
computed from it. -/
structure RunFormed (σ : StateSetting) where
  name : String
  input : SPt × List (Act σ)

/-- The runs a list of acts from a point forms, in order. -/
def runsFormed {σ : StateSetting} (p : SPt) (acts : List (Act σ)) : List (RunFormed σ) :=
  acts.filterMap fun
    | .formRange name .. | .slice name .. | .entries name .. => some { name, input := (p, acts) }
    | _ => none

/-- An arrival records its source, the edge it takes among its source's
(`choice`: which way a conditional went, which arm a `match` took), the terminal
join input (`join`) and the result the callee returns. `events` interleaves
all join choices with local reads in edge order. `owns` pairs each other value the
edge makes with the root that holds it, but for what its call wrote
(`writes`) and the runs it forms (`formed`), whose contents the state's own
operands give. These include object handles, starting calls' results at their
joins, atomic statements' states, header versions and counted binders. A
header's summaries are named by the header, its entering input and the input
the edge brings (`passes`), whose own references give their values. `reads`
covers local invariants up to the header and the header's own batch, the steps
of its loop's separation certificate with it. `afterHeader` covers
the local invariants that follow it. -/
structure Arrive (σ : StateSetting) where
  src : SourcePt
  choice : Option Nat
  join : Option (String × Nat) := none
  /-- Choices and reads between the two machine points, in execution order. -/
  events : List EdgeEvent := []
  result : Option String := none
  owns : List (String × String) := []
  /-- The number of entries in `owns` preceding the header's values.
  With no header all entries are set before `reads`. -/
  headerStart : Option Nat := none
  /-- Each write of the edge's call [CALL-6]: the name its versions take and
  the reference value the callee writes through, whose paths give the roots
  written. -/
  writes : List (String × String) := []
  /-- The header the edge passes, with the state that enters its loop and the
  one this edge brings there: for each the point it is computed from and the
  acts that follow. -/
  passes : Option (HeaderInfo × (SPt × List (Act σ)) × (SPt × List (Act σ))) := none
  /-- The references to runs the edge forms [REF-4]. -/
  formed : List (RunFormed σ) := []
  /-- The point after the edge's call, before anything else the edge passes.
  Its state has each reference value `writes` names. -/
  called : Option SPt := none
  /-- The call the edge's row makes in place, whose result is what the row's
  operation gives of its operands [OP-1]: the result's name, the operation's
  (`rowKeyOf`) and the operands' in the order of the parameters, with the point
  and the acts that evaluate them. -/
  applied : Option (String × String × List String × (SPt × List (Act σ))) := none
  reads : List (ReadSite σ) := []
  afterHeader : List (ReadSite σ) := []

-- spec PRF-1 653094dd6b4bb89c
/-- The arrival with the header it passes: the header's relations read in
the state at the end of the incoming edge, before the header's own values
change, and the local invariants after the header. A counted loop's
invariants read its binder there as the incoming edge leaves it. `steps` are
those of the loop's separation certificate. PRF-1 judges them for any two
iterations, so they are read with the invariants, on the edge that enters the
loop and on each that goes round to it. -/
def Arrive.withHeader {σ : StateSetting} (a : Arrive σ) (last : SPt × List (Act σ)) (steps : List ProofUse) :
    Option ((HeaderInfo × (SPt × List (Act σ))) × List (ReadSite σ)) → Arrive σ
  | none => a
  | some ((h, entering), rest) =>
    { a with
      owns := a.owns ++ h.owns
      headerStart := some a.owns.length
      passes := some (h, entering, last)
      reads := a.reads ++ [{ input := last, clauses := h.stated, steps }]
      afterHeader := rest }

/-- How an arrival over the edge sets the valuation, but for what it reads and
a header it passes: `join` is the join input it is. A joining step receives
its result in the binding's root (in `owns`), without returning from a call
on this strand. -/
def SymEdge.arrive {σ : StateSetting} (e : SymEdge σ) (join : Option (String × Nat)) : Arrive σ :=
  { src := e.src, choice := some e.k, join
    result := if e.src.phase == 5 then none else e.call.map fun (c : SymCall σ) => c.info.result
    owns := e.owns, formed := runsFormed (SPt.of e.src) e.acts
    writes := e.call.toList.flatMap fun c =>
      (callWrites σ c.info).zipIdx.map fun ((ref, _), i) => (c.info.writeName i, ref)
    called := e.call.map fun _ => e.callPoint
    applied := e.call.bind fun c => c.applies.map fun row =>
      (c.info.result, row, c.info.contract.params.filterMap (c.info.values.lookup ·), (SPt.of e.src, e.acts)) }

/-- The states an edge's atomic entries open: the root of each with the
binding that holds the reference to it. -/
def SymEdge.opens {σ : StateSetting} (e : SymEdge σ) : List (String × String) :=
  e.acts.filterMap fun
    | .atomic root _ _ _ => (referentBinding root).map (root, ·)
    | _ => none

/-- The end of an activation: its point, the name of the value it returns
there and the variants that value may hold [REL-6], and what the edge to it
sets in the activation's valuation, its call's result and writes among
them. -/
structure ExitPoint (σ : StateSetting) where
  point : SPt
  value : String
  info : ExitInfo
  arrive : Arrive σ

/-- The points an edge that ends its activation adds: its call's
continuation, where it makes one, and the end, whose state its last acts
give. -/
def SymEdge.exitPoints {σ : StateSetting} (e : SymEdge σ) : Option (List (SPt × Into σ SPt) × ExitPoint σ) :=
  e.exit.map fun x =>
    let s := SPt.of e.src
    let point : SPt := { s with tag := s!"exit {e.k}" }
    (match e.call with
     | some c => [(e.callPoint, .continuation s e.acts c.info []), (point, .step e.callPoint c.after)]
     | none => [(point, .step s e.acts)],
     { point, value := x.value, info := x.info, arrive := e.arrive none })

/-- Symbolic states, their dependency order and the next inputs of loop
headers. `arrivals` uses the actual machine source and destination as its
key. Each arrival describes the valuation changes on that edge, including
the ordered choices and reads at intermediate symbolic points. `joins`
names terminal joins and `predecessors` gives their input representatives.
Several machine edges can share a terminal input after an earlier join. -/
structure SrcCode (σ : StateSetting) where
  table : List (SPt × Into σ SPt)
  nexts : List (SPt × List (SPt × List (Act σ)))
  order : List SPt
  arrivals : List ((SourcePt × SourcePt) × List (Arrive σ))
  joins : List (SourcePt × String) := []
  predecessors : List (SourcePt × List SourcePt) := []
  /-- The roots each point's row opens (`SymEdge.opens`). -/
  opened : List (SourcePt × List (String × String)) := []
  /-- Each call a reachable point starts [WAIT-3]: the point, the acts that
  evaluate its arguments and what it is given. A start changes nothing the
  caller knows, so no point's state arises from it. -/
  starts : List (SPt × List (Act σ) × CallInfo σ) := []
  /-- Each object a reachable point makes: the point, the acts that evaluate
  the argument and the argument's value. -/
  objects : List (SPt × List (Act σ) × String) := []
  /-- The local invariants before each function's first point. -/
  entryReads : List (String × List (ReadSite σ)) := []
  /-- The ends of the activations. No machine arrives at one, so `arrivals`
  has no edge to it. -/
  exits : List (ExitPoint σ) := []
  /-- The functions whose headers' summaries still grow in the last round of
  the bound `FnCode.settle` states. Their headers describe no holder. -/
  unsettled : List String := []

/-- How arrivals over the edges from one point to another set the
valuation. -/
def SrcCode.arrive {σ : StateSetting} (c : SrcCode σ) (src dst : SourcePt) : List (Arrive σ) :=
  (c.arrivals.lookup (src, dst)).getD []

/-- Terminal join names and the itinerary of each unambiguous machine edge
whose destination has no caller. -/
def SrcCode.joinOf {σ : StateSetting} (c : SrcCode σ) : JoinMap SourcePt :=
  { terminal := fun p => c.joins.lookup p
    itinerary := fun from_ dst =>
      if dst.caller.isSome then none else
      match c.arrive from_ dst with
      | [arrival] => some arrival.events
      | _ => none }

/-- For a step or terminal join, list one machine source per distinct
symbolic predecessor, in input order. `EdgeLayout.distinctChains` keeps the
first source when edges share a continuation. For a loop header the entering
source comes first, followed by the sources of the next-header inputs.
Use the edge itinerary for choices, including those before local reads.
Only a terminal join without an itinerary uses a source's index here. -/
def SrcCode.preds {σ : StateSetting} (c : SrcCode σ) (p : SourcePt) : List SourcePt :=
  (c.predecessors.lookup p).getD []

/-- The roots the row at a point opens: where the point enters an atomic
statement's block, the statement's state with the statement's binding, whose
reference gives the state its place [SHARE-2]. -/
def SrcCode.opens {σ : StateSetting} (c : SrcCode σ) (p : SourcePt) : List (String × String) :=
  (c.opened.lookup p).getD []

/-- The longest common prefix of positions. -/
def commonPosPrefix : List SPos → SPos
  | [] => []
  | p :: ps => ps.foldl (fun acc q => (acc.zip q).takeWhile (fun (a, b) => a == b) |>.map (·.1)) p

/-- The point where a join's inputs fork: the innermost statement that holds
every input's source, at the phase where it tests its value for a conditional
or a `match` (`testPhase`). -/
def forkOf (prm : RowParams) (src : Source) (f : SourceFn) (srcs : List SourcePt) : Option SPt :=
  let pre := commonPosPrefix (srcs.map (·.pos))
  let pos := if pre.length % 2 == 1 then pre else pre.dropLast
  if pos.isEmpty then srcs.head?.map SPt.of
  else
    let phase := match stmtAt f.body pos with
      | some s0 =>
        let s := s0.stmt
        if (testKind? s).isSome then testPhase prm src f.name (scopeAt f pos) s else 0
      | none => 0
    some { fn := f.name, pos, phase }

/-- The set `seen` closed under `edges`, over at most `n` passes. -/
def reachableGo (edges : List (SourcePt × SourcePt)) : Nat → List SourcePt → List SourcePt
  | 0, seen => seen
  | n + 1, seen =>
    let more := ((edges.filter fun e => seen.contains e.1 && !seen.contains e.2).map (·.2)).eraseDups
    if more.isEmpty then seen else reachableGo edges n (seen ++ more)

/-- Each pass that extends the set reaches a new edge destination. -/
def reachableVia (e0 : SourcePt) (edges : List (SourcePt × SourcePt)) : List SourcePt :=
  reachableGo edges (edges.length + 1) [e0]

/-- The machine points reachable from the function's first point. -/
def reachable {σ : StateSetting} (e0 : SourcePt) (edges : List (SymEdge σ)) : List SourcePt :=
  reachableVia e0 (edges.map fun e => (e.src, e.dst))

/-- The edges of the loop's body and its counted update, and the points from
which they reach the loop's next header: the points that follow the edges
backwards from the header's first point. Staying inside this loop excludes
paths that leave it and can only enter it again on a later iteration of an
outer loop [STATE-5]. -/
def headerReach {σ : StateSetting} (q : SPos) (head : SourcePt) (edges : List (SymEdge σ)) :
    List (SymEdge σ) × List SourcePt :=
  let body := edges.filter fun e =>
    inBlock (q ++ [0]) e.src.pos || (e.src.pos == q && e.src.phase == 3)
  (body, reachableVia head (body.map fun e => (e.dst, e.src)))

/-- Where the place `p`, written at `pos`, lies, with a subscript standing for
any value and every field and payload step kept [STATE-5]: the place itself,
or one below the place the reference it steps through refers to [REF-1]. It is
nothing where the code does not know that place. -/
def writtenPlace (f : SourceFn) (pos : SPos) (p : Tree) : Option (String × SPath) :=
  match p.kids with
  | .node "pbase" [.leaf x] :: steps => do
    let base ← List.lookup x.text (scopeAt f pos)
    match steps with
    | step :: rest =>
      if isReferentStep step then do
        let place ← referentPlaceAt f pos base
        return (place.root, place.path ++ (← wildPath rest))
      else return (base, ← wildPath steps)
    | [] => return (base, [])
  | _ => none

/-- The places the statement at `pos` itself writes: the target of a `set`,
and both places of an exchange its row evaluates [OP-11]. An exchange of
other operands than two references, which no call has, may write anywhere. -/
def stmtWrites (prm : RowParams) (src : Source) (f : SourceFn) (pos : SPos) : List (Option (String × SPath)) :=
  match (stmtAt f.body pos).map (·.stmt) with
  | some s =>
    let target := if s.prod == "set_stmt" then (s.kids.find? (·.prod == "place")).toList else []
    let exchanged : List (Option (String × SPath)) := (rowExprs s).flatMap fun e =>
      match e.kids with
      | [.node "call" ck] =>
        match resolveCall prm src (.node "call" ck), exchangedPlaces ck with
        | .exchange, some (p, q) => [writtenPlace f pos p, writtenPlace f pos q]
        | .exchange, none => [none]
        | _, _ => []
      | _ => []
    target.map (writtenPlace f pos) ++ exchanged
  | none => []

/-- What a step on a path to a loop's next header changes: a place known from
the source, the row's place below what a reference value refers to in the
state after the acts from a point, or a place the code does not know. -/
inductive HeaderWrite (σ : StateSetting) where
  | known (root : String) (place : ChangedPlace)
  | through (input : SPt × List (Act σ)) (ref : String) (row : RowRegion)
  | anywhere

/-- The writes an edge's own acts make through reference values, each with
the state that has the value: the one after the edge's acts, or the one after
its call. -/
def SymEdge.throughs {σ : StateSetting} (e : SymEdge σ) : List (HeaderWrite σ) :=
  let of := fun (input : SPt × List (Act σ)) (acts : List (Act σ)) => acts.filterMap fun
    | .through ref place _ _ => some (HeaderWrite.through input ref { path := place })
    | _ => none
  of (SPt.of e.src, e.acts) e.acts ++ e.call.toList.flatMap fun c => of (e.callPoint, []) c.after

-- spec STATE-5 220f88e98b3655f9
/-- The writes of the assignments and exchanges in the block that are on a path
to the loop's next header. A step that returns or leaves the loop, and reaches no
next-header input, writes nothing for the header [STATE-5]. A statement the
symbolic code has no edge for, such as one inside a `match` that has an arm
it gives no edge, has no path to follow, so it is taken to write at the
header. A call with no edge is one `missingCalls` reports. -/
def writesIn {σ : StateSetting} (prm : RowParams) (src : Source) (f : SourceFn) (q : SPos) (head : SourcePt)
    (edges : List (SymEdge σ)) : List (HeaderWrite σ) :=
  let depth := (f.body.map (·.tokens.length)).sum + 1
  let (body, back) := headerReach q head edges
  match blockAt f.body (q ++ [0]) with
  | none => []
  | some ss =>
    (positionsIn depth ss (q ++ [0])).filter (fun pos =>
      body.any (fun e => e.src.pos == pos && back.contains e.dst) ||
        !edges.any fun e => e.src.pos == pos) |>.flatMap fun pos =>
      let through := (body.filter fun e => e.src.pos == pos && back.contains e.dst).flatMap SymEdge.throughs
      (stmtWrites prm src f pos).flatMap fun
        | some (root, path) => [.known root { path }]
        | none => if through.isEmpty then [.anywhere] else through

/-- The places calls change on paths reaching the next header [STATE-3,
STATE-5]. Follow the reachable body's edges backwards from the header,
including the counted update. -/
def continuingCallChanges {σ : StateSetting} (f : SourceFn) (q : SPos) (head : SourcePt)
    (edges : List (SymEdge σ)) : List (HeaderWrite σ) :=
  let (body, back) := headerReach q head edges
  (body.filter fun e => back.contains e.dst).flatMap fun e =>
    (e.changes f).map fun ((ref, row), place) =>
      match place with
      | some (root, c) =>
        .known root { c with path := c.path.map fun | .index _ => SStep.index "*" | step => step }
      | none => .through (SPt.of e.src, e.acts) ref row

-- spec STATE-5 220f88e98b3655f9
/-- Whether a path reaches the next header of the loop at `q` over its counted
update, which gives the binder its next value. -/
def countsOn {σ : StateSetting} (q : SPos) (head : SourcePt) (edges : List (SymEdge σ)) : Bool :=
  let (body, back) := headerReach q head edges
  body.any fun e => e.src.pos == q && back.contains e.dst

/-- The roots a write through a reference may reach, whichever it is: each
in scope at the loop but those that hold references, whose bindings only an
assignment to them changes [REF-1]. A binding whose referent the source fixes
holds one whatever type the reading gives its name. -/
def referentRoots {σ : StateSetting} (sp : SourceStateParams σ) (f : SourceFn) (q : SPos) : List String :=
  ((scopeAt f q).filterMap fun (x, r) =>
    let named := Tree.node "expr" [.node "atom" [.node "place" [.node "pbase" [wordLeaf x]]]]
    if knownReference f r || ((sp.exprTy f q named).bind σ.referent).isSome then none else some r) ++
    (staticRefs f q).map (·.2)

/-- What the source alone gives a loop's header: its information with no
summary and with the counted update's write alone, the reference variables a path to its next header rebinds
(`holders`), the changes on such paths, the roots in scope at the loop that a
step of the body may change, where a parameter's referent is one only if the
function's row writes something of it, and the places a change of an unknown place
may be to, which `scope` then restricts. -/
structure OpenHeader (σ : StateSetting) where
  info : HeaderInfo
  holders : List String
  written : List (HeaderWrite σ)
  scope : List String
  anywhere : List (String × ChangedPlace)

/-- Whether the header takes something from the states: the summary of a
reference variable the loop rebinds, or the place a write through a reference is
to, which the source alone leaves to any root in scope. -/
def OpenHeader.readsStates {σ : StateSetting} (o : OpenHeader σ) : Bool :=
  !o.holders.isEmpty || o.written.any fun
    | .through .. => true
    | _ => false

-- spec STATE-5 220f88e98b3655f9
/-- The header with the places its changes are to. `resolve` gives those of a
change through a reference value, or nothing where it does not know them, and
the change may then be to any of `anywhere`. A change of a part below a known
prefix is of that part under each value the prefix covers, whatever its type,
as STATE-5 lets the unknown tail be any of its paths. -/
def OpenHeader.header {σ : StateSetting} (o : OpenHeader σ)
    (resolve : SPt × List (Act σ) → String → RowRegion → Option (List (String × ChangedPlace))) : HeaderInfo :=
  let places := o.written.flatMap fun
    | .known root place => [(root, place)]
    | .through input ref row => (resolve input ref row).getD o.anywhere
    | .anywhere => o.anywhere
  { o.info with writes := (places.eraseDups.filter fun p => o.scope.contains p.1) ++ o.info.writes }

/-- A header lists the places assignments, exchanges and calls change on a path to a
next-header input, restricted to roots in scope at the loop, and the binder of
a counted loop, which the update changes. The referent of a parameter the
function's row writes nothing of is no such root: the row lists every write
through a parameter, so no step of the loop changes it. A binding whose referent the source
fixes is none of them (`knownReference`). A write whose place the code does not
know may be to any of `referentRoots`. A counted binder starts at the lower
capture and takes the update's sum on each next-header input [STATE-5]. A reference variable such a path rebinds is one
of `holders`, whose summary the states give (`FnCode.settle`) [REF-1]. -/
def headerOf {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (q : SPos)
    (head : SourcePt) (edges : List (SymEdge σ)) : Option (OpenHeader σ) :=
  match stmtAt f.body q with
  | some s0 =>
    let s := s0.stmt
    let written := writesIn prm src f q head edges ++ continuingCallChanges f q head edges
    let bound := ((scopeAt f q).map (·.2)).filter fun r => !knownReference f r
    let changing := (staticRefs f q).filter fun p =>
      !f.refParams.contains p.1 || (σ.rowWrites f.name).any (·.1 == p.1)
    let scope := bound ++ changing.map (·.2)
    let anywhere := (referentRoots sp f q).map fun r => (r, ({ path := [] } : ChangedPlace))
    let holders := bound.filter fun r => !(anywhere.any (·.1 == r)) && written.any fun
      | .known root place => root == r && place.whole
      | _ => false
    let base : HeaderInfo := { name := s!"L{q}", writes := [], invariants := sp.headerInvariants f q }
    let opened := fun info => some { info, holders := holders.eraseDups, written, scope, anywhere }
    if s.prod == "loop_stmt" then opened base
    else if s.prod == "for_stmt" then
      match bindsIn s 0 with
      | [x] =>
        let root := binderName x (q ++ [0])
        let writes := if countsOn q head edges then [(root, ({ path := [] } : ChangedPlace))] else []
        let counter : Counted := { name := x, root, value := s!"L{q} {x} value", ver := s!"L{q} {x}",
                                   lower := "#lower", upper := "#upper", next := root }
        opened { base with writes, counted := some counter }
      | _ => none
    else none
  | none => none

/-- The steps of the separation certificate of the loop `q` whose header a chain
ends at, where there is one and it has a certificate [PAR-3]. -/
def separationSteps {σ : StateSetting} (sp : SourceStateParams σ) (f : SourceFn) (q : Option SPos) : List ProofUse :=
  ((q.bind (sp.separation f)).map (·.steps)).getD []

/-- The parts of one function's symbolic code. -/
structure FnCode (σ : StateSetting) where
  table : List (SPt × Into σ SPt) := []
  nexts : List (SPt × List (SPt × List (Act σ))) := []
  arrivals : List ((SourcePt × SourcePt) × List (Arrive σ)) := []
  joins : List (SourcePt × String) := []
  preds : List (SourcePt × List SourcePt) := []
  opened : List (SourcePt × List (String × String)) := []
  starts : List (SPt × List (Act σ) × CallInfo σ) := []
  objects : List (SPt × List (Act σ) × String) := []
  entryReads : List (String × List (ReadSite σ)) := []
  exits : List (ExitPoint σ) := []
  /-- What the source gives each header. -/
  headers : List (SPt × OpenHeader σ) := []
  /-- Whether the rounds allowed settle the headers' summaries. -/
  settled : Bool := true

/-- The phases the rows of the statement at `pos` may run in: those of any
statement; for a return, two for each expression of its result list
(`listStage?`); and for a test, one for each of its edges, for those that take
a row of their own (`leavePhase`). -/
def stmtPhases (f : SourceFn) (pos : SPos) : List Nat :=
  let listed := match (stmtAt f.body pos).map (·.stmt) with
    | some s => if s.prod == "return_stmt" then (s.kids.filter (·.prod == "expr")).length else 0
    | none => 0
  let edges := match (stmtAt f.body pos).map (·.stmt) with
    | some s => if s.prod == "for_stmt" || (testKind? s).isSome then max 2 (blocksOf s).length else 0
    | none => 0
  List.range 18 ++ (List.range (2 * listed)).map (20 + ·) ++ (List.range edges).map leavePhase

/-- The edges of every point of a function: those that end an activation,
and the rest. -/
def fnEdges {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) :
    List (SymEdge σ) × List (SymEdge σ) :=
  let pts : List SourcePt := (fnPositions f).flatMap fun pos =>
    (stmtPhases f pos).map fun phase => { fn := f.name, pos, phase }
  (pts.flatMap (symEdgesOf prm sp src f)).partition (·.exit.isSome)

/-- An edge with its chain: the points it adds, the last with the acts still
to make, and the loop whose header it passes with what it passes after. -/
abbrev EdgeChain (σ : StateSetting) :=
  SymEdge σ × List (SPt × Into σ SPt) × (SPt × List (Act σ)) × Option (SPos × List Passed)

/-- An edge's chain: its continuation point, its invariant points, and its
end. -/
def chainOf {σ : StateSetting} (f : SourceFn) (inv : SPos → Option LocalInvariant) (e : SymEdge σ) :
    EdgeChain σ :=
  let s := SPt.of e.src
  let (pts0, start) : List (SPt × Into σ SPt) × (SPt × List (Act σ)) :=
    match e.call with
    | some c =>
      let cp := e.callPoint
      let (leaves, after) := c.after.partition fun
        | .leave _ => !e.passed.isEmpty
        | _ => false
      ([(cp, .continuation s e.acts c.info after)], (cp, leaves))
    | none => ([], (s, e.acts))
  let (vs, last, hdr) := passChain f inv s s!"edge {e.k}" start e.passed 0 pts0
  (e, vs, last, hdr)

/-! ## Where walks meet before reaching the next row -/

namespace EdgeLayout

variable {σ : StateSetting}

/-- A read fixes the remaining positions, the scope exits before each,
and the exits at the end. Only leaves can be deferred past a read. -/
abbrev ReadPlan := SPos × List SPos × List (List String)

abbrev ReadKey := ReadPlan × SourcePt

/-- One occurrence of a read on an incoming edge. The split of acts
before and after the read has already been made by passChain. -/
structure Occurrence (σ : StateSetting) where
  source : SourcePt
  key : ReadKey
  point : SPt
  input : SPt × List (Act σ)
  inv : LocalInvariant
  site : String

def readSlot (slot : SPt × Into σ SPt) :
    Option (SPt × (SPt × List (Act σ)) × LocalInvariant × String) :=
  match slot.2 with
  | .invariant p acts i site => some (slot.1, (p, acts), i, site)
  | _ => none

def readPositions (inv : SPos → Option LocalInvariant) : List Passed → List SPos
  | [] | .header _ :: _ => []
  | .invariant pos :: rest =>
    match inv pos with
    | none => readPositions inv rest
    | some _ => pos :: readPositions inv rest

/-- A header changes the state, but its body reads make no further
choices. Keep them on the same machine transition. -/
def afterPositions (inv : SPos → Option LocalInvariant) (hdr : Option (SPos × List Passed)) :=
  readPositions inv ((hdr.map Prod.snd).getD [])

abbrev ReadSlot (σ : StateSetting) := SPt × (SPt × List (Act σ)) × LocalInvariant × String

def exits (acts : List (Act σ)) : List String :=
  acts.filterMap fun | .leave r => some r | _ => none

/-- The actions entering this read belong to its individual predecessor.
Only the continuation must agree for two edges to share the read. -/
def readPlans (last : List (Act σ)) : List SPos → List (ReadSlot σ) → List ReadPlan
  | [], _ => []
  | pos :: rest, slots =>
    let later := slots.tail
    (pos, rest, later.map (fun s => exits s.2.1.2) ++ [exits last]) :: readPlans last rest later

def occurrences (inv : SPos → Option LocalInvariant) (chain : EdgeChain σ) : List (Occurrence σ) :=
  let positions := readPositions inv chain.1.passed
  let reads := chain.2.1.filterMap readSlot
  (readPlans chain.2.2.1.2 positions reads).zipWith (fun pos (point, input, i, site) =>
    { source := chain.1.src, key := (pos, chain.1.dst), point, input, inv := i, site }) reads

/-- Only an earlier shared read can have a shared continuation. Until
then the acts belong to the particular incoming edge, even when two
edges leave the same machine statement. -/
def previousRead (reads : List (Occurrence σ)) (p : SPt) : Option SPt :=
  (reads.find? (·.point == p)).map fun r => ((reads.find? (·.key == r.key)).getD r).point

def output (reads : List (Occurrence σ)) (p : SPt) : SPt :=
  (previousRead reads p).getD p

def inputKey (reads : List (Occurrence σ)) (r : Occurrence σ) : Bool × SPt :=
  match previousRead reads r.input.1 with
  | some p => (true, p)
  | none => (false, r.point)

def representatives (reads group : List (Occurrence σ)) : List (Occurrence σ) :=
  let key := inputKey reads
  (group.map key).eraseDups.filterMap fun k => group.find? (fun r => key r == k)

def readInput (reads : List (Occurrence σ)) (r : Occurrence σ) : SPt × List (Act σ) :=
  (output reads r.input.1, r.input.2)

structure Stage (σ : StateSetting) where
  key : ReadKey
  points : List (SPt × Into σ SPt)
  choice : Option (String × List (Bool × SPt))

def stage (prm : RowParams) (src : Source) (f : SourceFn) (reads : List (Occurrence σ))
    (pos : ReadKey) : Option (Stage σ) := do
  let group := reads.filter (·.key == pos)
  let r ← group.head?
  let out := r.point
  let reps := representatives reads group
  let inputs := reps.map (readInput reads)
  match inputs with
  | [] => none
  | [(p, acts)] => return ⟨pos, [(out, .invariant p acts r.inv r.site)], none⟩
  | _ =>
    let fork ← forkOf prm src f (group.map (·.source))
    -- Two different predecessors supply at least two point keys. Keep
    -- the first for the read and the second for its incoming join.
    let second ← group[1]?
    let before := second.point
    -- A position can have different continuations. Name the actual join slot.
    let j := s!"I{before.phase :: before.pos}.{before.tag}"
    return ⟨pos, [(before, .join j fork inputs), (out, .invariant before [] r.inv r.site)],
      some (j, reps.map (inputKey reads))⟩

def events (reads : List (Occurrence σ)) (stages : List (Stage σ)) (edge : List (Occurrence σ)) :
    List EdgeEvent :=
  edge.flatMap fun r =>
    let choice : Option EdgeEvent := do
      let part ← stages.find? (fun (s : Stage σ) => s.key == r.key)
      let (j, inputs) ← part.choice
      let i ← inputs.findIdx? (· == inputKey reads r)
      return EdgeEvent.choose j i
    choice.toList ++ [.read r.key.1.1]

def readSites (stages : List (Stage σ)) (edge : List (Occurrence σ)) : List (ReadSite σ) :=
  edge.flatMap fun r => localReads ((stages.find? (·.key == r.key)).toList.flatMap (·.points))

def finish (reads : List (Occurrence σ)) (c : EdgeChain σ) : EdgeChain σ :=
  (c.1, c.2.1, (output reads c.2.2.1.1, c.2.2.1.2), c.2.2.2)

/-- The predecessor of the next row can be shared by a number of source
edges. Retain its first occurrence in source order. -/
def distinctChains (chains : List (EdgeChain σ)) : List (EdgeChain σ) :=
  let key := fun (c : EdgeChain σ) => (c.1.dst, c.2.2.1.1)
  (chains.map key).eraseDups.filterMap fun k => chains.find? (fun c => key c == k)

/-- The table uses only keys allocated by passChain. Calls retain their
continuations. Each shared read and its join occupy one slot each. -/
def assign (points : List (SPt × Into σ SPt)) (slot : SPt × Into σ SPt) : Option (SPt × Into σ SPt) :=
  match slot.2 with
  | .invariant .. => (points.lookup slot.1).map (slot.1, ·)
  | _ => some slot

def chainPoints (walks : List (EdgeChain σ)) (stages : List (Stage σ)) : List (SPt × Into σ SPt) :=
  let points := stages.flatMap (·.points)
  (walks.flatMap (·.2.1)).filterMap (assign points)

/-- A loop can receive several direct back edges. Coalesce only the
continuations that already went through the same local read. -/
def backInputs (reads : List (Occurrence σ)) :
    List SPt → List (SPt × List (Act σ)) → List (SPt × List (Act σ))
  | _, [] => []
  | seen, (p, acts) :: rest =>
    match previousRead reads p with
    | none => (p, acts) :: backInputs reads seen rest
    | some q =>
      if seen.contains q then backInputs reads seen rest
      else (q, acts) :: backInputs reads (q :: seen) rest

def nexts (reads : List (Occurrence σ)) (part : SPt × List (SPt × List (Act σ))) :
    SPt × List (SPt × List (Act σ)) :=
  (part.1, backInputs reads [] part.2)

end EdgeLayout

/-- Whether an edge enters the loop at `q` from its loop statement. -/
def entersOwn {σ : StateSetting} (e : SymEdge σ) (q : SPos) : Bool := e.src.pos == q && e.src.phase == 0

/-- A loop header with the points after it, its next-header inputs, its
information, its predecessors and what the source gives it. -/
abbrev HeaderPart (σ : StateSetting) :=
  List (SPt × Into σ SPt) × (SPt × List (SPt × List (Act σ))) ×
    (SPos × HeaderInfo × (SPt × List (Act σ))) × (SourcePt × List SourcePt) × (SPt × OpenHeader σ)

/-- The header of the loop at `q`, entered by its loop statement's phase-0
edge; the other edges that pass it are its next-header inputs. -/
def headerPartOf {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (settled : List (SPt × HeaderInfo)) (edges : List (SymEdge σ)) (chains : List (EdgeChain σ)) (q : SPos) :
    Option (HeaderPart σ) :=
  let inv := sp.localInvariant f
  match chains.find? (fun (e, _, _, hdr) => entersOwn e q && (hdr.map (·.1)) == some q) with
  | some (e, _, entering, some (_, rest)) => do
    let o ← headerOf prm sp src f q e.dst edges
    let H : SPt := { fn := f.name, pos := q, tag := "header" }
    let h := (settled.lookup H).getD (o.header fun _ _ _ => none)
    let (vs, last, _) := passChain f inv H "header" (H, []) rest 0 []
    let nextChains := chains.filter fun (e', _, _, hdr') => (hdr'.map (·.1)) == some q && !entersOwn e' q
    some ((H, (.header entering.1 entering.2 h : Into σ SPt)) :: vs ++
        [(SPt.of e.dst, (.step last.1 last.2 : Into σ SPt))],
      (H, nextChains.map fun (_, _, last', _) => last'), (q, h, entering),
      (e.dst, e.src :: nextChains.map fun (e', _, _, _) => e'.src), (H, o))
  | _ => none

/-- A machine point that is no header's: a step from its one input, or a
join. -/
def joinedOf {σ : StateSetting} (prm : RowParams) (src : Source) (f : SourceFn) (chains : List (EdgeChain σ))
    (q : SourcePt) :
    Option ((SPt × Into σ SPt) × (SourcePt × List SourcePt) × Option (SourcePt × String × List (SymEdge σ))) :=
  let ins := chains.filter fun (e, _, _, hdr) => e.dst == q && hdr.isNone
  match ins with
  | [] => none
  | [(e, _, last, _)] => some ((SPt.of q, (.step last.1 last.2 : Into σ SPt)), (q, [e.src]), none)
  | _ =>
    let j := s!"J{q.pos}.{q.phase}"
    match forkOf prm src f (ins.map fun (e, _, _, _) => e.src) with
    | some fk =>
      some ((SPt.of q, (.join j fk (ins.map fun (_, _, last, _) => last) : Into σ SPt)),
        (q, ins.map fun (e, _, _, _) => e.src), some (q, j, ins.map fun (e, _, _, _) => e))
    | none => none

/-- The machine points that are no header's and not the first. -/
def joinTargets {σ : StateSetting} (e0 : SourcePt) (chains : List (EdgeChain σ)) : List SourcePt :=
  (chains.filterMap fun (e, _, _, hdr) => if hdr.isNone && e.dst != e0 then some e.dst else none).eraseDups

/-- The symbolic code of one function: its points with how each state
arises, its headers' next-header inputs, how an arrival over each edge from a
point its runs reach sets the valuation, its join points, each machine
point's predecessors and the ends of its activations. `settled` gives a header
what the states add to what the source alone gives. -/
def buildFn {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (settled : List (SPt × HeaderInfo) := []) : FnCode σ :=
  match sp.entry f with
  | none => {}
  | some sig =>
    let inv := sp.localInvariant f
    let (e0, passed0) := entryWith f
    let (ending, all) := fnEdges prm sp src f
    let live := reachable e0 all
    let edges := all.filter fun e => live.contains e.src
    let walks := edges.map (chainOf f inv)
    let reads := walks.flatMap (EdgeLayout.occurrences inv)
    let stages := (reads.map (·.key)).eraseDups.filterMap (EdgeLayout.stage prm src f reads)
    let chains := walks.map (EdgeLayout.finish reads)
    let distinct := EdgeLayout.distinctChains chains
    let chainPts := EdgeLayout.chainPoints walks stages
    -- Loop headers.
    let loops := (walks.filterMap fun (_, _, _, hdr) => hdr.map (·.1)).eraseDups
    let headerParts := loops.filterMap (headerPartOf prm sp src f settled edges walks)
    let headerPts := headerParts.flatMap (·.1)
    -- The entry, with the invariant statements before its first point.
    let E : SPt := { fn := f.name, pos := [], tag := "entry" }
    let (entryVs, entryLast, _) := passChain f inv E "entry" (E, []) passed0 0 []
    let entryPts : List (SPt × Into σ SPt) :=
      (E, .entry sig) :: entryVs ++ [(SPt.of e0, .step entryLast.1 entryLast.2)]
    let joined := (joinTargets e0 walks).filterMap (joinedOf prm src f distinct)
    let joinOf := fun (e : SymEdge σ) (p : SPt) =>
      (joined.filterMap (·.2.2)).findSome? fun (q, j, _) =>
        if q == e.dst then
          let ins := distinct.filter fun c => c.1.dst == q && c.2.2.2.isNone
          (ins.findIdx? fun c => c.2.2.1.1 == p).map fun i => (j, i)
        else none
    let headers : List (SPos × (HeaderInfo × (SPt × List (Act σ))) × List (ReadSite σ)) :=
      headerParts.map fun (pts, _, (q, passed), _, _) => (q, passed, localReads pts)
    let arrives : List ((SourcePt × SourcePt) × Arrive σ) := chains.map fun (e, vs, last, hdr) =>
      let hr := hdr.bind fun (q, _) => headers.lookup q
      let edge := EdgeLayout.occurrences inv (e, vs, last, hdr)
      let final := joinOf e last.1
      let a : Arrive σ := { e.arrive final with
        reads := EdgeLayout.readSites stages edge
        events := EdgeLayout.events reads stages edge ++ (final.toList.map fun (j, i) => .choose j i) ++
          (EdgeLayout.afterPositions inv hdr).map EdgeEvent.read }
      ((e.src, e.dst), a.withHeader last (separationSteps sp f (hdr.map (·.1))) hr)
    let grouped := (arrives.map (·.1)).eraseDups.map fun key => (key, (arrives.filter (·.1 == key)).map (·.2))
    let exits := (ending.filter fun e => live.contains e.src).filterMap SymEdge.exitPoints
    { table := entryPts ++ chainPts ++ headerPts ++ joined.map (·.1) ++ exits.flatMap (·.1),
      nexts := headerParts.map fun part => EdgeLayout.nexts reads part.2.1,
      arrivals := grouped,
      joins := (joined.filterMap (·.2.2)).map fun (q, j, _) => (q, j),
      preds := headerParts.map (·.2.2.2.1) ++ joined.map (·.2.1),
      opened := edges.filterMap fun e => if e.opens.isEmpty then none else some (e.src, e.opens),
      starts := edges.filterMap fun e => e.start.map (SPt.of e.src, ·),
      objects := edges.filterMap fun e => e.object.map (SPt.of e.src, ·),
      entryReads := [(f.name, localReads entryVs)],
      exits := exits.map (·.2),
      headers := headerParts.map (·.2.2.2.2) }

/-- One pass over `rest`, placing each point whose inputs are placed by then,
or are not among the `known` points. `placed` holds the placed points last
first, and so does the list of those that wait. -/
def topoPass {σ : StateSetting} (known placed : List SPt) (rest : List (SPt × Into σ SPt)) :
    List SPt × List (SPt × Into σ SPt) :=
  rest.foldl (fun (acc : List SPt × List (SPt × Into σ SPt)) (qi : SPt × Into σ SPt) =>
    if qi.2.deps.all fun d => acc.1.contains d || !known.contains d then (qi.1 :: acc.1, acc.2)
    else (acc.1, qi :: acc.2)) (placed, [])

/-- Passes until none places a point, at most `n` of them. -/
def topoGo {σ : StateSetting} (known : List SPt) : Nat → List SPt → List (SPt × Into σ SPt) → List SPt
  | 0, placed, _ => placed.reverse
  | n + 1, placed, rest =>
    let next := topoPass known placed rest
    if next.2.length == rest.length then next.1.reverse
    else topoGo known n next.1 next.2.reverse

/-- The points in an order in which each follows the points its state is
computed from. Each pass places, in the table's order, every point whose
inputs are placed by then, so a chain in the table's order takes one pass. -/
def topo {σ : StateSetting} (table : List (SPt × Into σ SPt)) : List SPt :=
  topoGo (table.map (·.1)) (table.length + 1) [] table

instance {σ : StateSetting} : SymCode (SrcCode σ) SPt σ where
  into c q := ((c.table.find? (·.1 == q)).map (·.2)).getD (.step q [])
  order c := c.order
  nextInputs c q := (c.nexts.lookup q).getD []

namespace FnCode

variable {σ : StateSetting}

/-- The states of the function's points with these headers, under a
derivation that derives nothing. A join leaves out an input the state finds
contradictory, so the final states' joins may leave out more: these have each
target those have. -/
def statesWith (c : FnCode σ) (hs : List (SPt × HeaderInfo)) : List (SPt × State σ) :=
  let table := c.table.map fun (q, i) => (q, match i with
    | .header e acts h => .header e acts ((hs.lookup q).getD h)
    | i => i)
  let code : SrcCode σ := { table, nexts := c.nexts, order := topo table, arrivals := [] }
  Kernel.statesOf code fun _ _ => false

/-- The states a header takes its references from: the entering one, then its
next-header inputs. -/
def headerInputs (c : FnCode σ) (states : List (SPt × State σ)) (H : SPt) : List (State σ) :=
  let input := fun (x : SPt × List (Act σ)) => (states.lookup x.1).map (·.applyAll x.2)
  (match c.table.lookup H with
    | some (.header e acts _) => (input (e, acts)).toList
    | _ => []) ++ ((c.nexts.lookup H).getD []).filterMap input

/-- The locations of a reference value under the headers' present ones. -/
def locations (hs : List (SPt × HeaderInfo)) (st : State σ) (x : String) : List HeaderLoc :=
  st.locations (fun choice => hs.findSome? fun (_, h) => h.locOf choice) x

/-- One round: each header joins to its holders' locations those its inputs
give them [REF-1]. `gone` lists the holders that get no summary. -/
def joinRound (c : FnCode σ) (gone : List (SPt × String)) (hs : List (SPt × HeaderInfo)) : List (SPt × HeaderInfo) :=
  let states := c.statesWith hs
  hs.map fun (H, h) =>
    let inputs := c.headerInputs states H
    let holders := ((c.headers.lookup H).map (·.holders)).getD []
    (H, { h with summaries := (holders.filter fun r => !gone.contains (H, r)).filterMap fun r =>
      let ls := inputs.foldl (fun ls st =>
        ((st.rootVer r).toList.flatMap (locations hs st)).foldl joinLoc ls) ((h.summaries.lookup r).getD [])
      if ls.isEmpty then none else some (r, ls) })

/-- The rounds until none changes a header, and nothing where `n` do not
suffice. -/
def rounds (c : FnCode σ) (gone : List (SPt × String)) : Nat → List (SPt × HeaderInfo) →
    Option (List (SPt × HeaderInfo))
  | 0, _ => none
  | n + 1, hs =>
    let next := c.joinRound gone hs
    if next.map (·.2.summaries) == hs.map (·.2.summaries) then some hs else c.rounds gone n next

/-- The holders with no place for the header to describe: some input gives the
reference no known place, or a place below a root that is not live at the
loop, where REF-1 makes it invalid. A use before the loop's next rebinding is
then not formed. -/
def undescribed (c : FnCode σ) (hs : List (SPt × HeaderInfo)) : List (SPt × String) :=
  let states := c.statesWith hs
  hs.flatMap fun (H, h) =>
    let inputs := c.headerInputs states H
    h.summaries.filterMap fun (r, ls) =>
      if inputs.all (fun st => (st.rootVer r).any st.placesKnown) &&
          inputs.head?.any (fun st => ls.all fun l => (st.rootVer l.root).isSome) then none
      else some (H, r)

/-- The headers with their settled summaries and the places their loops
change, or nothing where the rounds do not suffice. Where no header reads the
states (`OpenHeader.readsStates`) the source alone gives them.

A round that changes something adds a location of one holder below one root,
makes it a known prefix, shortens the prefix or marks that a length may lie
below it (`HeaderLoc.lengths`), and none is taken back. With
`k` holders of all headers and `s` steps written in the function and its
roots, a static shape comes from at most one written step after another
without passing the same holder and root twice, so it has at most
`s * (k * s + 1)` steps, and `k * s * (s * (k * s + 1) + 3) + 1` rounds
suffice, the last changing nothing. Holders without a description leave, at
least one each time, and the others begin again. -/
def settle (c : FnCode σ) (s : Nat) : Option (List (SPt × HeaderInfo)) :=
  let start := c.headers.map fun (H, o) => (H, o.header fun _ _ _ => none)
  let k := (c.headers.map (·.2.holders.length)).sum
  if !c.headers.any (·.2.readsStates) then some start
  else
    let enough := k * s * (s * (k * s + 1) + 3) + 1
    let rec go : Nat → List (SPt × String) → Option (List (SPt × HeaderInfo))
      | 0, _ => none
      | n + 1, gone => do
        let hs ← c.rounds gone enough start
        match c.undescribed hs with
        | [] => return hs
        | more => go n (gone ++ more)
    (go (k + 1) []).map fun hs =>
      let states := c.statesWith hs
      let resolve := fun (x : SPt × List (Act σ)) (ref : String) (row : RowRegion) => do
        let st ← (states.lookup x.1).map (·.applyAll x.2)
        guard (st.placesKnown (st.canon ref))
        (locations hs st (st.canon ref)).mapM (·.changed row)
      hs.map fun (H, h) => (H, match c.headers.lookup H with
        | some o => { o.header resolve with summaries := h.summaries }
        | none => h)

end FnCode

/-- The number of a function's tokens and parameters, which bounds the steps
and roots it writes. -/
def stepBound (f : SourceFn) : Nat :=
  (f.body.map (·.tokens.length)).sum + f.params.length + f.refParams.length + 1

/-- The symbolic code of one function with its headers settled, for `steps`
written steps. -/
def settledFn {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (steps : Nat)
    (f : SourceFn) : FnCode σ :=
  let c := buildFn prm sp src f
  if !c.headers.any (·.2.readsStates) then c
  else
    match c.settle steps with
    | some hs => buildFn prm sp src f hs
    | none => { c with settled := false }

/-- What `sp` declares of each function of a source, read when it is first
asked. -/
def SourceStateParams.declaredTable {σ : StateSetting} (sp : SourceStateParams σ) (fns : List SourceFn) :
    List (String × Thunk (Option (DeclaredFn σ))) :=
  fns.map fun f => (f.name, Thunk.mk fun _ => sp.declared f.name)

/-- `sp.declared` with the names of `fns` looked up in their table. -/
def SourceStateParams.declaredBy {σ : StateSetting} (sp : SourceStateParams σ)
    (table : List (String × Thunk (Option (DeclaredFn σ)))) (n : String) : Option (DeclaredFn σ) :=
  match table.lookup n with
  | some d => d.get
  | none => sp.declared n

theorem SourceStateParams.declaredBy_table {σ : StateSetting} (sp : SourceStateParams σ) (fns : List SourceFn) :
    sp.declaredBy (sp.declaredTable fns) = sp.declared := by
  funext n
  induction fns with
  | nil => rfl
  | cons f rest ih =>
    unfold declaredBy declaredTable at ih ⊢
    rw [List.map_cons, List.lookup_cons]
    by_cases h : n = f.name
    · subst h
      simp only [beq_self_eq_true]
      rfl
    · simp only [beq_eq_false_iff_ne.mpr h]
      exact ih

/-- `settledFn` for compiled code: each edge that returns asks what its function
declares, and the source's declaration is read for that once, not once an
edge. -/
def settledFnTable {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (steps : Nat)
    (f : SourceFn) : FnCode σ :=
  let table := sp.declaredTable src.fns
  let sp := { sp with declared := sp.declaredBy table }
  let c := buildFn prm sp src f
  if !c.headers.any (·.2.readsStates) then c
  else
    match c.settle steps with
    | some hs => buildFn prm sp src f hs
    | none => { c with settled := false }

@[csimp] theorem settledFn_eq_table : @settledFn = @settledFnTable := by
  funext σ prm sp src steps f
  unfold settledFnTable
  simp only [SourceStateParams.declaredBy_table]
  rfl

/-- The symbolic code of a source, under the rows' parameters and what the
parts that type and judge it give. `steps` bounds the steps each function
writes. -/
def srcCode {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source)
    (steps : SourceFn → Nat := stepBound) : SrcCode σ :=
  let parts := src.fns.map fun f => settledFn prm sp src (steps f) f
  let table := parts.flatMap (·.table)
  { table, nexts := parts.flatMap (·.nexts), order := topo table, arrivals := parts.flatMap (·.arrivals),
    joins := parts.flatMap (·.joins), predecessors := parts.flatMap (·.preds),
    opened := parts.flatMap (·.opened),
    starts := parts.flatMap (·.starts), objects := parts.flatMap (·.objects),
    entryReads := parts.flatMap (·.entryReads), exits := parts.flatMap (·.exits)
    unsettled := (src.fns.zip parts).filterMap fun (f, c) => if c.settled then none else some f.name }

/-- What fails of the formation of a symbolic code
(`CodeFormed`) and of the states it computes, with the number of points
decided: the order lists each point once, after the points its state is
computed from, including entries and the targets of all listed points' edges
(`SymCode.orderedOn` over the table's points); the transfer into each point
is formed in the states before it (`Into.formedIn`: each act in the state
the acts before it leave, each join's inputs, each header with its
next-header inputs, each call); each point's state is well formed; and the
acts before each start, which no edge into a point has, use no reference they
could have ended and are acts an edge has (`State.temporariesKept`), as
`unformedCalls` asks. `lookup` gives each point's state, as `statesOf` computes it. -/
def SrcCode.premiseProblems {σ : StateSetting} (c : SrcCode σ) (derives : State σ → Obligation → Bool)
    (lookup : SPt → Option (State σ)) : List String × Nat :=
  let here := fun (q : SPt) => s!"{q.fn} at {q.pos}, phase {q.phase}{if q.tag.isEmpty then "" else ", " ++ q.tag}"
  let order := if SymCode.orderedOn c (c.table.map (·.1)) then [] else ["the symbolic code's order is not ordered"]
  let each := c.order.flatMap fun q =>
    let formed := if SymCode.formedAt c derives lookup q then []
      else [s!"{here q}: the transfer into it is not formed in the states before it"]
    let wf := match lookup q with
      | some st => if st.WellFormed then [] else [s!"{here q}: its state is not well formed"]
      | none => []
    formed ++ wf
  let started := c.starts.filterMap fun (p, before, _) =>
    if (lookup p).all (·.temporariesKept [] before) then none
    else some s!"{here p}: the acts before the call it starts are not those an edge may have"
  (order ++ each ++ started, c.order.length)

end Kernel
