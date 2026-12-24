import Whitefoot.StateSourceEdges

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
(`Arrive`). It gives the join input, the call's result, each run of elements
it forms and each other value of
its own with the root whose place then holds it, marking where a header's
values begin.
-/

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

/-- The machine point of the symbolic code at a point of the rows. -/
def SPt.of (pt : SourcePt) : SPt := { fn := pt.fn, pos := pt.pos, phase := pt.phase }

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
before it with the acts that reach it, and the relations read. The machine
passes an invariant statement or a loop's header without stopping, so the
reads are made in the state at the end of the edge that reaches it. -/
structure ReadSite (σ : StateSetting) where
  input : SPt × List (Act σ)
  clauses : List Stated

/-- The local invariants among a chain's points, each read in the state
before it. -/
def localReads {σ : StateSetting} (pts : List (SPt × Into σ SPt)) : List (ReadSite σ) :=
  pts.filterMap fun (_, into) =>
    match into with
    | .invariant p acts inv _ => some { input := (p, acts), clauses := [.rel inv.rel] }
    | _ => none

/-- A header supplies a version for each written root and, in a counted
loop, the binder. Each value is paired with the root that holds it. -/
def HeaderInfo.owns (h : HeaderInfo) : List (String × String) :=
  (h.writes.map (·.1)).eraseDups.map (fun r => (h.name ++ " " ++ r, r)) ++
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
    | .formRange name .. => some { name, input := (p, acts) }
    | _ => none

/-- An arrival records its source, the edge it takes among its source's
(`choice`: which way a conditional went, which arm a `match` took), the join
input and the result the callee returns. `owns` pairs each other value the
edge makes with the root that holds it, but for what its call wrote
(`writes`) and the runs it forms (`formed`), whose contents the state's own
operands give. These include object handles, starting calls' results at their
joins, atomic statements' states, header versions and counted binders. `reads`
covers local invariants up to the header and the header's own batch. `afterHeader` covers
the local invariants that follow it. -/
structure Arrive (σ : StateSetting) where
  src : SourcePt
  choice : Option Nat
  join : Option (String × Nat) := none
  result : Option String := none
  owns : List (String × String) := []
  /-- The number of entries in `owns` preceding the header's values.
  With no header all entries are set before `reads`. -/
  headerStart : Option Nat := none
  /-- Each write of the edge's call [CALL-6]: the name its versions take and
  the reference value the callee writes through, whose paths give the roots
  written. -/
  writes : List (String × String) := []
  /-- The references to runs the edge forms [REF-4]. -/
  formed : List (RunFormed σ) := []
  /-- The point after the edge's call, before anything else the edge passes.
  Its state has each reference value `writes` names. -/
  called : Option SPt := none
  reads : List (ReadSite σ) := []
  afterHeader : List (ReadSite σ) := []

/-- The arrival with the header it passes: the header's relations read in
the state at the end of the incoming edge, before the header's own values
change, and the local invariants after the header. A counted loop's
invariants read its binder there as the incoming edge leaves it. -/
def Arrive.withHeader {σ : StateSetting} (a : Arrive σ) (last : SPt × List (Act σ)) :
    Option (HeaderInfo × List (ReadSite σ)) → Arrive σ
  | none => a
  | some (h, rest) =>
    { a with
      owns := a.owns ++ h.owns
      headerStart := some a.owns.length
      reads := a.reads ++ [{ input := last, clauses := h.stated }]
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
    called := e.call.map fun _ => e.callPoint }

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

/-- The symbolic code of one source: how each point's state arises, each
header's next-header inputs, the points in an order in which each comes after
those its state is computed from, how each arrival sets its activation's
valuation by the edge's source and target, each join point with its join's
name, and each machine point's predecessors, a join's in its inputs' order. -/
structure SrcCode (σ : StateSetting) where
  table : List (SPt × Into σ SPt)
  nexts : List (SPt × List (SPt × List (Act σ)))
  order : List SPt
  arrivals : List ((SourcePt × SourcePt) × List (Arrive σ))
  joins : List (SourcePt × String) := []
  predecessors : List (SourcePt × List SourcePt) := []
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

/-- How arrivals over the edges from one point to another set the
valuation. -/
def SrcCode.arrive {σ : StateSetting} (c : SrcCode σ) (src dst : SourcePt) : List (Arrive σ) :=
  (c.arrivals.lookup (src, dst)).getD []

/-- The name of the join at a machine point, where its state is a join. -/
def SrcCode.joinOf {σ : StateSetting} (c : SrcCode σ) (p : SourcePt) : Option String :=
  c.joins.lookup p

/-- A machine point's predecessors: the sources of the edges that reach it,
a join's in its inputs' order. -/
def SrcCode.preds {σ : StateSetting} (c : SrcCode σ) (p : SourcePt) : List SourcePt :=
  (c.predecessors.lookup p).getD []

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
        if (testKind? s).isSome then testPhase prm src (scopeAt f pos) s else 0
      | none => 0
    some { fn := f.name, pos, phase }

/-- Each pass that extends the set reaches a new edge destination. -/
private def reachableVia (e0 : SourcePt) (edges : List (SourcePt × SourcePt)) : List SourcePt :=
  let rec go : Nat → List SourcePt → List SourcePt
    | 0, seen => seen
    | n + 1, seen =>
      let more := ((edges.filter fun e => seen.contains e.1 && !seen.contains e.2).map (·.2)).eraseDups
      if more.isEmpty then seen else go n (seen ++ more)
  go (edges.length + 1) [e0]

/-- The machine points reachable from the function's first point. -/
def reachable {σ : StateSetting} (e0 : SourcePt) (edges : List (SymEdge σ)) : List SourcePt :=
  reachableVia e0 (edges.map fun e => (e.src, e.dst))

/-- The edges of the loop's body and its counted update, and the points from
which they reach the loop's next header: the points that follow the edges
backwards from the header's first point. Staying inside this loop excludes
paths that leave it and can only enter it again on a later iteration of an
outer loop [STATE-5]. -/
private def headerReach {σ : StateSetting} (q : SPos) (head : SourcePt) (edges : List (SymEdge σ)) :
    List (SymEdge σ) × List SourcePt :=
  let body := edges.filter fun e =>
    inBlock (q ++ [0]) e.src.pos || (e.src.pos == q && e.src.phase == 3)
  (body, reachableVia head (body.map fun e => (e.dst, e.src)))

/-- Where the place `p`, written at `pos`, lies, with a subscript standing for
any value and every field and payload step kept [STATE-5]: the place itself,
or one below the place the reference it steps through refers to [REF-1]. It is
nothing where the code does not know that place. -/
private def writtenPlace (f : SourceFn) (pos : SPos) (p : Tree) : Option (String × SPath) :=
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
private def stmtWrites (prm : RowParams) (src : Source) (f : SourceFn) (pos : SPos) : List (Option (String × SPath)) :=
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

-- spec STATE-5 3d121cdac1098a25
/-- The writes of the assignments and exchanges in the block that are on a path
to the loop's next header. A step that returns or leaves the loop, and reaches no
next-header input, writes nothing for the header [STATE-5]. A statement the
symbolic code has no edge for, such as one inside a `match` that has an arm
it gives no edge, has no path to follow, so it is taken to write at the
header. A call with no edge is one `missingCalls` reports. -/
private def writesIn {σ : StateSetting} (prm : RowParams) (src : Source) (f : SourceFn) (q : SPos) (head : SourcePt)
    (edges : List (SymEdge σ)) : List (Option (String × SPath)) :=
  let depth := (f.body.map (·.tokens.length)).sum + 1
  let (body, back) := headerReach q head edges
  match blockAt f.body (q ++ [0]) with
  | none => []
  | some ss =>
    (positionsIn depth ss (q ++ [0])).filter (fun pos =>
      body.any (fun e => e.src.pos == pos && back.contains e.dst) ||
        !edges.any fun e => e.src.pos == pos) |>.flatMap (stmtWrites prm src f)

/-- The places calls change on paths reaching the next header [STATE-3,
STATE-5]. Follow the reachable body's edges backwards from the header,
including the counted update. -/
private def continuingCallChanges {σ : StateSetting} (f : SourceFn) (q : SPos) (head : SourcePt)
    (edges : List (SymEdge σ)) : List (Option (String × ChangedPlace)) :=
  let (body, back) := headerReach q head edges
  (body.filter fun e => back.contains e.dst).flatMap fun e =>
    (e.changes f).map fun place => place.map fun (root, c) =>
      (root, { c with path := c.path.map fun | .index _ => SStep.index "*" | step => step })

/-- The roots a write through a reference may reach, whichever it is: each
in scope at the loop but those that hold references, whose bindings only an
assignment to them changes [REF-1]. -/
private def referentRoots {σ : StateSetting} (sp : SourceStateParams σ) (f : SourceFn) (q : SPos) : List String :=
  ((scopeAt f q).filterMap fun (x, r) =>
    let named := Tree.node "expr" [.node "atom" [.node "place" [.node "pbase" [wordLeaf x]]]]
    if ((sp.exprTy f q named).bind σ.referent).isSome then none else some r) ++
    (staticRefs f q).map (·.2)

/-- A header lists the places assignments, exchanges and calls change on a path to a
next-header input, restricted to roots in scope at the loop. A write whose
place the code does not know may be to any of `referentRoots`. A counted
binder starts at the lower capture and takes the update's sum on each
next-header input [STATE-5]. It gives no summary for a reference variable the
loop rebinds, so the header's state has no path for that variable [REF-1]. -/
def headerOf {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (q : SPos)
    (head : SourcePt) (edges : List (SymEdge σ)) : Option HeaderInfo :=
  match stmtAt f.body q with
  | some s0 =>
    let s := s0.stmt
    let inScope := fun (r : String) => (scopeAt f q).any (·.2 == r) || (staticRefs f q).any (·.2 == r)
    let sets : List (Option (String × ChangedPlace)) :=
      (writesIn prm src f q head edges).map (·.map fun (root, path) => (root, { path }))
    let places := sets ++ continuingCallChanges f q head edges
    let anywhere : List (String × ChangedPlace) :=
      if places.contains none then (referentRoots sp f q).map (·, { path := [] }) else []
    let writes := (places.filterMap id ++ anywhere).eraseDups
    let base : HeaderInfo :=
      { name := s!"L{q}", writes := writes.filter (inScope ·.1),
        invariants := sp.headerInvariants f q }
    if s.prod == "loop_stmt" then some base
    else if s.prod == "for_stmt" then
      match bindsIn s 0 with
      | [x] =>
        let root := binderName x (q ++ [0])
        some { base with counted := some { name := x, root, value := s!"L{q} {x} value", ver := s!"L{q} {x}",
                                           lower := "%lower", upper := "%upper", next := root } }
      | _ => none
    else none
  | none => none

/-- The parts of one function's symbolic code. -/
structure FnCode (σ : StateSetting) where
  table : List (SPt × Into σ SPt) := []
  nexts : List (SPt × List (SPt × List (Act σ))) := []
  arrivals : List ((SourcePt × SourcePt) × List (Arrive σ)) := []
  joins : List (SourcePt × String) := []
  preds : List (SourcePt × List SourcePt) := []
  starts : List (SPt × List (Act σ) × CallInfo σ) := []
  objects : List (SPt × List (Act σ) × String) := []
  entryReads : List (String × List (ReadSite σ)) := []
  exits : List (ExitPoint σ) := []

/-- The phases the rows of the statement at `pos` may run in: those of any
statement, and, for a return, two for each expression of its result list
(`listStage?`). -/
def stmtPhases (f : SourceFn) (pos : SPos) : List Nat :=
  let listed := match (stmtAt f.body pos).map (·.stmt) with
    | some s => if s.prod == "return_stmt" then (s.kids.filter (·.prod == "expr")).length else 0
    | none => 0
  List.range 18 ++ (List.range (2 * listed)).map (20 + ·)

/-- The symbolic code of one function: its points with how each state
arises, its headers' next-header inputs, how an arrival over each edge from a
point its runs reach sets the valuation, its join points, each machine
point's predecessors and the ends of its activations. -/
def buildFn {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) :
    FnCode σ :=
  match sp.entry f with
  | none => {}
  | some sig =>
    let inv := sp.localInvariant f
    let (e0, passed0) := entryWith f
    let pts : List SourcePt := (fnPositions f).flatMap fun pos =>
      (stmtPhases f pos).map fun phase => { fn := f.name, pos, phase }
    let (ending, all) := (pts.flatMap (symEdgesOf prm sp src f)).partition (·.exit.isSome)
    let live := reachable e0 all
    let edges := all.filter fun e => live.contains e.src
    -- Each edge's chain: its continuation point, its invariant points, and
    -- its end.
    let chains : List (SymEdge σ × List (SPt × Into σ SPt) × (SPt × List (Act σ)) × Option (SPos × List Passed)) :=
      edges.map fun e =>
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
    let chainPts := chains.flatMap fun (_, vs, _, _) => vs
    -- Loop headers, each entered by its loop statement's phase-0 edge; the
    -- other edges that pass it are its next-header inputs.
    let entersOwn := fun (e : SymEdge σ) (q : SPos) => e.src.pos == q && e.src.phase == 0
    let loops := (chains.filterMap fun (_, _, _, hdr) => hdr.map (·.1)).eraseDups
    let headerParts : List (List (SPt × Into σ SPt) × (SPt × List (SPt × List (Act σ))) × (SPos × HeaderInfo) ×
        (SourcePt × List SourcePt)) :=
      loops.filterMap fun q =>
        match chains.find? (fun (e, _, _, hdr) => entersOwn e q && (hdr.map (·.1)) == some q) with
        | some (e, _, entering, some (_, rest)) => do
          let h ← headerOf prm sp src f q e.dst edges
          let H : SPt := { fn := f.name, pos := q, tag := "header" }
          let (vs, last, _) := passChain f inv H "header" (H, []) rest 0 []
          let nextChains := chains.filter fun (e', _, _, hdr') => (hdr'.map (·.1)) == some q && !entersOwn e' q
          some ((H, (.header entering.1 entering.2 h : Into σ SPt)) :: vs ++
              [(SPt.of e.dst, (.step last.1 last.2 : Into σ SPt))],
            (H, nextChains.map fun (_, _, last', _) => last'), (q, h),
            (e.dst, e.src :: nextChains.map fun (e', _, _, _) => e'.src))
        | _ => none
    let headerPts := headerParts.flatMap (·.1)
    -- The entry, with the invariant statements before its first point.
    let E : SPt := { fn := f.name, pos := [], tag := "entry" }
    let (entryVs, entryLast, _) := passChain f inv E "entry" (E, []) passed0 0 []
    let entryPts : List (SPt × Into σ SPt) :=
      (E, .entry sig) :: entryVs ++ [(SPt.of e0, .step entryLast.1 entryLast.2)]
    -- Every other machine point: a step from its one input, or a join.
    let targets := (chains.filterMap fun (e, _, _, hdr) =>
      if hdr.isNone && e.dst != e0 then some e.dst else none).eraseDups
    let joined : List ((SPt × Into σ SPt) × (SourcePt × List SourcePt) × Option (SourcePt × String × List (SymEdge σ))) :=
      targets.filterMap fun q =>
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
    let joinOf := fun (e : SymEdge σ) =>
      (joined.filterMap (·.2.2)).findSome? fun (q, j, es) =>
        if q == e.dst then (es.findIdx? fun e' => e'.src == e.src && e'.k == e.k).map fun i => (j, i) else none
    let headers : List (SPos × HeaderInfo × List (ReadSite σ)) :=
      headerParts.map fun (pts, _, (q, h), _) => (q, h, localReads pts)
    let arrives : List ((SourcePt × SourcePt) × Arrive σ) := chains.map fun (e, vs, last, hdr) =>
      let hr := hdr.bind fun (q, _) => headers.lookup q
      let a : Arrive σ := { e.arrive (joinOf e) with reads := localReads vs }
      ((e.src, e.dst), a.withHeader last hr)
    let grouped := (arrives.map (·.1)).eraseDups.map fun key => (key, (arrives.filter (·.1 == key)).map (·.2))
    let exits := (ending.filter fun e => live.contains e.src).filterMap SymEdge.exitPoints
    { table := entryPts ++ chainPts ++ headerPts ++ joined.map (·.1) ++ exits.flatMap (·.1),
      nexts := headerParts.map (·.2.1),
      arrivals := grouped,
      joins := (joined.filterMap (·.2.2)).map fun (q, j, _) => (q, j),
      preds := headerParts.map (·.2.2.2) ++ joined.map (·.2.1),
      starts := edges.filterMap fun e => e.start.map (SPt.of e.src, ·),
      objects := edges.filterMap fun e => e.object.map (SPt.of e.src, ·),
      entryReads := [(f.name, localReads entryVs)],
      exits := exits.map (·.2) }

/-- The points in an order in which each follows the points its state is
computed from. Each pass places, in the table's order, every point whose
inputs are placed by then, so a chain in the table's order takes one pass. -/
def topo {σ : StateSetting} (table : List (SPt × Into σ SPt)) : List SPt :=
  let known := table.map (·.1)
  let pass := fun (placed : List SPt) (rest : List (SPt × Into σ SPt)) =>
    rest.foldl (fun (acc : List SPt × List (SPt × Into σ SPt)) (qi : SPt × Into σ SPt) =>
      if qi.2.deps.all fun d => acc.1.contains d || !known.contains d then (qi.1 :: acc.1, acc.2)
      else (acc.1, qi :: acc.2)) (placed, [])
  -- `placed` holds the placed points last first.
  let rec go : Nat → List SPt → List (SPt × Into σ SPt) → List SPt
    | 0, placed, _ => placed.reverse
    | n + 1, placed, rest =>
      let (placed', wait) := pass placed rest
      if wait.length == rest.length then placed'.reverse
      else go n placed' wait.reverse
  go (table.length + 1) [] table

/-- The symbolic code of a source, under the rows' parameters and what the
parts that type and judge it give. -/
def srcCode {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) : SrcCode σ :=
  let parts := src.fns.map (buildFn prm sp src)
  let table := parts.flatMap (·.table)
  { table, nexts := parts.flatMap (·.nexts), order := topo table, arrivals := parts.flatMap (·.arrivals),
    joins := parts.flatMap (·.joins), predecessors := parts.flatMap (·.preds),
    starts := parts.flatMap (·.starts), objects := parts.flatMap (·.objects),
    entryReads := parts.flatMap (·.entryReads), exits := parts.flatMap (·.exits) }

instance {σ : StateSetting} : SymCode (SrcCode σ) SPt σ where
  into c q := ((c.table.find? (·.1 == q)).map (·.2)).getD (.step q [])
  order c := c.order
  nextInputs c q := (c.nexts.lookup q).getD []
  formed _ _ := none

/-- What fails of the premises `StepStaysCovered` takes of a symbolic code
(`CodeFormed`) and of the states it computes, with the number of points
decided: the order lists each point once, after the points its state is
computed from, including entries and the targets of all listed points' edges
(`SymCode.orderedOn` over the table's points); the transfer into each point
is formed in the states before it (`Into.formedIn`: each act in the state
the acts before it leave, each join's inputs, each header with its
next-header inputs, each call); and each point's state is well formed.
`lookup` gives each point's state, as `statesOf` computes it. -/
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
  (order ++ each, c.order.length)

end Kernel
