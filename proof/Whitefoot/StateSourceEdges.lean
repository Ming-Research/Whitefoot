module

public import Whitefoot.StateSource

/-!
# The edges of a source's symbolic code

Each point of a source's code has the edges the construct table's row there
takes (`sourceRowWith`), each with the acts that make its steps in the
row's order, the call it makes, and the values of their own it makes with the
root that holds each, but for what the call writes. Production by production:

* a `let` binding a value, a declared call's result, an object a prelude
  function creates or shares, or a starting call, whose result its join
  point binds;
* a `let` of a result list, which binds each result as the call of a function of
  the source returns, or at phase 1, where a library or host function has
  returned them as one value;
* a `let` that propagates an outcome [ERR-3]: an edge that binds a success's
  payload, and one for a failure, which makes the value the function returns,
  from the point that has the operand's value;
* a `let` that takes a value apart, each field read and bound [OWN-13];
* a `let` whose initializer is a conditional or a `match`, with that form's
  edges, and each delivery to it from inside, which binds the initializer's
  name and goes on after it [GIVE-1];
* a `set` of a binding, of an element or through a reference, its value at
  phase 1 where the statement makes an object or calls a function that no
  operation of the rows is, or written as the call returns where it is an
  in-place update [OP-12];
* an expression statement; one that makes a handle or calls a library or host
  function keeps the result in a hidden slot and releases it on an edge of its
  own [STOR-3]. A call it starts goes on with the statement after
  it. These edges describe the starter, not a product of every strand's
  states;
* a `return` of one value or of a list, whose expressions have an edge each
  where one of them makes a handle or calls a function, with the join of the calls the
  activation started as whole statements (phase 14) and the consumption of each value it
  releases. Where the row ends the activation, its edge goes to no point of
  the machine and says which value the activation returns (`SymEdge.exit`);
* a conditional's two edges and a `match`'s one edge for each arm, only where
  every arm gives one, which establishes the payload binders of its arm. An
  edge that leaves a scope, or enters a block that runs no statement, goes on
  from a point of its own (`leavePhase`), so no two edges go to one point. An
  arm labelled by a const gives one where the const's value is known;
* a `let`, `set`, call, delivery, `return`, conditional or `match` that moves
  a part of a binding: an edge that ends the binding, then its own edges
  [WIN-3];
* an ordinary loop's entry, `break`, `continue` and an invariant statement;
* a counted loop's preheader, header and update;
* an atomic statement's begin, its block's end and the edge after it; and
  for a statement that leaves the block before its end, the edge that ends
  the block's bindings, the statement's completion, and the leaving
  statement's own edge.

A call of a declared function is a call [CALL-6] whichever way the rows
carry it out (`CallWay`): its arguments' acts, then the call's continuation, its
result what a table row gives or a value of its own. The state reads a library or
host function by its declaration alone, as it does a function of the source, and
what its definition does is no part of the symbolic code. A host call that ends
the execution has a continuation as any other: what follows it is judged, though
no execution arrives there [HOST-3]. An exchange is no call: it reads
both of its places and writes each the other's value [OP-11]
(`exchangeActs`). Every other form has no edge. After an
edge's other acts, each root that leaves scope on it leaves the state [STATE-3].
-/

@[expose] public section


namespace Kernel

/-- A call an edge makes: what the call is given, the acts that take its
result, and the operation that gives the result where the rows carry the call
out where it stands (`DeclaredCall.applies`). -/
structure SymCall (σ : StateSetting) where
  info : CallInfo σ
  after : List (Act σ)
  applies : Option String := none

/-- What an edge that ends its activation returns: the name of the returned
value, which the acts of the statement's edges made, and the variants it may
hold [REL-6]. -/
structure SymExit where
  value : String
  info : ExitInfo

/-- An edge of a row: from a point to the point it goes to, with what the
walk to it passes, its acts, the call it makes, and each value of its own it
makes but a call's result, with the root whose place holds that value once
the edge is taken. Its `k` numbers the edges of a point: which way a
conditional went, which arm a `match` took. -/
structure SymEdge (σ : StateSetting) where
  src : SourcePt
  k : Nat
  dst : SourcePt
  passed : List Passed
  acts : List (Act σ)
  call : Option (SymCall σ) := none
  owns : List (String × String) := []
  /-- The call the edge starts [WAIT-3]: the acts that evaluate its
  arguments, and what it is given. -/
  start : Option (List (Act σ) × CallInfo σ) := none
  /-- The object the edge makes [SHARE-1]: the acts that evaluate the argument
  of the prelude function that makes it, and the argument's value. -/
  object : Option (List (Act σ) × String) := none
  /-- Where the row ends the activation, what it returns. Such an edge goes to
  no point of the machine, and `dst` is its source. -/
  exit : Option SymExit := none

-- spec STATE-3 c439e6559372cdb0
/-- The edge from `pt` to where `q` goes, if anywhere: its acts or its call,
then each root that leaves scope on it leaving the state, those the edge
itself establishes, `established`, among them (`leavingRootsBy`). An edge that
leaves an atomic block before its end goes to the statement's completion, as
the rows' does (`throughCompletion`). -/
def mkEdge {σ : StateSetting} (f : SourceFn) (pt : SourcePt) (established : List String) (k : Nat) (q : Option Arrival) (acts : List (Act σ))
    (call : Option (SymCall σ)) (owns : List (String × String)) : List (SymEdge σ) :=
  (q.map (throughCompletion f.body pt.pos pt.phase)).toList.map fun ((pos, phase), passed) =>
    let dst : SourcePt := { fn := pt.fn, pos, phase }
    let leaves : List (Act σ) := (leavingRootsBy posInfo f pt.pos pt.phase pos phase established).map Act.leave
    match call with
    | some c =>
      ({ src := pt, k, dst, passed, acts, call := some { c with after := c.after ++ leaves }, owns } : SymEdge σ)
    | none => ({ src := pt, k, dst, passed, acts := acts ++ leaves, owns } : SymEdge σ)

/-- The place of a reference formed or read by this edge [REF-1].
For a bare reference, resolve the holder in the scope of the read. A reference
formed through another one, which an earlier act reads or forms, names a part
of what that one refers to, a subscript standing for any offset. -/
def targetOfActs {σ : StateSetting} (referent : String → Option ReferentPlace) (acts : List (Act σ))
    (ref : String) : Option ReferentPlace :=
  let places := acts.foldl (fun (known : List (String × ReferentPlace)) act =>
    match act with
    | .form name root path _ _ => (name, { root, path }) :: known
    | .formRange name _ root path _ _ _ => (name, { root, path, run := true, elements := true }) :: known
    | .read name holder [] => ((referent holder).map fun p => (name, p)).toList ++ known
    | .slice name _ above .. | .entries name _ above .. =>
      ((known.lookup above).map fun p => (name, { p with run := true, elements := true })).toList ++ known
    | .refPart name above path _ =>
      ((known.lookup above).map fun p =>
        (name, { p with
          path := p.path ++ path.map (fun | SStep.index _ => SStep.index "*" | step => step),
          elements := p.elements && path.isEmpty })).toList ++ known
    | _ => known) []
  places.lookup ref

/-- The places the call on an edge changes [STATE-3, STATE-5], its references
resolved at the edge's source, or nothing for one whose place the code
does not know, each with the reference value and the row it changes below
it. -/
def SymEdge.changes {σ : StateSetting} (e : SymEdge σ) (f : SourceFn) :
    List ((String × RowRegion) × Option (String × ChangedPlace)) :=
  e.call.toList.flatMap fun c =>
    (callChanges σ c.info).map fun (r, row) => ((r, row), do
      let place ← targetOfActs (referentPlaceAt f e.src.pos) e.acts r
      return (place.root, ← place.changed row))

-- spec CALL-6 0e3e423fa1cd6bb3
/-- What the call `e` of the function `caller` that `spawn` starts is given, with the acts that evaluate
its arguments, whose values `launch` names. Only the start makes those acts. A
binding statement's join uses the names they gave, in the state that arrives
at the join, with no second evaluation. A launch that moves a part evaluates
its arguments in the statement's second row, whose names are phase 0's
(`symEdgesOf`). Nothing is given where the callee is not declared or takes a
reference, which WAIT-3 does not let a started call do. -/
def startCall {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source)
    (caller : String) (rd : ActReads σ) (fuel : Nat) (e : Tree) (launch : String → String) (result site : String) :
    Option (List (Act σ) × CallInfo σ) := do
  let (callee, args) ← startedCall? prm src caller e
  let decl ← sp.declared callee
  let dc : DeclaredCall σ := { callee, decl, args, way := .body }
  let (acts, info) ← callInfoOf rd fuel dc launch result site
  guard info.refs.isEmpty
  return (acts, info)

-- spec STATE-3 18d539ec46601c5f
/-- Where an arm finds the payloads it binds: the path of the matched value
in a root of the state, with the acts that give the value that root and those
that take it away again. An own place is read where it stands, so that a
binder is the same value as a later read of its payload by that place. A
value no place holds, an operation's or a call's result, is held in a root of
its own meanwhile, OWN-13's owned temporary. A value reached through the
reference value `through` stays where it is, and each binder is a reference to
its payload, of the type `refTy` gives [OWN-13]; its root is known only where
the code knows the reference's referent, and elsewhere the reference's value
gives it. An element of a range step is an own place, though a reference the
source does not name reaches it, so its binders are values (`values`). -/
structure Matched (σ : StateSetting) where
  root : Option String
  path : SPath
  through : Option String := none
  values : Bool := false
  refTy : String → String → Option σ.Ty := fun _ _ => none
  hold : List (Act σ) := []
  drop : List (Act σ) := []

/-- The value `v`, which no place holds, held in the root `root` while an
arm reads its payloads. -/
def Matched.value {σ : StateSetting} (root v : String) : Matched σ :=
  { root := some root, path := [], hold := [.declare root root v s!"{v} held"], drop := [.leave root] }

/-- What an arm binds its payloads from, for a scrutinee that enters no
function, `v` naming the value `dispatchedExpr` reads: its place where it is
one or is a reference to one, else its value. -/
def matchedOf {σ : StateSetting} (rd : ActReads σ) (refOf : σ.Ty → Option σ.Ty) (fuel : Nat) (tmp v : String)
    (e : Tree) : Option (Matched σ) :=
  let byRef := (scrutineeThrough? e).isSome
  let place := fun (p : Tree) =>
    (placeActs rd v fuel p).bind fun (_, q) =>
      match q.root, q.through.or (if byRef then some v else none) with
      | some root, none => some { root := some root, path := q.path }
      | root, some ref => some
        { root, path := q.path, through := some ref, values := !byRef,
          refTy := fun variant field =>
            ((rd.exprTy (dispatchedExpr e)).bind (σ.payloadField · variant field)).bind fun (_, ty) => refOf ty }
      | none, none => none
  match (dispatchedExpr e).kids with
  | [.node "atom" [.leaf _, p]] => place p
  | [.node "atom" [p]] => if p.prod == "place" then place p else some (.value tmp v)
  | _ => some (.value tmp v)

/-- The act that gives an arm's binder its value `name`, for the payload
field `field` of `variant`: a read of the payload, or, through a reference,
the formation of a reference to it [OWN-13, REF-1], below that reference where
the code does not know its root. -/
def Matched.payload {σ : StateSetting} (m : Matched σ) (name variant field : String) : Option (Act σ) :=
  match m.through, m.root with
  | none, root => root.map fun r => .read name r (m.path ++ [.payload variant field])
  | some _, some root => (m.refTy variant field).map fun ty =>
      .form name root (m.path ++ [.payload variant field]) ty none
  | some ref, none =>
    if m.values then some (.readThrough name ref (m.path ++ [.payload variant field]))
    else (m.refTy variant field).map fun ty => .refPart name ref (m.path ++ [.payload variant field]) ty

/-- The acts that establish an arm's payload binders, `blk` its block: each
binder takes its payload from the matched value and gets a root [OWN-13]. The
payloads are all taken before the acts `after`, the consumption of a scrutinee
that is moved, and the roots are made after them, as the row does. -/
def bindPayloads {σ : StateSetting} (m : Matched σ) (nm : String → String) (blk : SPos) (arm : Tree)
    (after : List (Act σ)) : Option (List (Act σ)) :=
  match arm.kids, armBinders arm with
  | .leaf t :: _, b :: bs => do
    let takes ← (b :: bs).mapM fun (field, x) => do
      let take ← m.payload (nm s!"payload {x}") t.text field
      return (take, Act.declare x (binderName x blk) (nm s!"payload {x}") (nm s!"version {x}"))
    return m.hold ++ takes.map (·.1) ++ after ++ takes.map (·.2) ++ m.drop
  | _, _ => some after

/-- The names of the values a result list's expressions `es` have where each
has an edge of its own (`listEdges`), in order: a call's `result`, a handle's
`object`, any other `value`, named by the phase of the edge that makes it, the second of two where
the expression moves a part. -/
def listedValues {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (caller : String)
    (pos : SPos) (scope : List (String × String)) (es : List Tree) : List String :=
  es.zipIdx.map fun (e, i) =>
    let phase := if (partMove? scope (.node "return_stmt" [e])).isSome then 20 + 2 * i + 1 else if i = 0 then 0 else 20 + 2 * i
    let made := if (declaredCall? prm sp src caller e).isSome then "result"
      else if (objectOf prm src e).isSome then "object" else "value"
    s!"{pos}.{phase} {made}"

/-- The bindings an atomic statement at a position makes, one for each handle
it names, by source name and binding [SHARE-2]. -/
def atomicBindings (s : Tree) (pos : SPos) : List (String × String) :=
  (atomicTargets s).map fun t => (t.1, binderName t.1 (pos ++ [0]))

/-- The reads of an atomic statement's guard, in the scope of its block: it
names the statement's bindings, each a reference to a state that is a root of its own, and is typed
at the first position of the statement's block [SHARE-2, STATE-3]. -/
def guardReadsAt {σ : StateSetting} (sp : SourceStateParams σ) (f : SourceFn) (pos : SPos) (s : Tree)
    (rd : ActReads σ) : ActReads σ :=
  let bound := boundIn s 0 (pos ++ [0])
  { rd with
    names := bound ++ rd.names,
    referent := fun r => if bound.any (·.2 == r) then some (referentName r) else rd.referent r,
    place := fun r => if bound.any (·.2 == r) then some { root := referentName r } else rd.place r,
    exprTy := sp.exprTy f (pos ++ [0, 0]) }

/-- A bare dereference can also be walked under the guard reading. Its
base must still denote the same binding there [TYPE-6]. -/
def handleScope (outer inner : List (String × String)) (target : Tree) : Bool :=
  match target.kids with
  | [.node "pbase" [.leaf x], _] => outer.lookup x.text == inner.lookup x.text
  | _ => true

/-- The acts by which an atomic statement reads its handles, in the order
written [SHARE-2]. `nm` names a value by its tag, the first handle's as a
statement on one names it. -/
def handleReads {σ : StateSetting} (inner : List (String × String)) (rd : ActReads σ) (fuel : Nat) (nm : Nat → String → String) :
    List (Tree × Nat) → Option (List (Act σ))
  | [] => some []
  | (target, i) :: rest => do
    let (acts, q) ← placeActs rd (nm i "handle") fuel target
    if handleScope rd.names inner target then
      let read ← q.reading (σ := σ) (nm i "handle")
      return acts ++ read :: (← handleReads inner rd fuel nm rest)
    else none

/-- The acts by which it takes the state of each object it names as a root of
its own and binds a reference to it [STATE-3]. `handles` gives each handle's
place, its binding by source name and binding, and its number. -/
def stateBinds {σ : StateSetting} (sp : SourceStateParams σ) (rd : ActReads σ) (nm : Nat → String → String) :
    List ((Tree × String × String) × Nat) → Option (List (Act σ))
  | [] => some []
  | ((target, x, binder), i) :: rest => do
    let sty ← sp.stateOf (← rd.exprTy (.node "expr" [.node "atom" [target]]))
    let rty ← sp.refOf sty
    let state := referentName binder
    return [.atomic state (nm i "state") sty (nm i "atomic"), .form (nm i "reference") state [] rty none,
      .declare x binder (nm i "reference") (nm i "binding")] ++ (← stateBinds sp rd nm rest)

/-- A part move preceding a join keeps its temporary roots through the
join. Their last use is the argument walk at phase 16. -/
def heldAtTransfer {σ : StateSetting} (f : SourceFn) (pos : SPos) : List (Act σ) :=
  let held := ((stmtAt f.body pos).bind fun s => partMove? (scopeAt f pos) s.stmt).toList
  (held.flatMap fun m => m.names pos).map fun (_, r) => .leave r

/-- The roots the statements of a function introduce, each by its key: its
parameters, and at each position what the statement binds after it, inside
each of its blocks, and a counted loop's two captures. -/
def bindingRoots (f : SourceFn) : List String :=
  f.params ++ (fnPositions f).flatMap fun pos =>
    match stmtAt f.body pos with
    | some s =>
      (bindsAfter s).map (binderName · pos) ++
        ((List.range (blocksOf s).length).flatMap fun k => (bindsIn s k).map (binderName · (pos ++ [k]))) ++
        (if s.stmt.prod == "for_stmt" then countedCaptures pos else [])
    | none => []

/-- An installed root must be distinct from all lexical roots. -/
def constantRootFree (f : SourceFn) (k : String) : Bool :=
  decide (State.constRootName k ∉ bindingRoots f)

/-- The declarations a body's places may name, in installation order: those
known both to the machine and to the symbolic setting. Clause and certificate
names are resolved by the relation reader; only an executable place needs a
version for the operand walk. -/
def usedConstantNames (σ : StateSetting) (prm : RowParams) (src : Source) (f : SourceFn) : List String :=
  let used := (fnPositions f).flatMap fun pos => ((stmtAt f.body pos).map Tree.stmt).toList.flatMap fun t =>
    (ownNodes true ((t.tokens.length + 1) * 128) t).filterMap fun
      | .node "pbase" [.leaf x] => some x.text
      | _ => none
  (prm.installed src).filterMap fun (x, _) =>
    if used.contains x && (σ.constant x).isSome && constantRootFree f x then some x else none

/-- The root of each constant the body's places may name. -/
def constantRoots (σ : StateSetting) (prm : RowParams) (src : Source) (f : SourceFn) (x : String) : Option String :=
  if (usedConstantNames σ prm src f).contains x then some (State.constRootName x) else none

theorem constantRoots_some {σ : StateSetting} {prm : RowParams} {src : Source} {f : SourceFn} {x r : String}
    (h : constantRoots σ prm src f x = some r) :
    r = State.constRootName x ∧ (σ.constant x).isSome = true ∧ constantRootFree f x = true ∧
      (prm.constant src x).isSome = true := by
  unfold constantRoots at h
  split at h
  · next has =>
    cases h
    have mem := List.contains_iff_mem.1 has
    unfold usedConstantNames at mem
    dsimp only at mem
    obtain ⟨⟨y, v⟩, listed, is⟩ := List.mem_filterMap.1 mem
    dsimp only at is
    split at is
    · next all =>
      cases is
      simp only [Bool.and_eq_true] at all
      refine ⟨rfl, all.1.2, all.2, ?_⟩
      unfold RowParams.constant
      rw [Option.isSome_map, List.find?_isSome]
      exact ⟨_, listed, beq_self_eq_true _⟩
    · cases is
  · cases h

-- spec SHARE-2 68d11f1e3039559a
/-- The edges of the row of the statement `s` at a point, as `stmtRow` makes
its steps, its operands read by `rd`. -/
def stmtEdges {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (pt : SourcePt) (s : Tree) (rd : ActReads σ) (fuel : Nat) : List (SymEdge σ) :=
  let nm := fun (tag : String) => s!"{pt.pos}.{pt.phase} {tag}"
  let nm0 := fun (tag : String) => s!"{pt.pos}.0 {tag}"
  let next := followingWith f.body pt.pos
  let resume := next.map (stmtContinuation posInfo f pt.pos)
  let edge := mkEdge (σ := σ) f pt []
  let again : Option Arrival := some ((pt.pos, 1), [])
  let expr? := fun (n : Tree) => n.kids.find? (·.prod == "expr")
  -- A declared call to `q`, its result named at phase 0, with the acts
  -- that take its result.
  let callEdgeWith := fun (established : List String) (k : Nat) (q : Option Arrival) (dc : DeclaredCall σ)
      (after : List (Act σ)) =>
    match callInfoOf rd fuel dc nm (nm0 "result") (nm0 "call") with
    | some (acts, info) => mkEdge f pt established k q acts (some { info, after, applies := dc.applies }) []
    | none => []
  let callEdge := callEdgeWith []
  -- Edge `k` of a test goes on where the row that makes the test does
  -- (`testTarget`): the roots an edge leaves, leave on the row of its own.
  let taken := takenNames prm src f.name s pt.pos
  let onEdge := fun (established : List String) (k : Nat) =>
    testTarget posInfo f pt.pos pt.phase (established ++ if pt.phase == 1 then taken else []) s k
      (testEdge f.body pt.pos s next k)
  let branches := fun (acts : List (Act σ)) (c : String) =>
    edge 0 (onEdge [] 0) (acts ++ [.branch c true (nm "true")]) none [] ++
      edge 1 (onEdge [] 1) (acts ++ [.branch c false (nm "false")]) none []
  -- The pattern of a match's arm: the variant it names, `else`, or the
  -- integer it equals, a literal's or a const's. An arm that names a const
  -- whose value `prm` does not give has none, so the match has no edge.
  let armPattern : Tree → Option ArmPattern := fun a =>
    match a.kids with
    | .leaf t :: _ =>
      if t.shape == .upper then some (ArmPattern.variant t.text)
      else if t.text == "else" then some ArmPattern.other
      else if t.shape == .lower then
        match prm.constant src t.text with
        | some (.int bits signed z) => some (ArmPattern.literal (.lit bits signed z))
        | _ => none
      else
        match literalValue t with
        | .ok (.int bits signed z) => some (ArmPattern.literal (.lit bits signed z))
        | _ => none
    | _ => none
  -- What each arm's edge adds once the scrutinee's value `v` is in the
  -- state, with the roots it establishes: the arm's fact, then its payload
  -- binders. None where an arm has no pattern, or binds a payload of what
  -- has nothing to read it from: a match gives an edge for every arm or
  -- for none [STATE-2].
  let armSteps := fun (after : List (Act σ)) (v : String) (m : Option (Matched σ)) =>
    (((armsOf s).mapM armPattern).bind fun pats =>
      (armsOf s).zipIdx.mapM fun (a, k) =>
        let blk := pt.pos ++ [k]
        let fact : Act σ := .arm v pats k (nm s!"arm {k}")
        match m, armBinders a with
        | none, _ :: _ => none
        | none, [] => some (fact :: after, [])
        | some m, _ => (bindPayloads m (fun tag => nm s!"arm {k} {tag}") blk a after).map fun binds =>
          (fact :: binds, (boundIn s k blk).map (·.2))).getD []
  let held := binderName "%scrutinee" pt.pos
  let armEdges := fun (acts after : List (Act σ)) (v : String) (m : Option (Matched σ)) =>
    (armSteps after v m).zipIdx.flatMap fun ((steps, established), k) =>
      mkEdge f pt established k (onEdge established k) (acts ++ steps) none []
  -- Where a return goes on once its value is known, with what it does on
  -- the way: at phase 4 each binding in scope whose value the return releases
  -- is consumed [STOR-3].
  let returned : List (Arrival × List (Act σ)) :=
    (leavesVia prm f s pt (takenAt prm src f.name f.body s pt.pos pt.phase)).toList.map fun p =>
      (((pt.pos, p), []),
        if p == 4 then (releasedRoots prm pt (returnScope posInfo f s pt.pos pt.phase [])).map fun r =>
          .write r [] .consumed (nm s!"{r} released")
        else [])
  -- What a propagation does with the outcome `v` [ERR-3]: a success's
  -- payload, read while a root of its own holds the outcome, is bound; a
  -- failure is known to be one, and its payload makes the value of the
  -- function's own result type that the activation returns.
  let outcome := binderName "%outcome" pt.pos
  let outcomeArms := [ArmPattern.variant "Ok", ArmPattern.variant "Err"]
  let succeeded := fun (v : String) =>
    (bindsAfter s).flatMap fun x =>
      [Act.arm (σ := σ) v outcomeArms 0 (nm "success"), .declare outcome outcome v (nm "outcome"),
       .read (nm "payload") outcome [.payload "Ok" "value"], .declare x (binderName x pt.pos) (nm "payload") (nm "version"),
       .leave outcome]
  let resultTy : Option σ.Ty := (sp.declared f.name).map (·.resultTy)
  let failure : Option (σ.Ty × Nat) := do
    let ty ← resultTy
    let k ← indexIn "Err" (← σ.variants ty)
    return (ty, k)
  let failed := fun (v : String) =>
    Act.arm (σ := σ) v outcomeArms 1 (nm "failure") ::
      match failure with
      | some (ty, k) =>
        [.declare outcome outcome v (nm "failed outcome"), .read (nm "error") outcome [.payload "Err" "error"], .leave outcome,
          .construct (nm0 "failed") k [(.payload "Err" "error", nm "error")] ty]
      | none => []
  -- The value the statement's activation returns, by the name its first
  -- edge gives it at phase 0: a call's result or an object, an expression's
  -- value, a result list's values as one value, whose fields are the
  -- function's results, or the failure a propagation passes on.
  let exitValue : Option SymExit :=
    if s.prod == "return_stmt" then
      match s.kids.filter (·.prod == "expr") with
      | [e] =>
        let named := (declaredCall? prm sp src f.name e).isSome || (objectOf prm src e).isSome ||
          (tailArgs prm src f e).isSome
        let variant := match e.kids with
          | [.node "call" ck] =>
            match resolveCall prm src (.node "call" ck) with
            | .construction tag _ => some [tag]
            | _ => none
          | _ => none
        some { value := nm0 (if named then "result" else "value"), info := { mayHold := variant } }
      | _ => resultTy.map fun _ => { value := nm0 "values", info := { mayHold := none } }
    else if (propagated? s).isSome then failure.map fun (_, k) => { value := nm0 "failed", info := .propagated k }
    else none
  -- The edge that ends the activation: no root leaves scope on it, since a
  -- postcondition is read in the state it reaches [REL-3].
  let ending := fun (k : Nat) (acts : List (Act σ)) (call : Option (SymCall σ)) =>
    exitValue.toList.map fun x => ({ src := pt, k, dst := pt, passed := [], acts, call, exit := some x } : SymEdge σ)
  let returning := fun (k : Nat) (acts : List (Act σ)) =>
    if returned.isEmpty then ending k acts none
    else returned.flatMap fun (q, rest) => edge k (some q) (acts ++ rest) none []
  -- In-place operations can still owe return cleanup. A body call here
  -- transfers the activation and has only the logical exit [FN-10].
  let returningCall := fun (k : Nat) (dc : DeclaredCall σ) (after : List (Act σ)) =>
    if dc.endsRow || returned.isEmpty then
      match callInfoOf rd fuel dc nm (nm0 "result") (nm0 "call") with
      | some (acts, info) => ending k acts (some { info, after, applies := dc.applies })
      | none => []
    else returned.flatMap fun (q, rest) => callEdge k (some q) dc (after ++ rest)
  -- An object's creation or a further handle, a value of its own named
  -- `name`, which the root `holder` holds once the edge is taken.
  let objectEdge := fun (q : Option Arrival) (e : Tree) (name holder : String) (after : List (Act σ)) =>
    match objectOf prm src e with
    | some (_, [a]) =>
      match atomActs rd (nm "argument") fuel a, rd.exprTy e with
      | some (acts, v), some ty =>
        (edge 0 q (acts ++ [.own name ty] ++ after) none [(name, holder)]).map ({ · with object := some (acts, v) })
      | _, _ => []
    | _ => []
  -- The start of the call `e`, whose row evaluates its arguments. The
  -- caller learns nothing of the result here.
  let startEdge := fun (q : Option Arrival) (e : Tree) =>
    match startCall prm sp src f.name rd fuel e nm (nm "result") (nm "call") with
    | some (acts, info) => (edge 0 q acts none []).map ({ · with start := some (acts, info) })
    | none => []
  -- The bindings of a result list, each result read while a root of its own
  -- holds what the call returned, whose fields are the callee's results.
  let listed : Option (List (Act σ)) := do
    let call ← s.kids.find? (·.prod == "call")
    let results ← listResults prm sp src f.name (.node "expr" [call])
    let names := bindsAfter s
    guard (names.length == results.length)
    let list := binderName "%results" pt.pos
    let binds := (results.zip names).flatMap fun (r, x) =>
      [Act.read (σ := σ) (nm s!"result {x}") list [.field r],
       .declare x (binderName x pt.pos) (nm s!"result {x}") (nm s!"version {x}")]
    return Act.declare list list (nm0 "result") (nm "results") :: binds ++ [.leave list]
  -- The join site of the starting call a binding statement binds: the
  -- name, the starting calls joined there and the site's key [WAIT-3].
  let site : Option (String × List Tree × List Nat × Option Nat × List Tree) :=
    match spawnBinding? s, blockAt f.body pt.pos.dropLast with
    | some (x, ck), some ss =>
      let b := pt.pos.dropLast
      let key := siteKey ss (joinSiteOf f.body b ss (pt.pos.getLast?.getD 0) x)
      some (x, ck, joinsAt f.body b ss key, key, ss)
    | _, _ => none
  -- A call whose results the statement releases returns to the row that
  -- releases them, as every call of a library or host function does.
  let discarding : Tree → Option Arrival := fun c => (callOf prm src (.node "expr" [c])).bind fun (g, _) =>
    (prm.discarded pt g).bind fun _ => next.map fun _ => ((pt.pos, discardPhase), [])
  let alone : DeclaredCall σ → Tree → Option Arrival := fun dc c =>
    match dc.way with
    | .body => (discarding c).orElse fun _ => resume
    | .target _ => some ((pt.pos, 15), [])
    | .inPlace _ => next
  let form := (valueForm? s).getD s
  if leavePhase 0 ≤ pt.phase then edge 0 (testEdge f.body pt.pos s next (pt.phase - leavePhase 0)) [] none []
  else match (testKind? s).getD s.prod, pt.phase with
  -- The release that ends the activation returns the value [STOR-3].
  | _, 4 => ending 0 [] none
  | _, 5 =>
    -- The join point binds the starting call's result, a value of its own.
    match site with
    | some (x, ck, chain, _, _) =>
      let i := pt.pos.getLast?.getD 0
      let after : Arrival := match chain.dropWhile (· != i) with
        | _ :: j :: _ => ((pt.pos.dropLast ++ [j], 5), [])
        | _ => ((pt.pos, 6), [])
      let root := binderName x pt.pos
      match startCall prm sp src f.name rd fuel (.node "expr" [.node "call" ck]) nm0 (nm "result") (nm "call") with
      | some (_, info) =>
        let take : List (Act σ) := [.declare x root info.result (nm "version")]
        edge 0 (some after) [] (some { info, after := take }) [(info.result, root)]
      | none => []
    | none => []
  | _, 6 =>
    match site with
    | some (_, _, _, key, ss) => edge 0 (joinTarget f.body pt.pos.dropLast ss key) [] none []
    | none => []
  -- The calls the activation started are joined; its return goes on.
  | _, 9 | _, 14 | "return_stmt", 13 | "let_stmt", 13 => returning 0 []
  | _, 12 =>
    -- The atomic statement completes on the leaving edge, and the root of
    -- each state it names leaves scope [SHARE-2, SHARE-3].
    match (atomicAround f.body pt.pos).bind fun a => (stmtAt f.body a).map fun s => atomicBindings s.stmt a with
    | some (b :: bs) => edge 0 (some ((pt.pos, 13), [])) ((b :: bs).map fun b => .leave (referentName b.2)) none []
    | _ => []
  | "atomic_stmt", 7 =>
    -- The block's end completes the statement, and the root of
    -- each state it names leaves scope [SHARE-2].
    match atomicBindings s pt.pos with
    | b :: bs => edge 0 (some ((pt.pos, 8), [])) ((b :: bs).map fun b => .leave (referentName b.2)) none []
    | [] => []
  | "atomic_stmt", 8 => edge 0 next [] none []
  | "let_stmt", 0 =>
    let apart : Option (List (SymEdge σ)) :=
      match formOf s, s.kids.find? (·.prod == "place") with
      | some (_, "destructure"), some p => some <|
        let moved := hasLeaf s.kids "move"
        match placeActs rd (nm "value") fuel p with
        | some (acts, q) =>
          let fields := ((s.kids.filter (·.prod == "fieldbind_list")).flatMap Tree.kids).filterMap fun fb =>
            match fb.kids with
            | [.leaf fld, _, .leaf b] => some (fld.text, b.text)
            | _ => none
          let binds := fields.mapM fun (fld, b) => do
            let name := nm s!"field {b}"
            let read : Act σ ← match q.root, q.through with
              | some root, _ => some (Act.read name root (q.path ++ [SStep.field fld]))
              | none, some ref => some (Act.readThrough name ref (q.path ++ [SStep.field fld]))
              | none, none => none
            return (read, Act.declare b (binderName b pt.pos) name (nm s!"version {b}"))
          let ends : Option (List (Act σ)) :=
            if !moved then some []
            else match q.root, q.through with
              | some root, none => if q.path.isEmpty then some [.write root [] .consumed (nm "value consumed")] else none
              | _, _ => none
          -- The row reads or takes the place whole. An index in it is so
          -- judged where no field is bound too [OP-4].
          match q.reading (nm "value"), binds, ends with
          | some value, some bs, some es =>
            edge 0 next (acts ++ value :: bs.map (·.1) ++ es ++ bs.map (·.2)) none []
          | _, _, _ => []
        | none => []
      | _, _ => none
    if let some es := apart then es
    else if (formOf s).any (·.2 == "tuple") then
      match (s.kids.find? (·.prod == "call")).bind fun c => declaredCall? prm sp src f.name (.node "expr" [c]) with
      | some dc => match dc.way, listed with
        | .body, some acts => callEdge 0 resume dc acts
        | .target _, some _ => callEdge 0 again dc []
        | _, _ => []
      | none => []
    else if let some e := propagated? s then
      match declaredCall? prm sp src f.name e with
      | some dc =>
        if dc.endsRow then callEdge 0 again dc []
        else
          callEdge 0 next dc (succeeded (nm0 "result")) ++ returningCall 1 dc (failed (nm0 "result"))
      | none =>
        match exprActs prm sp src rd σ.truth fuel (nm "value") e with
        | some (acts, v) => edge 0 next (acts ++ succeeded v) none [] ++ returning 1 (acts ++ failed v)
        | none => []
    else
    match s.kids, (s.kids.find? (·.prod == "ordinary_let_rhs")).bind expr? with
    | _ :: .leaf x :: _, some e =>
      let root := binderName x.text pt.pos
      let bind := fun (v : String) => [Act.declare x.text root v (nm "version")]
      match declaredCall? prm sp src f.name e, startedCall? prm src f.name e, objectOf prm src e with
      | some dc, _, _ => callEdge 0 (if dc.endsRow then resume else next) dc (bind (nm0 "result"))
      -- A starting call's join binds its result.
      | none, some _, _ => startEdge next e
      | none, none, some _ => objectEdge resume e (nm "object") root (bind (nm "object"))
      | none, none, none =>
        match exprActs prm sp src rd σ.truth fuel (nm "value") e with
        | some (acts, v) => edge 0 next (acts ++ bind v) none []
        | none => []
    | _, _ => []
  | "let_stmt", 1 =>
    if (propagated? s).isSome then
      edge 0 next (succeeded (nm0 "result")) none [] ++ returning 1 (failed (nm0 "result"))
    else if (formOf s).any (·.2 == "tuple") then
      -- A library or host function has returned its results as one value.
      match (s.kids.find? (·.prod == "call")).bind fun c => declaredCall? prm sp src f.name (.node "expr" [c]) with
      | some dc => match dc.way, listed with
        | .target _, some acts => edge 0 next acts none []
        | .target _, none => []
        | _, _ => edge 0 next [] none []
      | none => edge 0 next [] none []
    else edge 0 next [] none []
  | "give_stmt", 0 =>
    -- A delivery binds the nearest value initializer and takes that
    -- statement's successor [GIVE-1].
    match enclosingInit f.body pt.pos, expr? s with
    | some (q, x), some e =>
      let target := followingWith f.body q
      let root := binderName x q
      let bind := fun (v : String) => [Act.declare (σ := σ) x root v (nm "version")]
      let resumed := target.map (stmtContinuation posInfo f pt.pos)
      match declaredCall? prm sp src f.name e, objectOf prm src e with
      | some dc, _ => callEdge 0 (if dc.endsRow then resumed else target) dc (bind (nm0 "result"))
      | none, some _ => objectEdge resumed e (nm "object") root (bind (nm "object"))
      | none, none =>
        match exprActs prm sp src rd σ.truth fuel (nm "value") e with
        | some (acts, v) => edge 0 target (acts ++ bind v) none []
        | none => []
    | _, _ => []
  | "give_stmt", 1 | "give_stmt", 13 => edge 0 ((enclosingInit f.body pt.pos).bind fun (q, _) => followingWith f.body q) [] none []
  | "set_stmt", 0 =>
    match s.kids.find? (·.prod == "place"), expr? s with
    | some p, some e =>
      match declaredCall? prm sp src f.name e, updatedBy? prm src f.name s with
      | some dc, some (param, place) =>
        match updateActs rd fuel dc param place nm (nm0 "result") (nm0 "call") (nm "written") with
        | some (acts, info, write) =>
          edge 0 resume acts (some { info, after := [write] }) []
        | none => []
      | some dc, none =>
        if dc.endsRow then callEdge 0 again dc []
        else
          match targetActs rd fuel (nm "written") (nm0 "result") p with
          | some ws => callEdge 0 next dc ws
          | none => []
      | none, _ =>
        if (objectOf prm src e).isSome then objectEdge again e (nm0 "result") (hiddenName "result" pt.pos) []
        else
        match exprActs prm sp src rd σ.truth fuel (nm "value") e with
        | some (acts, v) =>
          match targetActs rd fuel (nm "written") v p with
          | some ws => edge 0 next (acts ++ ws) none []
          | none => []
        | none => []
    | _, _ => []
  | "set_stmt", 1 =>
    if (updateOf prm src s).isSome || (targetUpdateOf? prm src f.name s).isSome then edge 0 next [] none []
    else
      match s.kids.find? (·.prod == "place") with
      | some p =>
        match targetActs rd fuel (nm "written") (nm0 "result") p with
        | some ws => edge 0 next ws none []
        | none => []
      | none => []
  | "expr_stmt", 0 =>
    match s.kids with
    | c :: _ =>
      match declaredCall? prm sp src f.name (.node "expr" [c]), startedCall? prm src f.name (.node "expr" [c]) with
      | some dc, _ => callEdge 0 (alone dc c) dc []
      | none, some _ => startEdge resume (.node "expr" [c])
      | none, none =>
        if (objectOf prm src (.node "expr" [c])).isSome then
          objectEdge (some ((pt.pos, 15), [])) (.node "expr" [c]) (nm0 "result") (hiddenName "result" pt.pos) []
        else
        match exprActs prm sp src rd σ.truth fuel (nm "value") (.node "expr" [c]) with
        | some (acts, _) => edge 0 next acts none []
        | none => []
    | [] => []
  | "expr_stmt", 1 => edge 0 next [] none []
  | "expr_stmt", 3 => edge 0 resume [] none []
  | "expr_stmt", 15 => edge 0 again [] none []
  | "return_stmt", 0 =>
    match s.kids.filter (·.prod == "expr") with
    | [e] =>
      match declaredTail? prm sp src f e with
      | some dc =>
        if (atomicAround f.body pt.pos).isSome then []
        else if startsWhole f.body then edge 0 (some ((pt.pos, 16), [])) [] none []
        else returningCall 0 dc []
      | none =>
        match declaredCall? prm sp src f.name e, objectOf prm src e with
        | some dc, _ =>
          if dc.endsRow then callEdge 0 again dc []
          else returningCall 0 dc []
        | none, some _ => objectEdge again e (nm0 "result") (hiddenName "result" pt.pos) []
        | none, none =>
          match exprActs prm sp src rd σ.truth fuel (nm "value") e with
          | some (acts, _) => returning 0 acts
          | none => []
    | es =>
      -- A result list, its values in order, then the one value the row
      -- returns, whose fields are the function's results (`packResults`).
      match es.zipIdx.mapM fun (e, i) => exprActs prm sp src rd σ.truth fuel (nm s!"value {i}") e with
      | some parts =>
        let packed : List (Act σ) := resultTy.toList.map fun ty =>
          .construct (nm "values") 0 ((f.results.zip parts).map fun (r, _, v) => (.field r, v)) ty
        returning 0 (parts.flatMap (·.1) ++ packed)
      | none => []
  | "return_stmt", 1 => returning 0 []
  | "return_stmt", 16 =>
    match s.kids.filter (·.prod == "expr") with
    | [e] =>
      match declaredTail? prm sp src f e with
      | some dc =>
        if startsWhole f.body && (atomicAround f.body pt.pos).isNone then
          returningCall 0 dc (heldAtTransfer f pt.pos)
        else []
      | none => []
    | _ => []
  | "return_stmt", 17 =>
    -- The values of a result list that had an edge each, as one value.
    let values := ((stmtAt f.body pt.pos).map fun s =>
      listedValues prm sp src f.name pt.pos (scopeAt f pt.pos) (s.stmt.kids.filter (·.prod == "expr"))).getD []
    returning 0 (resultTy.toList.map fun ty =>
      .construct (nm0 "values") 0 ((f.results.zip values).map fun (r, v) => (.field r, v)) ty)
  | "if_stmt", 0 =>
    match expr? form with
    | some c =>
      match declaredCall? prm sp src f.name c with
      | some dc =>
        if dc.endsRow then callEdge 0 again dc []
        else
          callEdge 0 (onEdge [] 0) dc [.branch (nm0 "result") true (nm "true")] ++
            callEdge 1 (onEdge [] 1) dc [.branch (nm0 "result") false (nm "false")]
      | none =>
        match exprActs prm sp src rd σ.truth fuel (nm "condition") c with
        | some (acts, v) => branches acts v
        | none => []
    | none => []
  | "if_stmt", 1 => branches [] (nm0 "result")
  | "match_stmt", 0 =>
    match expr? form with
    | some c =>
      match declaredCall? prm sp src f.name c with
      | some dc =>
        if dc.endsRow then callEdge 0 again dc []
        else
          (armSteps [] (nm0 "result") (some (.value held (nm0 "result")))).zipIdx.flatMap
            fun ((steps, established), k) =>
              callEdgeWith established k (onEdge established k) dc steps
      | none =>
        match exprActs prm sp src rd σ.truth fuel (nm "scrutinee") (dispatchedExpr c) with
        | some (acts, v) =>
          -- A `move` ends with its place's consumption, which stands between
          -- the payloads' reads and their binders (`bindPayloads`).
          let after := acts.drop (acts.length - 1) |>.filter fun
            | .write .. => true
            | _ => false
          armEdges (acts.take (acts.length - after.length)) after v (matchedOf rd sp.refOf fuel held v c)
        | none => []
    | none => []
  | "match_stmt", 1 => armEdges [] [] (nm0 "result") (some (.value held (nm0 "result")))
  -- Phase 1 is `emptyBodyPhase`.
  | "loop_stmt", 0 | "loop_stmt", 1 => edge 0 (enterWith f.body pt.pos 0) [] none []
  | "for_stmt", 0 =>
    -- The preheader evaluates both endpoints into the hidden captures and
    -- sets the binder, then enters the header.
    match s.kids.find? (·.prod == "for_binding"), bindsIn s 0 with
    | some b, [x] =>
      match b.kids.filter (·.prod == "atom") with
      | [lo, hi] =>
        match atomActs rd (nm "lower value") fuel lo, atomActs rd (nm "upper value") fuel hi with
        | some (las, l), some (uas, u) =>
          edge 0 (some ((pt.pos, 2), [.header pt.pos]))
            (las ++ uas ++ [.declare "#lower" (hiddenName "lower" pt.pos) l (nm "lower"),
              .declare "#upper" (hiddenName "upper" pt.pos) u (nm "upper"),
              .declare x (binderName x (pt.pos ++ [0])) l (nm "binder")]) none []
        | _, _ => []
      | _ => []
    | _, _ => []
  | "for_stmt", 2 =>
    -- The header's edges: into the body where the binder is below the
    -- upper endpoint, and past the loop where it is not [STATE-5].
    match bindsIn s 0 with
    | [x] =>
      edge 0 (onEdge [] 0) [.binder x "#upper" true (nm "inside")] none [] ++
        edge 1 (onEdge [] 1) [.binder x "#upper" false (nm "outside")] none []
    | _ => []
  | "for_stmt", 3 =>
    -- The update adds one to the binder, a next-header input.
    match bindsIn s 0, sp.litTy (.int 64 false 1) with
    | [x], some ty =>
      let root := binderName x (pt.pos ++ [0])
      edge 0 (some ((pt.pos, 2), [.header pt.pos]))
        [.read (nm "binder") root [], .lit (nm "one") (.int 64 false 1) ty,
         .row (nm "next") (rowKeyOf "+" []) [nm "binder", nm "one"] ty,
         .write root [] (.value (nm "next")) (nm "binder next")] none []
    | _, _ => []
  | "break_stmt", 0 | "break_stmt", 13 =>
    match enclosingLoop f.body pt.pos (labelOf s.kids) with
    | some q => edge 0 (followingWith f.body q) [] none []
    | none => []
  | "continue_stmt", 0 | "continue_stmt", 13 =>
    match enclosingLoop f.body pt.pos (labelOf s.kids) with
    | some q =>
      if (stmtAt f.body q).map (·.stmt.prod) == some "for_stmt" then edge 0 (some ((q, 3), [])) [] none []
      else edge 0 (enterWith f.body q 0) [] none []
    | none => []
  | "invariant_stmt", 0 => edge 0 next [] none []
  | "atomic_stmt", 0 =>
    -- The statement reads its handles; at each arrival the state of each
    -- object it names is a root of its own, the statement's binding a
    -- reference to it; the guard, read through those bindings, holds on the
    -- edge into the block [STATE-3, SHARE-2, SHARE-3].
    let tag := fun (i : Nat) (t : String) => nm (if i = 0 then t else s!"{t} {i}")
    let targets := (atomicTargets s).map (·.2)
    let bound := atomicBindings s pt.pos
    let guard : Option (List (Act σ)) := match atomicGuard? s with
      | some g => (exprActs prm sp src (guardReadsAt sp f pt.pos s rd) σ.truth fuel (nm "guard") g).map fun (gs, c) =>
          gs ++ [.branch c true (nm "guard holds")]
      | none => some []
    match bound, handleReads (guardReadsAt sp f pt.pos s rd).names rd fuel tag targets.zipIdx, stateBinds sp rd tag (targets.zip bound).zipIdx, guard,
      enterWith f.body pt.pos 0 with
    | b :: bs, some reads, some binds, some gs, some entry =>
      edge 0 (some entry) (reads ++ binds ++ gs) none
        ((b :: bs).zipIdx.map fun (b, i) => (tag i "state", referentName b.2))
    | _, _, _, _, _ => []
  | _, _ => []

/-- The edge of one expression of a result list that makes a handle or calls a
function, as `listRow` makes its steps: the expression's value, a call's result
or a handle it makes held by its hidden slot; or, where it moves a part, first the end of the part's owner,
then the value over the values that edge held [WIN-3]. -/
def listEdges {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (pt : SourcePt) (rd : ActReads σ) (fuel : Nat) (es : List Tree) (i : Nat) (second : Bool) : List (SymEdge σ) :=
  let nm := fun (tag : String) => s!"{pt.pos}.{pt.phase} {tag}"
  let value := fun (rd : ActReads σ) (e : Tree) (leaves : List (Act σ)) =>
    let edge := fun (acts : List (Act σ)) (owns : List (String × String)) =>
      mkEdge f pt [] 0 (some ((pt.pos, afterListed es.length i), [])) (acts ++ leaves) none owns
    match declaredCall? prm sp src f.name e, objectOf prm src e with
    | some dc, _ =>
      match callInfoOf rd fuel dc nm (nm "result") (nm "call") with
      | some (acts, info) =>
        mkEdge f pt [] 0 (some ((pt.pos, afterListed es.length i), [])) acts
          (some { info, after := leaves, applies := dc.applies }) []
      | none => []
    | none, some (_, [a]) =>
      match atomActs rd (nm "argument") fuel a, rd.exprTy e with
      | some (acts, v), some ty =>
        (edge (acts ++ [.own (nm "object") ty]) [(nm "object", s!"#list{i}")]).map ({ · with object := some (acts, v) })
      | _, _ => []
    | none, some _ => []
    | none, none =>
      match exprActs prm sp src rd σ.truth fuel (nm "value") e with
      | some (acts, _) => edge acts []
      | none => []
  match es[i]? with
  | none => []
  | some e =>
    match partMove? rd.names (.node "return_stmt" [e]) with
    | none => value rd e []
    | some m =>
      let held := m.names pt.pos
      if second then
        value { rd with names := held ++ rd.names, exprTy := fun e => rd.exprTy (m.written e) }
          ((rowExprs m.stmt).headD e) (held.map fun (_, r) => .leave r)
      else
        match prm.remaining pt ([], 0) m.ended, partMoveActs rd fuel pt.pos m nm with
        | some _, some acts => mkEdge f pt [] 0 (some ((pt.pos, 20 + 2 * i + 1), [])) acts none []
        | _, _ => []

/-- The edges of a point's row, as `sourceRowWith` makes its steps. A
statement that moves a part has one edge to its second row, which ends the
part's owner, and that row's edges are the statement's over the held values.
They name their values as phase 0 does, for phase 1 and a join to read, and
the bindings that held values leave the state on them [WIN-3, STATE-3]. A
return whose result list makes a handle or calls a function has one edge or two for
each expression (`listEdges`). -/
def symEdgesOf {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (pt : SourcePt) : List (SymEdge σ) :=
  match stmtAt f.body pt.pos with
  | none => []
  | some s0 =>
    let s := s0.stmt
    let scope := scopeAt f pt.pos
    let fuel := s.tokens.length * 4 + 8
    let rd : ActReads σ :=
      { names := scope, referent := referentAt f pt.pos, place := selectedReferent (prm.storage src) f pt.pos, litTy := sp.litTy, exprTy := sp.exprTy f pt.pos,
        measure := measured? prm src, key := prm.key src, storage := prm.storage src,
        fixed := knownReference f, constant := constantRoots σ prm src f }
    if let some (es, i, second) := listStage? prm src f.name s pt.phase then
      listEdges prm sp src f pt rd fuel es i second
    else
    match partMove? scope s with
    | none => stmtEdges prm sp src f pt s rd fuel
    | some m =>
      let held := m.names pt.pos
      let over : ActReads σ :=
        { rd with names := held ++ scope, exprTy := fun e => sp.exprTy f pt.pos (m.written e) }
      if pt.phase == 0 then
        match prm.remaining pt ([], 0) m.ended, partMoveActs rd fuel pt.pos m fun tag => s!"{pt.pos}.0 {tag}" with
        | some _, some acts => [{ src := pt, k := 0, dst := { pt with phase := afterPartMove }, passed := [], acts }]
        | _, _ => []
      else if pt.phase == afterPartMove then
        let leaves : List (Act σ) := held.map fun (_, r) => .leave r
        (stmtEdges prm sp src f { pt with phase := 0 } m.stmt over fuel).map fun e =>
          match e.call with
          | some c => { e with src := pt, call := some { c with after := c.after ++ leaves } }
          | none => { e with src := pt, acts := e.acts ++
              ((if e.dst.phase == 16 then [] else held).map fun (_, r) => .leave r) }
      else stmtEdges prm sp src f pt m.stmt over fuel

end Kernel
