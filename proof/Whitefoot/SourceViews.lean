module

public import Whitefoot.EffectEntries
public import Whitefoot.OperandMoves
public import Whitefoot.Sharing

/-!
# The views of chapter 12's judgments, read from a source

The judgments of `Sharing.lean` read views of a program: a starting call, an
atomic statement, a shared object's type argument. This file reads those
views from the same `Source` the rows run (`Rows.lean`), so that a statement
about one program judges and executes one reading of it. What a view needs of
a part not built yet, a type's cells and its drop property (part L3), the
kind of a handle and the releases of a body (parts L3 and L4), comes from
a `SourceTyping`; what a name resolves to comes from the rows' own
parameters (`RowParams.callee`). A call through a function formal is read by the
formal's declaration (`RowParams.formal`), whatever function it runs [FN-5]. A
repeatable function's body is read so too, its calls from the source and its
writes of entries, releases and moves out of a box from typing.
-/

@[expose] public section


namespace Kernel

/-- What the views read of typing, parts L3 and L4 [TYPE-12, OWN-15]: the
type table; the index of a type a type argument spells; for each handle, by
its place in the list, that the atomic statement at a position of a function
names, its kind and whether its state's settles-once cell holds `yes`; for a
function, the writes of a whole entry of a keyed collection its body makes, the
types of its releases that do work and its moves out of a box's content
[REP-1]; and whether a function's result type has the drop property. -/
structure SourceTyping where
  table : TypeTable
  typeOf : String → Nat
  handle : String → SPos → Nat → HandleKind
  settles : String → SPos → Nat → Bool
  /-- Write sites for one binding in written order, before target selection. -/
  atomicWrites : String → SPos → Nat → List String
  /-- Whether the body is outside the state type's declaring module. -/
  externalState : String → SPos → Nat → Bool
  entryWrites : String → List String
  releases : String → List String
  boxMoves : String → List String
  resultDrops : String → Bool

/-- What the rows read of a state an atomic statement's handle names, whether
it settles once, is what the judgment of SHARE-2 reads of it [TYPE-12]. -/
def SourceTyping.SettlesAsRows (ty : SourceTyping) (prm : RowParams) (src : Source) : Prop :=
  ∀ pt k once, prm.settles src pt k = some once → ty.settles pt.fn pt.pos k = once

/-- Every statement position of a function's body. -/
def SourceFn.positions (f : SourceFn) : List SPos := bodyPositions f.body

/-- The written path of a call node's callee. -/
def callPath (call : Tree) : List String :=
  match call.kids.find? (·.prod == "callee") with
  | some c => calleePath (c.tokens.length * 4 + 8) c
  | none => []

/-- Whether a node is a call marked `spawn`, a starting call [GRAM-5]. -/
def isSpawnCall (n : Tree) : Bool := n.prod == "call" && hasLeaf n.kids "spawn"

/-- The starting call at `location` standing as `place`, as `startingCall`
reads it: its callee's `waits` [WAIT-1] and reference parameters, as the
function the callee resolves to declares them, or as the instance the call in
the function `caller` names has them, and whether its result type
has the drop property. A callee that resolves to neither does not wait. A call
through a formal has what the formal declares. -/
def startingAt (prm : RowParams) (src : Source) (ty : SourceTyping) (caller location : String) (place : StartPlace)
    (n : Tree) : StartingCall :=
  match prm.callee src (callPath n) with
  | .function g =>
    match src.fn? g with
    | some gf =>
      { location, place, calleeWaits := judgedWaits prm caller n gf.waits
        referenceParams := judgedReferences prm caller n gf.refParams
        resultDrops := ty.resultDrops (judgedCallee prm caller n g) }
    | none => { location, place, calleeWaits := false }
  | .external g =>
    match instanceAt prm caller n with
    | some t => { location, place, calleeWaits := judgedWaits prm caller n t.waits
                  referenceParams := judgedReferences prm caller n t.referenceParams
                  resultDrops := ty.resultDrops (judgedCallee prm caller n g) }
    | none => { location, place, calleeWaits := false }
  | _ => { location, place, calleeWaits := false }

/-- The name a declaration declares, for a location: the leaf after its
keyword, or its production where it has none. -/
def declName (d : Tree) : String :=
  match (leafTexts d.kids).dropWhile fun t =>
      !["fn", "struct", "enum", "interface", "binding", "const"].contains t with
  | _ :: name :: _ => name
  | _ => d.prod

-- spec WAIT-3 b831ecc6b88c2509
/-- The starting calls of a source, each as `startingAt` reads it: every
call marked `spawn` that a statement of a function body holds of its own,
standing as the whole right side of a binding statement, as a whole
statement, or as an operand of the statement; and every one a declaration
holds outside its function body, in a signature, a contract clause or a type
invariant. -/
def startingCallsOf (prm : RowParams) (src : Source) (ty : SourceTyping) : List StartingCall :=
  (src.fns.flatMap fun f =>
    f.positions.flatMap fun p =>
      match stmtAt f.body p with
      | none => []
      | some s0 =>
        let s := s0.stmt
        let place : StartPlace :=
          if (spawnBinding? s0).isSome then .bindingRhs
          else if (spawnStatement? s0).isSome then .statement
          else .other s!"an operand of a {s.prod}"
        (s.own.filter isSpawnCall).map fun n =>
          startingAt prm src ty f.name s!"{f.name} {p}: spawn {"::".intercalate (callPath n)}" place n) ++
  -- A declaration's own nodes leave out its body's statements, which the
  -- positions above read.
  src.decls.flatMap fun d =>
    (d.own.filter isSpawnCall).map fun n =>
      startingAt prm src ty (declName d) s!"{declName d}: spawn {"::".intercalate (callPath n)}"
        (.other s!"a part of the declaration of {declName d} outside a function body") n

/-- The own nodes of the statements inside the block of the statement at
`q`. -/
def innerNodes (f : SourceFn) (q : SPos) : List Tree :=
  ((positionsUnder f.body q).drop 1).flatMap fun p =>
    match stmtAt f.body p with
    | some s => s.stmt.own
    | none => []

/-- A guard forbids every write, so substitution cannot make a nonempty
write row admissible. For the diagnostic identify the actual argument of
the first written formal, in the same order as callOf [EFF-5]. -/
def guardWriteAt (c : Tree) (params : List String) (x : String) : String :=
  let args := ((callArgs c.kids).zip params).map fun ((n, a), p) => (n.getD p, a)
  match args.lookup x with
  | some a => "through " ++ " ".intercalate (a.tokens.map (·.text))
  | none => "through an unresolved argument"

/-- Resolve a guard call against its own declaration or linked instance, or,
through a formal, against the formal's [FN-5]. An unavailable boundary gives no
evidence that the call only reads. -/
def guardCallWrite (prm : RowParams) (src : Source) (caller : String) (c : Tree) : Option String :=
  match prm.callee src (callPath c) with
  | .exchange => some "the exchange's places"
  | called =>
    match formalCallee prm caller c with
    | some d => (d.row.find? Prod.fst).map fun e => guardWriteAt c d.params (d.params.getD e.2.1 "")
    | none =>
      match called with
      | .function name =>
        match src.fnDecl? name with
        | none => some s!"through an unresolved boundary of {name}"
        | some d =>
          ((rowEntries d).find? (·.writes)).map fun e => guardWriteAt c (readFn d).params e.param
      | .external name =>
        match (instanceAt prm caller c).bind (fun t => src.linked.lookup t.name) with
        | none => some s!"through an unresolved boundary of {name}"
        | some d =>
          (d.effects.find? Prod.fst).map fun e => guardWriteAt c (d.params.map Prod.fst) e.2.1
      | .unresolved why => some s!"through an unresolved call ({why})"
      | _ => none

/-- Guard calls with a write effect and consuming moves [EXEC-3, SHARE-2]. -/
def guardWritesOf (prm : RowParams) (src : Source) (caller : String) (s : Tree) : List String :=
  match atomicGuard? s with
  | none => []
  | some g =>
    (g.own.filter (·.prod == "call")).filterMap (guardCallWrite prm src caller) ++
    (movesOf (s.tokens.length * 4 + 8) g).map fun a =>
      s!"the place that {" ".intercalate (a.tokens.map (·.text))} consumes"

/-- The calls among `nodes`, in the function `caller`, whose callee's declared
boundary is not repeatable [REP-1]: a function of the source, or an instance of
one with no source body, that does not declare it, and a function that makes or
ends an object or a handle. Through a formal, the formal's boundary says it. An operation, a construction and the exchange only
compute or move values within storage that exists. -/
def unrepeatableCalls (prm : RowParams) (src : Source) (caller : String) (nodes : List Tree) : List String :=
  (nodes.filter (·.prod == "call")).filterMap fun c =>
    match formalCallee prm caller c with
    | some d => if d.repeatable then none else some d.name
    | none =>
    match prm.callee src (callPath c) with
    | .function g => if (src.fn? g).any (!·.repeatable) then some g else none
    | .external g => if (instanceAt prm caller c).any (!·.repeatable) then some g else none
    | .object _ => some ("::".intercalate (callPath c))
    | _ => none

-- spec SHARE-2 5bdd0e800c6a6414
/-- The atomic statement at a position of a function, if one is there, as
`atomicRejection` reads it:
the handles it names, each with its kind and its state's settles-once cell,
from typing, and whether the guard or a statement of the block names its
binding, or none where it names no handle, which SHARE-2 refuses; the calls in its
guard and block whose callee is a function of the source, or an instance of
one with no source body, or the formal the call goes through, that declares
`waits`; whether its block holds another atomic statement; what its guard
writes (`guardWritesOf`); and the calls in its guard whose callee is not
repeatable (`unrepeatableCalls`). Each written ordinal
keeps its own authority and resolved write sites, including substituted
call effects [EFF-5], as assembled by `ReadBodies.atomicTyping`. -/
def atomicStmtAt (prm : RowParams) (src : Source) (ty : SourceTyping) (f : SourceFn) (p : SPos) :
    Option AtomicStmt :=
  match stmtAt f.body p with
  | none => none
  | some s0 =>
    let s := s0.stmt
    if s.prod != "atomic_stmt" then none
    else
      let targets := atomicTargets s
      let guard := match atomicGuard? s with
        | some g => g.own
        | none => []
      let inner := innerNodes f p
      let calls := (guard ++ inner).filter (·.prod == "call")
      let waiting := calls.filterMap fun c =>
        match prm.callee src (callPath c) with
        | .function g =>
          if judgedWaits prm f.name c ((src.fn? g).any (·.waits)) then some (judgedCallee prm f.name c g) else none
        | .external g =>
          if judgedWaits prm f.name c ((instanceAt prm f.name c).any (·.waits)) then some (judgedCallee prm f.name c g)
          else none
        | _ => none
      let named := fun (x : String) => (guard.any fun n =>
          n.prod == "pbase" && (match n.kids with
            | [.leaf t] => t.text == x
            | _ => false)) ||
        ((positionsUnder f.body p).drop 1).any fun q =>
          namesBinding f.body q x (binderName x (p ++ [0]))
      some { location := s!"{f.name} {p}: atomic {((targets.map (·.1)).head?).getD ""}", functionWaits := f.waits,
             handles := targets.zipIdx.map fun ((x, _), i) =>
               { kind := ty.handle f.name p i, settles := ty.settles f.name p i,
                 externalSettling := ty.settles f.name p i && ty.externalState f.name p i,
                 readOnlyWrites := ty.atomicWrites f.name p i, namesBinding := named x },
             waitingCalls := waiting,
             nested := ((positionsUnder f.body p).drop 1).any fun q =>
               (stmtAt f.body q).any (·.stmt.prod == "atomic_stmt"),
             guardWrites := guardWritesOf prm src f.name s,
             guardUnrepeatable := unrepeatableCalls prm src f.name guard }

/-- The atomic statements of a source, in the order of its positions. -/
def atomicStmtsOf (prm : RowParams) (src : Source) (ty : SourceTyping) : List AtomicStmt :=
  src.fns.flatMap fun f => f.positions.filterMap (atomicStmtAt prm src ty f)

-- spec SHARE-1 8ebec56cdf30b927
/-- The type arguments of shared objects a source writes, each as
`shareTypes` reads it: the type arguments of each call whose callee makes a
shared object or a further handle to one, as a state, and of each that makes
a frozen object, as a value. Through a formal, what the call makes and its type
arguments are those of the function bound to it. -/
def shareCasesOf (prm : RowParams) (src : Source) (ty : SourceTyping) : List ShareCase :=
  src.fns.flatMap fun f =>
    f.positions.flatMap fun p =>
      match stmtAt f.body p with
      | none => []
      | some s0 =>
        s0.stmt.own.filterMap fun n =>
          if n.prod != "call" then none
          else
            let location := s!"{f.name} {p}: {"::".intercalate (callPath n)}"
            let instances := (((formalCallee prm f.name n).map (·.typeArgs)).getD (callTargs n.kids)).map ty.typeOf
            let op : Option ObjectOp := match prm.callee src (callPath n) with
              | .object op => some op
              | .external _ => (instanceAt prm f.name n).bind (·.object)
              | _ => none
            match op with
            | some (.create .shared _) => some (.typeArg location .state instances)
            | some (.create .frozen _) => some (.typeArg location .frozen instances)
            | some .share => some (.typeArg location .state instances)
            | _ => none

/-- The bodies of a source's repeatable functions, each as `repeatableBody`
reads it. -/
def repeatableBodiesOf (prm : RowParams) (src : Source) (ty : SourceTyping) : List RepeatableBody :=
  (src.fns.filter (·.repeatable)).map fun f =>
    { location := f.name,
      calls := unrepeatableCalls prm src f.name (f.positions.flatMap fun p =>
        match stmtAt f.body p with
        | some s => s.stmt.own
        | none => []),
      entryWrites := ty.entryWrites f.name, releases := ty.releases f.name, boxMoves := ty.boxMoves f.name }

/-- The rejections chapter 12's judgments give a source, with those of its
repeatable functions' bodies: each starting call's [WAIT-3], each atomic
statement's [WAIT-1, SHARE-2], each shared object's type argument's [SHARE-1]
and each repeatable body's [REP-1], in that order. -/
def sourceRejections (prm : RowParams) (src : Source) (ty : SourceTyping) : List PermissionRejection :=
  (startingCallsOf prm src ty).filterMap startingCall ++
    (atomicStmtsOf prm src ty).filterMap atomicRejection ++
    ((shareCasesOf prm src ty).filterMap (shareTypes ty.table) ++
      (repeatableBodiesOf prm src ty).filterMap repeatableBody)

end Kernel
