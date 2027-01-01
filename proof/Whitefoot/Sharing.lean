module

public import Whitefoot.Permission

/-!
# Starting calls and shared objects (WAIT-3, SHARE-1, SHARE-2)

The static judgments of the section "Host effects, strands and shared
objects" of chapter 12, each a function that gives no rejection or the
rejection with its rule, location and payload [DIAG-1]. Like the judgments of
`Permission.lean` they read a view of the program: the construct-table row
that starts a strand (part L2), the type cells and owned parts (parts L3 and
L4), and the paths a statement's guard and block reach (parts L4 and L6).
What each step of an execution does is the machine's (`Interpreter.lean`).
-/

@[expose] public section


namespace Kernel

/-- Where a starting call stands. -/
inductive StartPlace where
  | statement
  | bindingRhs
  /-- Any other place, such as a destructuring binding statement or a
  contract clause, with its spelling. -/
  | other (what : String)
  deriving DecidableEq, Repr

-- spec WAIT-3 b831ecc6b88c2509
-- spec WAIT-3 6c596cddd2f110d1
/-- A starting call as the judgment reads it: a call whose construct-table
row starts a strand in its control column [GRAM-13], where it stands, whether
its callee waits [WAIT-1], its callee's parameters that are not value
parameters, and whether its callee's result type has the drop property
[TYPE-12]. -/
structure StartingCall where
  location : String
  place : StartPlace
  calleeWaits : Bool
  referenceParams : List String := []
  resultDrops : Bool := true

-- spec WAIT-3 6c596cddd2f110d1
-- spec WAIT-3 36de9daca7ff374e
/-- The judgment of a starting call [WAIT-3]: it stands as a whole statement
or as the whole right-hand side of a binding statement; it is a waiting call,
its callee being a waiting function; every parameter of its callee is a value
parameter; and, as a whole statement, its callee's result type has the drop
property. A rejection's payload is the failed condition and its repair. -/
def startingCall (c : StartingCall) : Option PermissionRejection :=
  let reject := fun (payload : String) =>
    some ({ rule := "WAIT-3", location := c.location, payload := payload } : PermissionRejection)
  match c.place with
  | .other what =>
    reject s!"a starting call stands as {what}; write it as a whole statement or as the whole right-hand side of a binding statement"
  | place =>
    if !c.calleeWaits then
      reject "its callee does not wait; call it without starting a strand"
    else
      match c.referenceParams with
      | p :: _ => reject s!"its callee's parameter {p} is not a value parameter; pass a value"
      | [] =>
        if place == .statement && !c.resultDrops then
          reject "as a whole statement its callee's result type has no drop property; bind the result"
        else none

/-- A type as the judgments of shared objects read it, by part L3's type
property table and part L4's owned parts [OWN-15]. -/
structure TypeFacts where
  name : String
  /-- Whether the type is linear [PROV-6]. -/
  linear : Bool := false
  /-- Whether its placement cell lets a value of it stand as an object's
  state or a frozen object's value [TYPE-12]. -/
  placesAsState : Bool := true
  /-- Whether its shared-access cell is filled [TYPE-12]. -/
  sharedAccess : Bool := false
  /-- For a handle type, the type of the state its object holds. -/
  handleTo : Option Nat := none

/-- The types of a program: each type's facts, and its owned parts, the type
itself among them, closed through fields, payloads, elements, `Box` content
and, for a handle, the owned parts of the state it names [OWN-15, SHARE-1]. -/
structure TypeTable where
  facts : Nat → TypeFacts
  parts : Nat → List Nat

/-- Where a type argument of a shared object stands. -/
inductive ShareRole where
  | state
  | frozen
  deriving DecidableEq, Repr

-- spec SHARE-1 8ebec56cdf30b927
-- spec SHARE-1 6cfda82d76fa0f5f
/-- What the judgment of [SHARE-1] reads: a type argument of a shared
object's state or a frozen object's value, judged at each of its instances,
a generic function's symbolic instance under the classes its type parameters
have there and each concrete instance; or an access through a frozen
handle's read-only projection. -/
inductive ShareCase where
  | typeArg (location : String) (role : ShareRole) (instances : List Nat)
  | frozenPlace (location : String) (kind : AccessKind)

-- spec SHARE-1 8ebec56cdf30b927
-- spec SHARE-1 9b94a0e3a02b5344
-- spec SHARE-1 dc9d6fe8647695ac
-- spec SHARE-1 6cfda82d76fa0f5f
-- spec SHARE-1 f4753f6f183ece5b
/-- The judgment of [SHARE-1]. A type of a state or of a frozen value is any
type its placement cell places there. A linear state type has no owned part
that is a handle to a state of that type, such a handle keeping the object's
last close from being reached. No owned part of a frozen value's type, the
type itself among them, has a filled shared-access cell. A path through a
frozen handle's read-only projection is only read, never written, moved or
consumed. A rejection's payload is the failed condition and its repair. -/
def shareTypes (T : TypeTable) : ShareCase → Option PermissionRejection
  | .typeArg location role instances =>
    let reject := fun (payload : String) =>
      some ({ rule := "SHARE-1", location := location, payload := payload } : PermissionRejection)
    instances.foldl (fun found t =>
      match found with
      | some r => some r
      | none =>
        let f := T.facts t
        if !f.placesAsState then
          reject s!"{f.name} cannot stand as an object's state or value; hold it by value"
        else
          match role with
          | .state =>
            match (T.parts t).find? (fun p => (T.facts p).handleTo == some t) with
            | some p =>
              if f.linear then
                reject s!"the linear state {f.name} owns {(T.facts p).name}, a handle to a state of its own type; break the cycle"
              else none
            | none => none
          | .frozen =>
            match (T.parts t).find? (fun p => (T.facts p).sharedAccess) with
            | some p =>
              reject s!"the frozen value {f.name} owns {(T.facts p).name}, whose shared-access cell is filled; freeze a value without it"
            | none => none) none
  | .frozenPlace location kind =>
    if kind == .read then none
    else
      some { rule := "SHARE-1", location := location,
             payload := "a path through a frozen object's read-only projection is only read; copy the value out" }

/-- The handle an atomic statement names, by its type. -/
inductive HandleKind where
  | shared
  | sharedRead
  /-- A place of another type, with its spelling. -/
  | other (what : String)
  deriving DecidableEq, Repr

-- spec SHARE-2 5bdd0e800c6a6414
-- spec SHARE-2 bddc4bde815bdf9b
-- spec SHARE-2 68d11f1e3039559a
/-- A handle an atomic statement names, with its binding: its kind; whether
the settles-once cell of its object's state type holds `yes` [TYPE-12]; the
paths formed through the binding that a statement writes, replaces whole,
exchanges or consumes, through aliases, projections and call substitution
[EFF-5], listed by resolved write site; and whether the guard or the
block names the binding. -/
structure NamedHandle where
  kind : HandleKind
  settles : Bool := false
  externalSettling : Bool := false
  readOnlyWrites : List String := []
  namesBinding : Bool := true

/-- An atomic statement as the judgment reads it: the handles it names, and
what its guard and block reach. Every place they reach in a named object's
state is a path from that handle's one binding, which [OWN-7] tells apart.
`waitingCalls` lists the waiting calls [WAIT-1] in its guard and block;
`guardWrites` the paths its guard writes or consumes; `guardUnrepeatable` the
calls in its guard whose declared boundary is not repeatable [REP-1]. -/
structure AtomicStmt where
  location : String
  /-- Whether the function whose body holds it is a waiting function. -/
  functionWaits : Bool := true
  handles : List NamedHandle
  waitingCalls : List String := []
  nested : Bool := false
  guardWrites : List String := []
  guardUnrepeatable : List String := []

-- spec SHARE-2 4244dd3f29279e37
-- spec SHARE-2 5bdd0e800c6a6414
-- spec SHARE-2 7102ea1d0cbe7866
-- spec SHARE-2 35deaf7c891043ea
-- spec SHARE-2 9dc6901b7d5f81ad
-- spec SHARE-2 27cbee86110e1dfd
-- spec SHARE-2 b61afc6c939bc439
/-- The judgment of [SHARE-2]: the statement names handles of shared objects,
at most one of them to a state that may change more than once; a read-only
handle or a settling state outside its declaring module gives read-only
authority through the binding and all its aliases. The guard
and block contain no waiting call and no atomic statement; its guard
writes no path and every call in it has a repeatable boundary, the types a
call reaches taking no part; and its guard and block together name each
binding. A rejection's payload is the failed condition and its repair. -/
def atomicStatement (a : AtomicStmt) : Option PermissionRejection :=
  let reject := fun (payload : String) =>
    some ({ rule := "SHARE-2", location := a.location, payload := payload } : PermissionRejection)
  let noHandle := a.handles.findSome? fun h =>
    match h.kind with
    | .other what => some what
    | _ => none
  let written := a.handles.findSome? fun h =>
    if h.kind == .sharedRead then h.readOnlyWrites.head? else none
  let externalWrite := a.handles.findSome? fun h =>
    if h.externalSettling then h.readOnlyWrites.head? else none
  if a.handles.isEmpty then reject "an atomic statement names no handle; name one"
  else if let some what := noHandle then
    reject s!"{what} is no handle of a shared object; name a Shared or SharedRead handle"
  else if (a.handles.filter (!·.settles)).length > 1 then
    reject "an atomic statement names two objects whose states may change more than once; keep the parts that change together in one object, or write one statement for each"
  else if let p :: _ := a.waitingCalls then
    reject s!"the call {p} is a waiting call inside an atomic statement; make it after the statement"
  else if a.nested then
    reject "an atomic statement contains another; make them one after the other"
  else if let p :: _ := a.guardWrites then
    reject s!"the guard writes {p}; a guard only reads"
  else if let c :: _ := a.guardUnrepeatable then
    reject s!"the guard calls {c}, which is not repeatable; declare it repeatable, or make the call in the block or before the statement"
  else if let some p := written then
    some { rule := "SHARE-2", location := p,
           payload := "a write through a read-only handle; read without writing or consuming the state" }
  else if let some p := externalWrite then
    some { rule := "SHARE-2", location := p,
           payload := "a write to a settling state outside its module; fire cancellation through the source outside the atomic statement" }
  else if a.handles.any (!·.namesBinding) then
    reject "neither the guard nor the block names a binding; remove its handle or use its state"
  else none

-- spec WAIT-1 19f0573947cc2621
-- spec WAIT-1 9f07d76a24ec2362
/-- WAIT-1's judgment of an atomic statement, beside its judgment of a call
(`wait1Check`): it is admitted only in the body of a waiting function. The
payload is the atomic statement and the repair. -/
def atomicInWaitingFunction (a : AtomicStmt) : Option PermissionRejection :=
  if a.functionWaits then none
  else some { rule := "WAIT-1", location := a.location,
              payload := "an atomic statement in a function that does not wait; declare the function waits" }

/-- The judgment of an atomic statement: WAIT-1's, then SHARE-2's. -/
def atomicRejection (a : AtomicStmt) : Option PermissionRejection :=
  (atomicInWaitingFunction a).orElse fun _ => atomicStatement a

-- spec REP-1 58438c2f46aa2f6c
-- spec REP-1 883f9148c4d1bbc6
/-- The body of a function that declares that it is repeatable, as the judgment
of [REP-1] reads it: the calls whose callee's boundary is not repeatable, a
call of a function parameter reading the instantiated formal and a recursive
one the declaration; the writes of a whole entry of a keyed collection, or of
the entries a key set selects, by an assignment or through a call's substituted
row, those included that may be one; the types of the releases that do work;
and the moves out of a box's content. Every call that takes an input of the
execution, reaches the host, a one-word cell, storage of the heap, an object or
a handle is among the first [PRE-1, PRE-2]. What two such calls give is a
statement of runs, which this file does not make. -/
structure RepeatableBody where
  location : String
  calls : List String := []
  entryWrites : List String := []
  releases : List String := []
  boxMoves : List String := []

-- spec REP-1 3cd5f9e67399b3fb
-- spec REP-1 3ffb564d0694968b
-- spec REP-1 accffdc8e3e9f130
-- spec REP-1 619ecd0335c92af3
-- spec REP-1 d70977376bd5180d
/-- The judgment of [REP-1]: the body of a repeatable function has no such
call, write, release or move on any path. A rejection's payload is the
condition, with the callee, place or type, and its repair. -/
def repeatableBody (b : RepeatableBody) : Option PermissionRejection :=
  let reject := fun (payload : String) =>
    some ({ rule := "REP-1", location := b.location, payload := payload } : PermissionRejection)
  if let c :: _ := b.calls then
    reject s!"a call of {c}, which is not repeatable; declare it repeatable, or call it outside this function"
  else if let p :: _ := b.entryWrites then
    reject s!"a write of the entry {p}; write it outside this function"
  else if let t :: _ := b.releases then
    reject s!"a release of {t}, which does work; release it outside this function"
  else if let p :: _ := b.boxMoves then
    reject s!"a move out of the box {p}; make it outside this function"
  else none

-- spec SHARE-2 da028124dad8d232
/-- The accesses of an atomic statement as a member's: its handles, each
read, and the accesses of its guard and block from which every path that
starts at a state it names is removed. -/
def atomicAccesses {Q : Type} (handles : List Q) (fromState : Q → Bool) (inner : List (FootAccess Q)) :
    List (FootAccess Q) :=
  handles.map (fun h => { use := .read, place := some h }) ++ inner.filter fun a =>
    match a.place with
    | some q => !fromState q
    | none => true

end Kernel
