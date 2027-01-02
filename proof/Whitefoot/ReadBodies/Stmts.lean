module

public import Whitefoot.ReadBodies.Exprs

/-!
# The ownership nodes of a statement's points (GRAM-13, STOR-3, OWN-13, SET-1)

A point of the rows is a node of chapter 7's body. `pointNodes` gives it case
by case after `stmtRow`, `listRow` and `holdRow`, and takes every edge from the
functions the rows take it from (`throughCompletion`, `leavingRootsBy`,
`testTarget`, `stmtContinuation`).

A match that consumes its scrutinee or binds a payload, and a propagation,
test the value in the point's node and take or bind it in a node for each arm
or outcome [OWN-13, ERR-3]. The point stands at the first of these nodes.
-/

@[expose] public section


namespace Kernel.ReadBodies

variable {Ty : Type}

/-- The node in progress is complete, and goes on at `next`. -/
def finish (next : List Next) (counted : Option String := none) (direct : Option (List (Ev Ty)) := none) :
    Rd Ty Unit := modify fun m =>
  { m with done := m.done ++ [{ evs := m.evs, next, counted, formalRow := m.formalRow, direct }],
           evs := [], formalRow := none }

/-- Why a point has no edge. -/
def noEdge : Unread := .form whyNormalExit

/-- Each binding is a scope of its own, the last declared first
(`releaseParam`). -/
def ends (names : List String) : Ev Ty := .scopeExit (names.map ([·]))

/-- An edge of the point (`edge`): the end of the bindings that leave scope on
it, `own` first, and the point it goes to. An edge that owes a release of the
node's own has a scope exit even where no binding leaves (`owes`). -/
def go (at_ : At Ty) (target : Option Arrival) (established : List String := []) (own : List String := [])
    (owes : Bool := false) : Rd Ty Unit := do
  let ((q, ph), passed) ← need (target.map (throughCompletion at_.f.body at_.pos at_.phase)) noEdge
  let gone := own ++ leavingRootsBy at_.inp.info at_.f at_.pos at_.phase q ph established
  if owes || !gone.isEmpty then emit (ends gone)
  finish [.point q ph passed]

/-- An edge that leaves no scope. -/
def goAt (q : SPos) (ph : Nat) (passed : List Passed := []) : Rd Ty Unit := finish [.point q ph passed]

/-- Where an edge that leaves no scope goes: there, or on at phase 1 where the
way there leaves one (`stmtContinuation`). -/
def resume (at_ : At Ty) (target : Option Arrival) : Rd Ty Unit := do
  let ((q, ph), passed) ← need (target.map (stmtContinuation at_.inp.info at_.f at_.pos)) noEdge
  goAt q ph passed

/-- Where edge `k` of a test goes (`testTarget`). -/
def choice (at_ : At Ty) (established : List String) (k : Nat) : Rd Ty Next := do
  let ((q, ph), passed) ← need (testTarget at_.inp.info at_.f at_.pos at_.phase established at_.stmt k
    (testEdge at_.f.body at_.pos at_.stmt at_.next k)) noEdge
  return .point q ph passed

/-- The binding that holds what a call or an object operation gives until
phase 1. -/
def At.result (at_ : At Ty) : String := hiddenName "result" at_.pos

/-- A binding of the source with its declared type. -/
def declareSource (at_ : At Ty) (at' : SPos) (x : String) : Rd Ty BindMode := do
  let (t, mode) ← need (at_.types.binding at' x) (.untyped s!"the binding {x}")
  declare (binderName x at') t mode
  return mode

/-- Use a whole binding of a type as its class has it [OWN-16]. -/
def takeWhole (at_ : At Ty) (x : String) (t : Ty) : Leaf Ty :=
  .use (wholeOf x) (if at_.inp.tc.copy t then .bare else .move)

/-- The type a declared binding has. -/
def declared (x : String) : Rd Ty Ty := do
  let d ← need ((← get).locals.find? (·.1 == x)) (.untyped s!"the binding {x}")
  return d.2.1

/-! ## Calls -/

/-- A reference variable is bound to what an operand names [REF-1, REF-4]. -/
def form (r : String) (p : RPlace Ty) : Rd Ty Unit := do
  match p.steps.getLast? with
  | some (.range _ lo hi) => emit (.formRange r { p with steps := p.steps.dropLast } lo hi)
  | some (.keys i) =>
    let ks ← need ((← get).selections.find? (·.1 == i)) (.form "a selection of no key set")
    emit (.formEntries r { p with steps := p.steps.dropLast } ks.2 i)
  | _ => emit (.formRef r p)

/-- An argument of a call. -/
def argOf : Operand Ty → Arg Ty
  | .val l => .own l
  | .ref p => .ref p

/-- A direct entries borrow has the same selector as one first bound
to a variable. Only formEntries introduces a resolved keys step. Give
each such argument its own reference at this point, so the transfer
and the substituted writes both use the captured selection. -/
def callArguments (at_ : At Ty) (as : List Tree) : Rd Ty (List (Arg Ty)) := do
  as.zipIdx.mapM fun (a, index) => do
    let op ← atomOf at_ (fuelOf a) a
    if let .ref p := op then
      if let some (.keys _) := p.steps.getLast? then
        let (t, _) ← need (at_.types.atom at_.pos (at_.source a)) (.untyped "an entries argument")
        let x := hiddenName s!"entries{at_.phase}.{index}" at_.pos
        declare x t .ref
        form x p
        return .ref ⟨.binding x, [.deref]⟩
    return argOf op

/-- The written paths of a call are its callee's row's, with the arguments'
places for its parameters (`Ev.calledRow`); an update's target is no argument
of its event. -/
def writesOf (cb : Body Ty) (args : List (Arg Ty)) (off : Nat) : List (RPlace Ty) :=
  (substRow cb args off).filterMap fun (_, k, p) => if k == .writes then some p else none

/-- The callee of a name, by its number, with its signature. -/
def calleeOf (at_ : At Ty) (name : String) : Rd Ty (Nat × Body Ty) := do
  let i ← need (at_.inp.index name) (.callee name)
  let (_, b) ← need at_.inp.sigs[i]? (.callee name)
  return (i, b)

/-- The signature whose row says what the call an expression is writes: that of
the formal it goes through, or else `own`, the callee's [FN-5]. -/
def judgedOf (at_ : At Ty) (e : Tree) (own : Body Ty) : Rd Ty (Body Ty) := do
  let offset := ((e.kids.head?.bind fun c => c.kids.find? (·.prod == "callee")).bind fun c =>
    c.tokens.head?).map (·.start)
  match offset.bind (at_.inp.formal at_.f.name) with
  | some name =>
    let (i, formal) ← calleeOf at_ name
    modify fun m => { m with formalRow := some i }
    return formal
  | none => return own

/-- A read or atomic update implies its spelling. Where the operand was
written otherwise, keep its actual use for chapter 7 to judge [OWN-16].
A destructuring with no destinations applies useLeaf without binding a name. -/
def checkUse (at_ : At Ty) (p : RPlace Ty) (t : Ty) (sp : Spell) : Rd Ty Unit := do
  if at_.inp.tc.copy t == (sp == .move) then emit (.destructure (.use p sp) [] [])

/-- A value saved after the other operands are evaluated. Each use is
judged at its evaluation, before the result bindings are written. -/
def ready (at_ : At Ty) (t : Ty) (s : Src Ty) : Rd Ty (Src Ty) := do
  if s.leaves.all (fun | .lit _ => true | .use .. => false) then return s
  let (_, sig) ← calleeOf at_ at_.f.name
  let m ← get
  let b := { sig with locals := m.locals, consts := m.consts }
  for l in s.leaves do
    if let .use p .bare := l then
      -- A saved result can name a local of an earlier row, such as #list0.
      -- Its spelling affects no edge and is checked in the ordered pass.
      unless m.edgesOnly do
        let u ← need (b.placeTy at_.inp.tc p) (.untyped "a saved operand")
        checkUse at_ p u .bare
    spend (.val l)
  return .op t []

/-- The values of a result list as its bindings save them. The rows evaluate
every operand before they write the first binding [GRAM-13], so the first saved
value is an operation over all the operands, and the others take none. Each use
is judged there, and an owner it consumes needs no type of its own event. -/
def readyAll (at_ : At Ty) (values : List (Src Ty × Ty)) : Rd Ty (List (Src Ty)) := do
  let used := (values.flatMap (·.1.leaves)).filter fun | .lit _ => false | .use .. => true
  let (_, sig) ← calleeOf at_ at_.f.name
  let m ← get
  let b := { sig with locals := m.locals, consts := m.consts }
  for l in used do
    if let .use p .bare := l then
      -- A saved result can name a local of an earlier row, such as #list0.
      -- Its spelling affects no edge and is checked in the ordered pass.
      unless m.edgesOnly do
        let u ← need (b.placeTy at_.inp.tc p) (.untyped "a saved operand")
        checkUse at_ p u .bare
  return values.zipIdx.map fun ((s, t), i) =>
    if i == 0 && !used.isEmpty then .op t used
    else if s.leaves.all (fun | .lit _ => true | .use .. => false) then s else .op t []

/-- The call `e` of the function `name` at the end of the node, its results
written to `dests`. -/
def call (at_ : At Ty) (e : Tree) (name : String) (as : List Tree) (dests : List String) (tail : Bool := false) :
    Rd Ty Unit := do
  let (i, cb) ← calleeOf at_ name
  let args ← callArguments at_ as
  emit (.call i args (writesOf (← judgedOf at_ e cb) args 0) dests tail)

/-- What a call position holds: a call of a function of the source or of an
instance with no source body, or an object operation. -/
inductive Position where
  | source (g : SourceFn) (args : List Tree)
  | instance_ (t : CallTarget) (args : List Tree)
  | object (op : ObjectOp) (args : List Tree)
  | plain

/-- What stands at a call position (`evalThen`). -/
def positionOf (at_ : At Ty) (e : Tree) : Position :=
  match callOf at_.inp.prm at_.inp.src e, objectOf at_.inp.prm at_.inp.src e with
  | some (g, as), _ => .source g (as.map (·.2))
  | none, some (op, as) => .object op as
  | none, none =>
    match instanceOf? at_.inp.prm at_.inp.src at_.f.name none e with
    | some (t, as) => .instance_ t as
    | none => .plain

/-- An object's creation or a further handle, bound to `x` [EXEC-2]. -/
def makeObject (at_ : At Ty) (op : ObjectOp) (as : List Tree) (x : String) : Rd Ty Unit := do
  let [a] := as | throw (.form "an object's creation or share with other than one argument")
  match op, ← atomOf at_ (fuelOf a) a with
  | .create .., .val l =>
    -- A held operand is no atom of the source; its binding has the type.
    let hidden := match l with
      | .use ⟨.binding y, []⟩ _ => if a.tokens.any (·.text.startsWith "#") then some y else none
      | _ => none
    let t ← match hidden with
      | some y => declared y
      | none => (·.1) <$> need (at_.types.atom at_.pos (at_.source a)) (.untyped "an object's content")
    emit (.share x (.leaf l) t)
  | .share, .ref p => emit (.handle x p)
  | _, _ => throw (.form "an object operation of another argument")

/-- Evaluate what stands at a call position into the binding `x`. The answer
tells whether the operation has ended its step; a plain expression has not
been read. -/
def intoBinding (at_ : At Ty) (e : Tree) (x : String) : Rd Ty Bool := do
  match positionOf at_ e with
  | .source g as => call at_ e g.name as [x]; return true
  | .instance_ t as => call at_ e t.name as [x]; return true
  | .object op as => makeObject at_ op as x; return true
  | .plain => return false

/-- Evaluate what stands at a call position, going on at phase 1 where it is a
call or an object operation (`evalThen`), whose result the hidden binding
holds. -/
def evalThen (at_ : At Ty) (e : Tree) (plain : Rd Ty Unit) : Rd Ty Unit := do
  match positionOf at_ e with
  | .plain => plain
  | _ =>
    declare at_.result (← at_.exprTy e) .own
    let _ ← intoBinding at_ e at_.result
    goAt at_.pos 1

/-- The value of phase 1, taken back out of its binding. -/
def resumed (at_ : At Ty) : Rd Ty (Leaf Ty × Ty) := do
  let e ← need (rowExprs at_.stmt).head? (.form "a result of no expression")
  let t ← match at_.types.expr at_.pos (at_.source e) with
    | some (t, _) => pure t
    | none => declared at_.result
  return (takeWhole at_ at_.result t, t)

/-! ## References and stores -/

/-- The name of a reference written where a value stands. -/
def refName (p : RPlace Ty) : String :=
  match p.root with
  | .binding x | .refParam x | .state x | .constant x => x

/-- Bind `x`, which the source declares at `at'` or the rows hide, to a
value. -/
def bindValue (x : String) (mode : BindMode) : Value Ty → Rd Ty Unit
  | .src s => emit (.init x s)
  | .ref p => if mode == .ref then form x p else emit (.storeRef (refName p) (wholeOf x))
  | .swap p q => do
    emit (.swap p q)
    emit (.init x (.leaf (.lit .unit)))
  | .stored r => emit (.storeRef (refName r) (wholeOf x))

/-! ## Tests -/

/-- The operands a test reads. A test of a place is a branch on it; one that
computes its value reads its operands alone, and the row chooses by the value
it computed. -/
def testValue (at_ : At Ty) (e : Tree) : Rd Ty Unit := do
  match e.kids with
  | [.node "atom" ak] =>
    match ← atomOf at_ (fuelOf e) (.node "atom" ak) with
    | .val (.use p .bare) => emit (.branch p)
    | o => spend o
  | _ => spendAll at_ (operandsOf e)

/-- The edges of a conditional [GRAM-13]. -/
def branches (at_ : At Ty) (established : List String) : Rd Ty Unit := do
  finish [← choice at_ established 0, ← choice at_ established 1]

/-- What a match tests: a place reached through a reference, which stays where
it is; an operand, which an arm takes; or a value no place holds. -/
inductive Scrutinee (Ty : Type) where
  | through (p : RPlace Ty)
  | operand (l : Leaf Ty)
  | value

/-- The variant an arm names, with its number and its fields. -/
def armVariant (at_ : At Ty) (t : Ty) (arm : Tree) : Rd Ty (Option (Nat × List String)) :=
  match firstLeaf? arm.kids with
  | some x =>
    if x.shape == .upper then some <$> need (at_.types.variant t x.text) (.untyped s!"the variant {x.text}")
    else return none
  | none => return none

/-- The fields a pattern binds, by number, and those it leaves out. -/
def patternOf (fields : List String) (binds : List (String × String)) : Rd Ty (List (String × Nat) × List Nat) := do
  let bs ← binds.mapM fun (fld, b) => do
    return (b, ← need (indexIn fld fields) (.untyped s!"the field {fld}"))
  return (bs, (List.range fields.length).filter fun i => !bs.any (·.2 == i))

/-- The edges of a match [OWN-13]: straight to an arm that takes nothing, else
through the node that takes the arm's payload. -/
def arms (at_ : At Ty) (established : List String) (s : Scrutinee Ty) (t : Ty)
    (temporary : List String := []) : Rd Ty Unit := do
  let consumes := match s with
    | .operand (.use _ .move) => true
    | _ => false
  let first := (← get).done.length
  let as := armsOf at_.stmt
  let mut next : List Next := []
  let mut parts : List (Rd Ty Unit) := []
  for (arm, k) in as.zipIdx do
    let binds := armBinders arm
    if !consumes && binds.isEmpty && temporary.isEmpty then next := next ++ [← choice at_ established k]
    else
      let blk := at_.pos ++ [k]
      next := next ++ [.part (first + 1 + parts.length)]
      parts := parts ++ [do
        let (v, fields) ← need (← armVariant at_ t arm) (.form "an arm of no variant that takes a value")
        let (bs, cov) ← patternOf fields binds
        let bs ← bs.mapM fun (x, i) => do
          let _ ← declareSource at_ blk x
          return (binderName x blk, i)
        match s with
        | .through p => emit (.selectRef p v bs)
        | .operand l => emit (.select l v bs cov)
        | .value => throw (.form "an arm that binds a part of a value no place holds")
        if !temporary.isEmpty || (consumes && !cov.isEmpty) then emit (ends temporary)
        finish [← choice at_ ((boundIn at_.stmt k blk).map (·.2) ++ established) k]]
  finish next
  parts.forM id

/-- Hold a computed enum once across dispatch. Each outcome takes it at
its own type and ends the temporary before continuing [OWN-13, ERR-3]. -/
def holdEnum (at_ : At Ty) (t : Ty) (s : Src Ty) : Rd Ty (Leaf Ty) := do
  declare at_.result t .own
  emit (.init at_.result s)
  return takeWhole at_ at_.result t

/-- A match's scrutinee (`matchOn`), with its type. -/
def scrutinee (at_ : At Ty) (e : Tree) : Rd Ty Unit := do
  match scrutineeThrough? e with
  | some p =>
    let q ← placeOf at_ (fuelOf p) p
    emit (.read q)
    let (t, _) ← at_.placeTy p (p.kids.length - 1)
    arms at_ [] (.through q) t
  | none => evalThen at_ e do
    let t ← match e.kids with
      | [.node "atom" [.leaf _, .node _ [.node "pbase" [.leaf x]]]] =>
        if x.text.startsWith "#" then
          (match at_.scope.lookup x.text with
           | some y => declared y
           | none => throw (.untyped "a scrutinee"))
        else at_.exprTy e
      | _ => at_.exprTy e
    match e.kids with
    | [.node "atom" ak] =>
      match ← atomOf at_ (fuelOf e) (.node "atom" ak) with
      | .val (.use p sp) =>
        checkUse at_ p t sp
        emit (.read p)
        -- Integer arms have no variant. The dispatch itself copies the integer.
        if (at_.inp.tc.variants t).isEmpty then arms at_ [] .value t
        else arms at_ [] (.operand (.use p sp)) t
      | .val (.lit _) => arms at_ [] .value t
      | .ref _ => throw (.form "a scrutinee that is a reference its expression does not form")
    | _ =>
      if !(at_.inp.tc.variants t).isEmpty &&
          (!at_.inp.tc.copy t || (armsOf at_.stmt).any fun a => !(armBinders a).isEmpty) then
        let .src src ← valueOf at_ e | throw (.form "a match on a non-value")
        let l ← holdEnum at_ t src
        arms at_ [] (.operand l) t [at_.result]
      else
        spendAll at_ (operandsOf e)
        arms at_ [] .value t

/-! ## Returns -/

/-- The bindings that hold a return's values while its scopes end. -/
def At.kept (at_ : At Ty) : List String :=
  (List.range at_.f.results.length).map fun i => hiddenName s!"ret{i}" at_.pos

/-- The types a function declares for its results. -/
def At.results (at_ : At Ty) : Rd Ty (List Ty) := do
  let (_, b) ← calleeOf at_ at_.f.name
  return b.results

/-- The operands that take the kept values back. -/
def At.keptBack (at_ : At Ty) : Rd Ty (List (Src Ty)) := do
  return (at_.kept.zip (← at_.results)).map fun (x, t) => .leaf (takeWhole at_ x t)

/-- The bindings a return ends (`returnScope`). -/
def At.ending (at_ : At Ty) : List String :=
  returnScope at_.inp.info at_.f at_.stmt at_.pos at_.phase
    (takenAt at_.inp.prm at_.inp.src at_.f.name at_.f.body at_.stmt at_.pos at_.phase)

/-- End the scopes of a return whose values are kept, and return them at
phase 4. -/
def leave (at_ : At Ty) (direct : List (Ev Ty)) : Rd Ty Unit := do
  let gone := at_.ending
  if !gone.isEmpty then emit (ends gone)
  finish [.point at_.pos 4] (direct := some direct)

/-- A return of values (`returnWith`). It is read as one that keeps its
values, and `Draft.direct` holds the events of one that owes no release. -/
def returnWith (at_ : At Ty) (values : List (Src Ty)) (established : List String := []) : Rd Ty Unit := do
  let ts ← at_.results
  if values.length != at_.kept.length || ts.length != values.length then
    throw (.form "a return of another number of values than its function declares")
  let before := (← get).evs
  let written ← if values.length == 1 then pure values else readyAll at_ (values.zip ts)
  for ((x, t), s) in (at_.kept.zip ts).zip written do
    declare x t .own
    emit (.init x s)
  routeReturn at_.f.body at_.pos
    (fun ph => go at_ (some ((at_.pos, ph), [])) established)
    (fun ph => goAt at_.pos ph)
    (leave at_ (before ++ [.ret values none]))

/-- The value of an expression that a return gives. -/
def returned (at_ : At Ty) (v : Value Ty) : Rd Ty (Option (Src Ty)) :=
  match v with
  | .src s => return some s
  | .ref p => do
    emit (.ret [] (some p))
    finish []
    return none
  | .swap p q => do
    emit (.swap p q)
    return some (.leaf (.lit .unit))
  | .stored r => do
    emit (.storeRef (refName r) (wholeOf (hiddenName "ret0" at_.pos)))
    emit (.ret [] none)
    finish []
    return none

/-- A guaranteed self-tail transfer (`tailRow`): the call and the end of every
scope are one node, which has no successor [FN-10]. -/
def tailCall (at_ : At Ty) (e : Tree) (as : List Tree) : Rd Ty Unit := do
  call at_ e at_.f.name as [] (tail := true)
  emit (ends (pointScopeBy at_.inp.info at_.f at_.pos at_.phase))
  finish []

/-- The outcomes of a propagation [ERR-3]: its success binds the payload and
goes on, and its failure is returned, each in a node of its own. -/
def outcomes (at_ : At Ty) (x : String) (l : Leaf Ty) (t : Ty) (taken : List String)
    (temporary : List String := []) : Rd Ty Unit := do
  let n := (← get).done.length
  finish [.part (n + 1), .part (n + 2)]
  -- The success is the variant whose payload the binding takes.
  let (xt, _) ← need (at_.types.binding at_.pos x) (.untyped s!"the binding {x}")
  let ok ← need (at_.types.variant t "Ok") (.untyped "a propagation's success")
  declare (binderName x at_.pos) xt .own
  emit (.select l ok.1 [(binderName x at_.pos, 0)] [])
  go at_ at_.next taken temporary
  let r ← need (← at_.results).head? (.form "a propagation in a function of no result")
  returnWith at_ [.op r [l]] taken

/-! ## Assignments -/

/-- The value of an assignment's right side is stored at its target, which is
located after it [SET-1]. An assignment to a reference variable rebinds it
[REF-1]. The edge owes the release of a value the target displaces [WIN-4]. -/
def store (at_ : At Ty) (v : Value Ty) (taken : List String := []) : Rd Ty Unit := do
  let target ← need (at_.stmt.kids.find? (·.prod == "place")) (.form "an assignment with no target")
  match v with
  | .src s =>
    let p ← placeOf at_ (fuelOf target) target
    emit (.assign p s)
  | .ref q =>
    let p ← placeOf at_ (fuelOf target) target
    match p.root, p.steps with
    | .binding r, [] => form r q
    | _, _ => emit (.storeRef (refName q) p)
  | .swap p q =>
    emit (.swap p q)
    let p ← placeOf at_ (fuelOf target) target
    emit (.assign p (.leaf (.lit .unit)))
  | .stored r =>
    let p ← placeOf at_ (fuelOf target) target
    emit (.storeRef (refName r) p)
  go at_ at_.next taken (owes := true)

/-- The value of an assignment has read its operands when its target is
located. -/
def assigned (at_ : At Ty) (e : Tree) : Rd Ty Unit := do store at_ (← valueOf at_ e)

/-- An in-place update by the call `e` [OP-12]: the target is located and its
value taken, then the other arguments are evaluated. -/
def update (at_ : At Ty) (e : Tree) (name : String) (place : Tree) (moves : Bool) (rest : List Tree) : Rd Ty Unit := do
  let (i, cb) ← calleeOf at_ name
  let p ← placeOf at_ (fuelOf place) place
  let (t, _) ← at_.placeTy place (place.kids.length - 1)
  let sp : Spell := if moves then .move else .bare
  checkUse at_ p t sp
  let args ← callArguments at_ rest
  emit (.update p i args (writesOf (← judgedOf at_ e cb) args 1))
  resume at_ at_.next

/-! ## Starts and atomic statements -/

/-- A starting call's function and arguments, if an expression is one
[WAIT-3]. -/
def startOf (at_ : At Ty) (e : Tree) : Option (String × List Tree) :=
  match spawnOf at_.inp.prm at_.inp.src e with
  | some (g, as) => some (g.name, as.map (·.2))
  | none => (instanceOf? at_.inp.prm at_.inp.src at_.f.name (some "spawn") e).map fun (t, as) => (t.name, as)

/-- A starting call. -/
def start (at_ : At Ty) (name : String) (as : List Tree) (dest : Option String) : Rd Ty Unit := do
  let (i, _) ← calleeOf at_ name
  emit (.start i (← leavesOf at_ as) dest)

/-- The places a guard reads. Its reads are the statement's, not its row's, so
none of them has an event before it. -/
def guardReads (at_ : At Ty) (g : Tree) : Rd Ty (List (RPlace Ty)) := do
  match positionOf at_ g with
  | .plain => pure ()
  | _ => throw .guardCall
  match g.kids with
  | [.node "call" ck] =>
    match resolveCall at_.inp.prm at_.inp.src (.node "call" ck) with
    | .operation _ | .construction .. => pure ()
    | _ => throw .guardCall
  | _ => pure ()
  let os ← atomsOf at_ (operandsOf g)
  return os.filterMap fun
    | .val (.use p _) => some p
    | .val (.lit _) => none
    | .ref p => some p

/-- Read authority before analyzing the body's events. This does not ask
for the writes obtained from that analysis. -/
def Inputs.externalSettling (inp : Inputs Ty) (pt : SourcePt) (i : Nat) : Option Bool := do
  if ← inp.prm.readOnlyTarget inp.src pt i then return false
  if !(← inp.prm.settles inp.src pt i) then return false
  let (writer, owner) ← inp.atomicModules pt.fn pt.pos i
  return writer != owner

/-- An atomic statement's begin: its handles in the order written, the first
that may write its target, and its guard, read through the bindings of its
block [SHARE-2]. -/
def beginAtomic (at_ : At Ty) : Rd Ty Unit := do
  let targets := atomicTargets at_.stmt
  let pt : SourcePt := { fn := at_.f.name, pos := at_.pos, phase := at_.phase }
  let (k, _) ← match atomicChoice at_.inp.prm at_.inp.src pt targets.length with
    | .ok r => pure r
    | .error why => throw (.untyped why)
  let blk := at_.pos ++ [0]
  let named ← targets.mapM fun (x, p) => do
    let _ ← declareSource at_ blk x
    return (binderName x blk, ← placeOf at_ (fuelOf p) p)
  let guard ← match atomicGuard? at_.stmt with
    | some g => guardReads { at_ with scope := boundIn at_.stmt 0 blk ++ at_.scope } g
    | none => pure []
  let (x, h) ← need named[k]? (.form "an atomic statement that names no handle")
  let restrictions ← named.zipIdx.mapM fun ((name, _), i) => do
    let outside ← need (at_.inp.externalSettling pt i) (.untyped "atomic binding authority")
    return if outside then some name else none
  emit (.atomicBegin x h { guard, beside := named.eraseIdx k, before := k,
                            externalSettling := restrictions.filterMap id })
  let ((q, ph), passed) ← need (enterWith at_.f.body at_.pos 0) noEdge
  goAt q ph passed

/-- The binding of the target of the atomic statement at a position. -/
def targetAt (at_ : At Ty) (a : SPos) : Rd Ty String := do
  let s ← need (stmtAt at_.f.body a) (.form "an end of no atomic statement")
  let targets := atomicTargets s.stmt
  match atomicChoice at_.inp.prm at_.inp.src { fn := at_.f.name, pos := a } targets.length with
  | .ok (k, _) => return binderName ((targets[k]?).map (·.1) |>.getD "") (a ++ [0])
  | .error why => throw (.untyped why)

/-! ## The statements -/

/-- A `let` at phases 0 and 1. -/
def letNodes (at_ : At Ty) : Rd Ty Unit := do
  let s := at_.stmt
  let expr? := fun (n : Tree) => n.kids.find? (·.prod == "expr")
  let taken := takenNames at_.inp.prm at_.inp.src at_.f.name s at_.pos
  let name := fun (x : String) => binderName x at_.pos
  match formOf s, valueForm? s with
  | some (_, "tuple"), _ =>
    let c ← need (s.kids.find? (·.prod == "call")) (.form "a result list bound from no call")
    let e := Tree.node "expr" [c]
    let xs := bindsAfter s
    match positionOf at_ e with
    | .source g as =>
      if at_.phase == 0 then
        xs.forM fun x => do let _ ← declareSource at_ at_.pos x
        call at_ e g.name as (xs.map name)
        resume at_ at_.next
      else go at_ at_.next
    | .instance_ t as =>
      let (_, cb) ← calleeOf at_ t.name
      let r ← need cb.results.head? (.form "a result list of no result")
      if at_.phase == 0 then
        declare at_.result r .own
        call at_ e t.name as [at_.result]
        goAt at_.pos 1
      else
        xs.forM fun x => do let _ ← declareSource at_ at_.pos x
        emit (.destructure (takeWhole at_ at_.result r) (xs.zipIdx.map fun (x, i) => (name x, i)) [])
        go at_ at_.next taken
    | _ => throw (.form "a result list bound from no function")
  | some (_, "destructure"), _ =>
    let p ← need (s.kids.find? (·.prod == "place")) (.form "a destructuring of no place")
    let q ← placeOf at_ (fuelOf p) p
    let t ← if p.tokens.head?.any (·.text.startsWith "#") then
        (match q.root with
         | .binding y => declared y
         | _ => throw (.untyped "a destructured value"))
      else (·.1) <$> at_.placeTy p (p.kids.length - 1)
    let bs ← (armBinders s).mapM fun (fld, b) => do
      let _ ← declareSource at_ at_.pos b
      return (name b, ← need (at_.types.field t fld) (.untyped s!"the field {fld}"))
    let cov := (List.range (at_.inp.tc.fields t).length).filter fun i => !bs.any (·.2 == i)
    let spell : Spell := if hasLeaf s.kids "move" then .move else .bare
    emit (.destructure (.use q spell) bs cov)
    go at_ at_.next (owes := spell == .move && !cov.isEmpty)
  | _, some v =>
    if at_.phase == 0 then
      let c ← need (expr? v) (.form "a value form with no condition")
      if v.prod == "value_if" then
        evalThen at_ c do
          testValue at_ c
          branches at_ []
      else scrutinee at_ c
    else
      let (l, t) ← resumed at_
      if v.prod == "value_if" then
        spendTest l
        branches at_ taken
      else
        spendRead l
        arms at_ taken (.operand l) t
  | _, none =>
    let x ← need (bindsAfter s).head? (.form "a binding of no form")
    match s.kids.find? (·.prod == "ordinary_let_rhs"), s.kids.find? (·.prod == "propagate_let_rhs") with
    | some rhs, _ =>
      if at_.phase == 1 then go at_ at_.next
      else
        let e ← need (expr? rhs) (.form "a binding with no expression")
        let mode ← declareSource at_ at_.pos x
        match startOf at_ e with
        | some (g, as) =>
          start at_ g as (some (name x))
          let ((q, ph), passed) ← need at_.next noEdge
          goAt q ph passed
        | none =>
          if ← intoBinding at_ e (name x) then resume at_ at_.next
          else
            bindValue (name x) mode (← valueOf at_ e)
            go at_ at_.next [] (savedOperandEnds at_.inp.info at_.f at_.pos at_.scope)
    | none, some rhs =>
      let e ← need (expr? rhs) (.form "a propagation with no expression")
      if at_.phase == 0 then
        evalThen at_ e do
          match ← valueOf at_ e with
          | .src (.leaf (.use p sp)) =>
            emit (.read p)
            outcomes at_ x (.use p sp) (← at_.exprTy e) []
          | .src src =>
            let t ← at_.exprTy e
            let l ← holdEnum at_ t src
            outcomes at_ x l t [] [at_.result]
          | _ => throw (.form "a propagation of a non-value")
      else
        let (l, t) ← resumed at_
        spendRead l
        outcomes at_ x l t taken
    | none, none => throw (.form "a binding of no form")
where
  spendTest : Leaf Ty → Rd Ty Unit
    | .use p _ => emit (.branch p)
    | .lit _ => pure ()
  spendRead : Leaf Ty → Rd Ty Unit
    | .use p _ => emit (.read p)
    | .lit _ => pure ()

/-- A counted loop's points [GRAM-13]: its preheader, its header and its
update. -/
def countedNodes (at_ : At Ty) : Rd Ty Unit := do
  let blk := at_.pos ++ [0]
  let x ← need (bindsIn at_.stmt 0).head? (.form "a counted loop without a binding")
  let binder := binderName x blk
  let (t, _) ← need (at_.types.binding blk x) (.untyped s!"the binding {x}")
  let [upper, lower] := countedCaptures at_.pos | throw (.form "a counted loop's captures")
  match at_.phase with
  | 0 =>
    let b ← need (at_.stmt.kids.find? (·.prod == "for_binding")) (.form "a counted loop without a binding")
    let [lo, hi] := b.kids.filter (·.prod == "atom") | throw (.form "a counted loop without two endpoints")
    for y in [lower, upper, binder] do declare y t .own
    let l ← ready at_ t (.leaf (← (← atomOf at_ (fuelOf lo) lo).leaf))
    let h ← ready at_ t (.leaf (← (← atomOf at_ (fuelOf hi) hi).leaf))
    emit (.init lower l)
    emit (.init upper h)
    emit (.init binder (.leaf (.use (wholeOf lower) .bare)))
    goAt at_.pos 2 [.header at_.pos]
  | 2 =>
    emit (.read (wholeOf binder))
    emit (.branch (wholeOf upper))
    finish [← choice at_ [] 0, ← choice at_ [] 1] (counted := some binder)
  | _ =>
    emit (.assign (wholeOf binder) (.op t [.use (wholeOf binder) .bare]))
    emit (ends [])
    goAt at_.pos 2 [.header at_.pos]

/-- The nodes of a point of a statement, after `stmtRow`. -/
def stmtNodes (at_ : At Ty) : Rd Ty Unit := do
  let s := at_.stmt
  let expr? := s.kids.find? (·.prod == "expr")
  let taken := takenNames at_.inp.prm at_.inp.src at_.f.name s at_.pos
  let block := at_.pos.dropLast
  let i := at_.pos.getLast?.getD 0
  let site : Option (String × List Nat × Option Nat) :=
    match spawnBinding? s, blockAt at_.f.body block with
    | some (x, _), some ss =>
      let key := siteKey ss (joinSiteOf at_.f.body block ss i x)
      some (x, joinsAt at_.f.body block ss key, key)
    | _, _ => none
  if leavePhase 0 ≤ at_.phase then
    go at_ (testEdge at_.f.body at_.pos s at_.next (at_.phase - leavePhase 0)) taken
  else match s.prod, at_.phase with
  | _, 4 =>
    emit (.ret (← at_.keptBack) none)
    finish []
  | _, 5 =>
    let (x, chain, _) ← need site (.form "a join point of no binding statement's starting call")
    emit (.joinOne (binderName x at_.pos))
    match chain.dropWhile (· != i) with
    | _ :: j :: _ => goAt (block ++ [j]) 5
    | _ => goAt at_.pos 6
  | _, 6 =>
    let (_, _, key) ← need site (.form "a join point of no binding statement's starting call")
    let ss ← need (blockAt at_.f.body block) (.form "a join in no block")
    go at_ (joinTarget at_.f.body block ss key)
  | _, 7 =>
    emit (.atomicEnd (← targetAt at_ at_.pos))
    goAt at_.pos 8
  | _, 8 => go at_ at_.next
  | _, 9 => leave at_ [.ret (← at_.keptBack) none]
  | _, 12 =>
    let a ← need (atomicAround at_.f.body at_.pos) (.form "an end of no atomic statement")
    emit (.atomicEnd (← targetAt at_ a))
    goAt at_.pos 13
  | "return_stmt", 13 | "let_stmt", 13 => go at_ (some ((at_.pos, if startsWhole at_.f.body then 14 else 9), []))
  | _, 14 =>
    emit .join
    goAt at_.pos 9
  | "let_stmt", _ => letNodes at_
  | "if_stmt", 0 | "value_if", 0 =>
    let c ← need expr? (.form "a conditional with no condition")
    evalThen at_ c do
      testValue at_ c
      branches at_ []
  | "if_stmt", _ | "value_if", _ =>
    let (l, _) ← resumed at_
    letNodes.spendTest l
    branches at_ taken
  | "match_stmt", 0 => scrutinee at_ (← need expr? (.form "a match with no scrutinee"))
  | "match_stmt", _ =>
    let (l, t) ← resumed at_
    letNodes.spendRead l
    arms at_ taken (.operand l) t
  | "set_stmt", ph =>
    match updateOf at_.inp.prm at_.inp.src s, targetUpdateOf? at_.inp.prm at_.inp.src at_.f.name s with
    | some u, _ =>
      if ph == 0 then
        update at_ (← need expr? (.form "an update of no call")) u.fn.name u.place u.moves (u.rest.map (·.2))
      else go at_ at_.next
    | none, some u =>
      if ph == 0 then
        update at_ (← need expr? (.form "an update of no call")) u.target.name u.place u.moves u.rest
      else go at_ at_.next
    | none, none =>
      if ph == 0 then
        let e ← need expr? (.form "an assignment with no right side")
        evalThen at_ e (assigned at_ e)
      else
        let (l, _) ← resumed at_
        store at_ (.src (.leaf l)) taken
  | "expr_stmt", 1 => go at_ at_.next
  | "expr_stmt", 3 =>
    let c ← need s.kids.head? (.form "an expression statement with no call")
    match positionOf at_ (.node "expr" [c]) with
    | .source g _ =>
      go at_ (at_.next.map (stmtContinuation at_.inp.info at_.f at_.pos))
        (own := (List.range g.results.length).map fun i => hiddenName s!"result{i}" at_.pos)
    | _ => throw (.form "the results of no call")
  | "expr_stmt", 15 =>
    emit (ends [at_.result])
    goAt at_.pos 1
  | "expr_stmt", _ =>
    let c ← need s.kids.head? (.form "an expression statement with no call")
    let e := Tree.node "expr" [c]
    match startOf at_ e with
    | some (g, as) =>
      start at_ g as none
      resume at_ at_.next
    | none =>
      match positionOf at_ e with
      | .source g as =>
        match at_.inp.prm.discarded { fn := at_.f.name, pos := at_.pos } g with
        | some _ =>
          let (_, cb) ← calleeOf at_ g.name
          let xs := (List.range g.results.length).map fun i => hiddenName s!"result{i}" at_.pos
          (xs.zip cb.results).forM fun (x, t) => declare x t .own
          call at_ e g.name as xs
          goAt at_.pos discardPhase
        | none =>
          call at_ e g.name as []
          resume at_ at_.next
      | .plain =>
        match ← valueOf at_ e with
        | .swap p q => emit (.swap p q)
        | .src s => s.leaves.forM fun l => spend (.val l)
        | .ref p | .stored p => spend (.ref p)
        go at_ at_.next
      | _ =>
        declare at_.result (← at_.exprTy e) .own
        let _ ← intoBinding at_ e at_.result
        goAt at_.pos 15
  | "return_stmt", ph =>
    let es := s.kids.filter (·.prod == "expr")
    if ph == 0 || ph == 16 then
      match es with
      | [e] =>
        match tailArgs at_.inp.prm at_.inp.src at_.f e with
        | some as =>
          if (atomicAround at_.f.body at_.pos).isSome then throw (.form whyTailInAtomic)
          else if ph == 0 && startsWhole at_.f.body then
            emit .join
            goAt at_.pos 16
          else tailCall at_ e as
        | none => evalThen at_ e do
          match ← returned at_ (← valueOf at_ e) with
          | some v => returnWith at_ [v]
          | none => pure ()
      | _ =>
        let vs ← es.mapM (valueOf at_)
        let srcs ← vs.mapM fun
          | .src s => return s
          | _ => throw (.form "a reference in a result list")
        returnWith at_ srcs
    else if ph == 17 then
      let slots := (List.range es.length).map fun i => s!"#list{i}"
      returnWith at_ ((slots.zip (← at_.results)).map fun (x, t) => .leaf (takeWhole at_ x t))
    else
      let (l, _) ← resumed at_
      returnWith at_ [.leaf l] taken
  | "give_stmt", ph =>
    let (q, x) ← need (enclosingInit at_.f.body at_.pos) (.form "a delivery outside a value initializer")
    let e ← need expr? (.form "a delivery with no expression")
    let target := followingWith at_.f.body q
    if ph == 1 || ph == 13 then go at_ target
    else
      let mode ← declareSource at_ q x
      if ← intoBinding at_ e (binderName x q) then resume at_ target
      else
        bindValue (binderName x q) mode (← valueOf at_ e)
        go at_ target
  | "loop_stmt", _ => go at_ (enterWith at_.f.body at_.pos 0)
  | "for_stmt", _ => countedNodes at_
  | "break_stmt", _ =>
    let q ← need (enclosingLoop at_.f.body at_.pos (labelOf s.kids)) (.form "a break outside its loop")
    go at_ (followingWith at_.f.body q)
  | "continue_stmt", _ =>
    let q ← need (enclosingLoop at_.f.body at_.pos (labelOf s.kids)) (.form "a continue outside its loop")
    if (stmtAt at_.f.body q).map (·.stmt.prod) == some "for_stmt" then go at_ (some ((q, 3), []))
    else go at_ (enterWith at_.f.body q 0)
  | "atomic_stmt", _ => beginAtomic at_
  | _, _ => throw (.form "no row at this point")

/-- The bindings that hold the operands of a statement that moves a part. Each
held binding has one type across the saving and consuming rows. -/
def declareHeld [DecidableEq Ty] (at_ : At Ty) (m : PartMove) : Rd Ty Unit := do
  for (x, a) in m.held do
    let t ← match at_.types.atom at_.pos a with
      | some (t, _) => pure t
      | none =>
        -- The `move` of a destructured place is no atom of the source.
        (match a.kids.getLast? with
         | some p => (·.1) <$> at_.placeTy p (p.kids.length - 1)
         | none => throw (.untyped "a held operand"))
    let y := binderName x at_.pos
    if (← get).locals.any fun d => d.1 == y && d.2.1 != t then
      throw (.form "expressions of a result list that hold values of two types")
    declare y t .own

/-- The first node of a statement that moves a part (`holdRow`): its operands
are held, and what is left of each owner is released [WIN-3]. -/
def holdNode [DecidableEq Ty] (at_ : At Ty) (m : PartMove) (second : Nat) : Rd Ty Unit := do
  declareHeld at_ m
  for (x, a) in m.held do
    emit (.init (binderName x at_.pos) (.leaf (← (← atomOf at_ (fuelOf a) a).leaf)))
  emit (ends [])
  goAt at_.pos second

/-- One expression of a result list that holds a call or makes a handle
(`listRow`). -/
def listNode (at_ : At Ty) (es : List Tree) (i : Nat) (e : Tree) : Rd Ty Unit := do
  let x := s!"#list{i}"
  let t ← need (← at_.results)[i]? (.form "a result list of another length")
  declare x t .own
  if !(← intoBinding at_ e x) then bindValue x .own (← valueOf at_ e)
  goAt at_.pos (afterListed es.length i)

/-- The nodes of the source that the second row's nodes stand for: the
expressions, and the places of their operands. -/
def rewritten (s : Tree) (m : PartMove) : List (Tree × Tree) :=
  let olds := rowExprs s
  let news := rowExprs m.stmt
  let place := fun (a : Tree) => match a.kids with
    | [.node "borrow_expr" [_, p]] => p
    | _ => a
  news.zip olds ++ (news.zip olds).flatMap fun (n, o) =>
    let as := (operandsOf n).zip (operandsOf o)
    as ++ as.map fun (a, b) => (place a, place b)

/-- The nodes of a point of a function, after `sourceRowWith`. -/
def pointNodes [DecidableEq Ty] (inp : Inputs Ty) (f : SourceFn) (types : BodyTypes Ty) (pos : SPos) (phase : Nat) : Rd Ty Unit := do
  let pi ← need (inp.info f pos) noEdge
  let at_ : At Ty := { inp, f, types, pos, phase, stmt := pi.stmt, scope := pi.scope, next := pi.next }
  match listStage? inp.prm inp.src f.name pi.stmt phase with
  | some (es, i, second) =>
    let e ← need es[i]? (.form "a result list's stage past its expressions")
    let s := Tree.node "return_stmt" [e]
    let item := listedItem pi.scope i e
    match item.move? with
    | none => listNode at_ es i e
    | some m =>
      if second then
        declareHeld at_ (item.saving m)
        listNode { at_ with scope := item.names pos m ++ pi.scope, written := rewritten s m } es i (item.evaluated m)
      else holdNode at_ (item.saving m) item.resume
  | none =>
    match statementMove? inp.prm inp.src f.name pi.scope pi.stmt with
    | none => stmtNodes at_
    | some m =>
      if phase = 0 then holdNode at_ m afterPartMove
      else
        declareHeld at_ m
        stmtNodes { at_ with
          phase := if phase = afterPartMove then 0 else phase
          stmt := m.stmt
          scope := m.names pos ++ pi.scope
          written := rewritten pi.stmt m }

end Kernel.ReadBodies
