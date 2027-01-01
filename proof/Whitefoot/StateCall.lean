module

public import Whitefoot.StateJoin
public import Whitefoot.RelStatements

/-!
# The facts a call gives (CALL-6)

At delivery [CALL-6] the call's writes give each written root a
new version, the call's result is a value of its own unless an operation
table row gives it [STATE-3], and each postcondition
the call's route selects holds as a fact, read over the arguments' values
before the call, the results, and each written referent's new version. A
contract whose postconditions of one route contradict its requirements while
its requirements alone do not rejects at its function's declaration.
-/

@[expose] public section


namespace Kernel

/-- A by-value argument's source place or one of its offset reads.
L6 gives these at the evaluation of the argument. Only the source
of a move has consumes set. A temporary can have no source place. -/
structure ValueAccess where
  argument : String
  root : String
  path : SPath
  consumes : Bool := false

/-- What a call is given: its callee, the callee's contract with its block's
definitions substituted, each parameter passed by value with the caller's
value it receives, each reference parameter with the caller's reference
value, the name of the call's result with its type, the
place context REL-3's rows read of the callee, from which the type invariants
it gives as postconditions come, and the call's site, which names what the
call makes. -/
structure CallInfo (σ : StateSetting) where
  callee : String
  contract : Contract
  values : List (String × String)
  refs : List (String × String) := []
  valueAccesses : List ValueAccess := []
  result : String
  resultTy : σ.Ty
  ctx : PlaceCtx σ.toRelSetting := {}
  site : String

/-- What the part of a window an entry of a function's row names stands for at
a call that runs the function's body. One `last` stands for every slot the
body's successive removals reach, and one `next` for every slot its successive
appends do [WIN-2, EFF-2], so the call can write any filled slot under the one
and any free slot under the other. OWN-7 gives the two the answers of `filled`
and `free` beside an index, a range and a page. -/
def reachedPart (p : String) : String :=
  if p == "last" then "filled" else if p == "next" then "free" else p

/-- An entry with the part its function's body can reach. -/
def RowRegion.reached (r : RowRegion) : RowRegion :=
  match r.selection with
  | .window p => { r with selection := .window (reachedPart p) }
  | _ => r

/-- Resolve each position exactly once, in the caller before the call.
A formal absent from the value arguments cannot identify a write. A window part
of a body's row stands for the slots the body can reach (`reachedPart`). An
operation table row takes or fills one slot, which its part names. -/
def CallInfo.actualWrite {σ : StateSetting} (info : CallInfo σ) (canon : String → String)
    (w : String × RowRegion) : Option (String × RowRegion) := do
  let r ← info.refs.lookup w.1
  let pos := fun x => (info.values.lookup x).map canon
  let steps := fun (path : SPath) => path.mapM fun step => match step with
    | .index x => (pos x).map SStep.index
    | s => some s
  let path ← steps w.2.path
  let suffix ← steps w.2.suffix
  let selection ← match w.2.selection with
    | .interval lo hi => do pure (SRowSelection.interval (← pos lo) (← pos hi))
    | .page i => (pos i).map SRowSelection.page
    | .segment i => (pos i).map SRowSelection.segment
    | .window p => some (.window (if (σ.rowOp info.callee).isSome then p else reachedPart p))
    | s => some s
  return (canon r, { path, selection, suffix })

-- spec CALL-6 cf24398f5de6bfe1
/-- The call's writes: the entries its callee's row writes, with the actual
paths substituted [EFF-5]: each entry's reference parameter is the caller's
reference value it receives, whose every path the entry's path extends. An
effect path grants no write that the ownership rules do not admit [SET-1],
which part L4 judges. -/
def callWrites (σ : StateSetting) (info : CallInfo σ) (canon : String → String := id) :
    List (String × RowRegion) :=
  (σ.rowWrites info.callee).filterMap (info.actualWrite canon)

/-- The places the call changes: those of its callee (`rowChanges`), with the
actual paths substituted as for its writes [STATE-3, EFF-5]. A loop's header
takes these. The state after the call gives every place the call writes a
value of its own (`callWritten`), or what the operation table row gives there
(`callValued`), a changed place or not. -/
def callChanges (σ : StateSetting) (info : CallInfo σ) (canon : String → String := id) :
    List (String × RowRegion) :=
  (σ.rowChanges info.callee).filterMap (info.actualWrite canon)

/-- The place context a callee's postconditions are formed in at the call:
its parameters, and the result binder at the call's result type. -/
def CallInfo.returnCtx {σ : StateSetting} (info : CallInfo σ) : PlaceCtx σ.toRelSetting :=
  { info.ctx with results := [(info.contract.result, info.resultTy)] }

/-- The type invariants the continuation adds: for each REL-3 gives as a
postcondition, its clause with the binder replaced by the result, or by the
referent of a written reference parameter. The clause is formed where its
type declares it (`CallInfo.clausesFormed`), and replacing the binder can
make it larger than a relation as written may be. A range parameter's
referent is the vector of its elements, so the clause reads them and its
length as a written postcondition does. -/
def CallInfo.carriedPosts {σ : StateSetting} (info : CallInfo σ) : List Stated :=
  ((invariantPositions σ.toRelSetting info.ctx).filter (·.2.2 == .postcondition)).map fun (x, c, _) =>
    (σ.carriedClause c).2.substMany
      [((σ.carriedClause c).1, if x == info.contract.result then Term.name x else .deref (.name x))]

-- spec REL-3 4a404f549b5621e9
/-- What each exit of a function's body owes for the type invariants REL-3
gives as postconditions: each clause a call's continuation adds
(`CallInfo.carriedPosts`), which has no route, so every exit owes it. `info`
is what a call of the function is given. A function whose definition the
build supplies gives none (`invariantPositions`), so it owes none. -/
def invariantsOwedAtExit {σ : StateSetting} (info : CallInfo σ) : List Obligation :=
  info.carriedPosts.zipIdx.map fun (s, i) => Obligation.holds .typeInvariant i s none

/-- The clauses the continuation adds as facts, each with the variant its
route names: the written postconditions, then the type invariants. -/
def CallInfo.returnClauses {σ : StateSetting} (info : CallInfo σ) : List (Stated × Option String) :=
  info.contract.ensures.map (Ensures.atResult info.contract.result) ++
    info.carriedPosts.map fun s => (s, none)

/-- The version name for a substituted write in the call's row [CALL-6]. -/
def CallInfo.writeName {σ : StateSetting} (info : CallInfo σ) (i : Nat) : String :=
  s!"{info.site} write {i}"

/-- The state after the call's writes: each entry of its row, substituted,
written through the caller's reference it receives [STATE-3]. Every entry
selects its places in the versions before the call, whatever the entries
before it wrote [EFF-5]. -/
def callWritten (σ : StateSetting) (st : State σ) (info : CallInfo σ) : State σ :=
  let roots := st.roots
  let locs := st.locationsOf
  (callWrites σ info st.canon).zipIdx.foldl (fun (st : State σ) ((r, row), i) =>
    st.writeThrough r (st.targetsOf st.nodes.length r) (row.path ++ row.suffix) .effect
      (info.writeName i) { locs, entry := some (row, roots) }) st

/-- The call as one of the operation table row `op`: its operands in the
order of its parameters, each a value or a reference by its paths in the state
before the call, with the versions their roots have there [EFF-5]. -/
def tableCall {σ : StateSetting} (st : State σ) (info : CallInfo σ) (op : String) : TableCall :=
  { callee := info.callee, op, operands := info.contract.params.filterMap fun x =>
      match info.refs.lookup x with
      | some r =>
        let r := st.canon r
        some (.ref ((st.targetsOf st.nodes.length r).filterMap fun t =>
          (st.rootVer t.root).map fun before => { target := t, src := st.writeSource (st.locationsOf t) t.root r, before }))
      | none => (info.values.lookup x).map fun y => .value (st.canon y) }

/-- Each path of each reference operand, with the operand's position among
the reference operands. -/
def TableCall.windows (c : TableCall) : List (Nat × TableTarget) :=
  (c.operands.filterMap fun
    | .ref ts => some ts
    | .value _ => none).zipIdx.flatMap fun (ts, k) => ts.map fun t => (k, t)

/-- The state with the window one path names holding what the row gives. -/
def storedStep {σ : StateSetting} (site : String) (c : TableCall) (st : State σ) (x : Nat × TableTarget) : State σ :=
  match st.rootVer x.2.src.root with
  | some old =>
    match st.tyOf old with
    | some ty =>
      let ver := st.unused s!"{site} row {x.1}"
      (st.addNode ver (.ver (.stored old c x.1 x.2)) ty).setRoot x.2.src.root ver
    | none => st
  | none => st

-- spec STATE-3 18d539ec46601c5f
/-- The state after the call's writes, with the values an operation table row
gives them. A call of a function that is no row's record leaves every written
place a value of its own (`callWritten`). A row's call then gives each window
it is passed what the row's Result value and Result facts cells give there
after the call, read in the versions before the call [STATE-3, OP-17]. The
row's own function gives them (`StateSetting.rowStored`), so nothing here says
which places a row keeps, moves or fills. -/
def callValued (σ : StateSetting) (st : State σ) (info : CallInfo σ) : State σ :=
  match σ.rowOp info.callee with
  | some op =>
    let c := tableCall st info op
    c.windows.foldl (storedStep info.site c) (callWritten σ st info)
  | none => callWritten σ st info

-- spec STATE-3 18d539ec46601c5f
/-- The call's result: what an operation table row's Result value cell or a
construction gives, and otherwise a value of its own [STATE-3, CALL-6, OP-13,
OP-17]. -/
def callResult (σ : StateSetting) (st : State σ) (info : CallInfo σ) : SVal :=
  match σ.rowOp info.callee with
  | some op => .handed (tableCall st info op)
  | none => .own

/-- Collect the reads of the continuation after applying the row. The
pre-call versions belong to this call, independently of the caller's
activation-entry versions. Passing a reference alone requests no read. A
passed name may be an alias, which is no node: the reads use the value it
stands for before the call. -/
def callReadMap (σ : StateSetting) (st : State σ) (info : CallInfo σ) : State σ × ReadMap :=
  let before := st
  let st := callValued σ st info
  let st := st.addValue info.result (callResult σ before info) info.resultTy
  let names := (info.contract.result, info.result) ::
    (info.values ++ info.refs).map fun (p, v) => (p, st.canon v)
  let m : ReadMap :=
    { name := fun y => names.lookup y,
      requests := some (info.returnClauses.flatMap fun p => p.1.readUses),
      shadowed := fun y => info.contract.params.contains y || info.contract.result == y }
  info.refs.foldl (fun (acc : State σ × ReadMap) (p, r) =>
    let (st, m) := acc
    let r := before.canon r
    if m.requests.any (fun us => !(us.any fun u => u.root == p && u.selection.isSome)) then acc
    else
      match before.singleTarget r with
      | some t =>
        let old := (before.rootVer t.root).map fun ov => (ov, s!"{info.site} {p}^ at entry")
        st.mapSelections m p r t old s!"{info.site} {p}^ at the exit" false
      | none => st.mapAlternatives m p r before.rootVer) (st, m)

/-- The check belongs to the written postcondition. Preserve its
identifier when publishing it and its condition when copying it. -/
def BackExit.fact (d : BackExit) (id : String) (cond : Cond) : Fact :=
  { id, cond, stated := d.lengthClause, source := .call, backExit := some d
    exitClause := by intro _ h; cases h; exact ⟨rfl, rfl, rfl⟩ }

/-- Match the occurrence at both sides of substitution. A run's shared
length, a private input or a missing dereference gives no such link. -/
def BackExit.matchesLength (d : BackExit) (p : String) (m : ReadMap)
    (written mapped : Stated) : Bool :=
  written.same (d.writtenLength p) && m.length p == none &&
    m.entryDeref p == some d.entryName && m.deref p == some d.exitName &&
    !(m.inputs.any fun i => i.name == d.entryName || i.name == d.exitName) &&
    mapped.same d.lengthClause

/-- A unique reference operand in position zero. Check the declaration
separately because tableCall filters operands it cannot find. -/
def BackExit.operandsOf (c : TableCall) : Option (TableTarget × Option String × Bool) :=
  match c.operands with
  | [.ref [t]] =>
    if c.op == endRow false false then some (t, none, false)
    else if c.op == endRow true false then some (t, none, true) else none
  | [.ref [t], .value x] =>
    if c.op == endRow false true then some (t, some x, false)
    else if c.op == endRow true true then some (t, some x, true) else none
  | _ => none

/-- Check the complete argument list against the declared names. -/
def BackExit.argumentsOk {σ : StateSetting} (d : BackExit) (st : State σ)
    (info : CallInfo σ) (ty : σ.Ty) : Bool :=
  match info.contract.params, d.placed with
  | [_], none => σ.endAdmits d.front ty none
  | [_, name], some x =>
    (info.values.lookup name).any fun source =>
      st.canon source == x && (st.tyOf x).any fun e => σ.endAdmits d.front ty (some e)
  | _, _ => false

/-- Whether the call's row, whose writes `writes` gives after substitution, writes the
length and the one slot at the back, or for a row at the front, which shifts every
element, the whole window with a postcondition that the capacity is kept. -/
def BackExit.writesOk {σ : StateSetting} (d : BackExit) (info : CallInfo σ) (p : String)
    (writes : List RowRegion) : Bool :=
  if d.front then
    writes.all (· == { path := [], selection := .whole }) &&
      info.contract.ensures.any fun e => e.route.isNone && e.body.same (BackExit.keptCapacity p)
  else
    let len : RowRegion := { path := [], selection := .measure "len" }
    let slot : RowRegion := { path := [], selection := .window (if d.placed.isSome then "next" else "last") }
    writes.any (· == len) && writes.any (· == slot) && writes.all fun q => q == len || q == slot

/-- The declared reference and value must supply exactly the operands
used for evaluation. Resolve the writes on the same captured reference. -/
def BackExit.recordOk {σ : StateSetting} (d : BackExit) (st : State σ)
    (info : CallInfo σ) (p : String) : Bool :=
  (info.refs.lookup p).any fun r =>
  ((st.tyOf (st.canon r)).bind σ.referent).any fun ty =>
  let writes := callWrites σ info st.canon
  let t := d.target.target
  let complete := st.singleTarget (st.canon r) == some t && t.capture == .plain &&
    t.choice.isNone && t.cond.isEmpty && t.projection.isNone && st.versionRead t.root t.path &&
    σ.rowRefs info.callee == [(p, 0)] && d.writesOk info p (writes.map (·.2))
  complete && st.canon r == d.target.src.ref &&
    writes.all (fun q => st.canon q.1 == st.canon r) &&
    d.argumentsOk st info ty

/-- Both ends of the occurrence belong to this very table call. -/
def BackExit.linkedNodes {σ : StateSetting} (d : BackExit) (s : State σ) (call : TableCall) : Bool :=
  match s.node? d.postVersion, s.node? d.result with
  | some ⟨_, .ver (.stored _ stored 0 location), _⟩, some ⟨_, .val (.handed returned), _⟩ =>
    decide (stored = call ∧ location = d.target ∧ returned = call)
  | _, _ => false

/-- Match a written, unrouted return in the state of its mapped reads.
Both row nodes must refer to this call. The overlay underneath the
stored node is deliberately distinct from the version before the call. -/
def BackExit.atReturn {σ : StateSetting} (st s : State σ) (info : CallInfo σ)
    (m : ReadMap) (written mapped : Stated) : Option BackExit := do
  let op ← σ.rowOp info.callee
  let p ← info.contract.params.head?
  let call := tableCall st info op
  let (target, placed, front) ← BackExit.operandsOf call
  let before ← m.entryDeref p
  let after ← m.deref p
  let post ← s.rootVer target.src.root
  let d : BackExit := ⟨target, post, before, after, info.result, placed, front⟩
  guard (d.matchesLength p m written mapped && d.recordOk st info p)
  guard (st.rootVer target.src.root == some target.before)
  guard (d.linkedNodes s call && s.isVer target.before && s.isVer post && d.names.all s.isVal)
  guard ((s.tyOf info.result).any (σ.sameTy info.resultTy))
  return d

/-- Select only a written, unrouted occurrence. Retain the same checks
on inserting a read as addMapped, including the original identifier. -/
def State.checkedExit {σ : StateSetting} (t before batch : State σ) (info : CallInfo σ)
    (id : String) (body : Stated) (m : ReadMap) (tag : Option String) : Option BackExit := do
  guard (tag = none)
  let mapped ← body.checkedValues σ m []
  let d ← BackExit.atReturn before batch info m body mapped
  guard (t.readsValues d.lengthClause && d.lengthClause.scoped && d.lengthClause.stable &&
    t.factSourceOk (d.fact id []))
  return d

def State.addWritten {σ : StateSetting} (t before batch : State σ) (info : CallInfo σ)
    (id : String) (body : Stated) (m : ReadMap) (tag : Option String) : State σ :=
  match t.checkedExit before batch info id body m tag with
  | some d => t.publishFact (d.fact id [])
  | none => t.addMapped id body m .call (tag.map fun v => (info.result, v))

-- spec CALL-6 79cae568936784f8
-- spec CALL-6 cf24398f5de6bfe1
-- spec STATE-2 a278b4f9cdff27b9
/-- The state at delivery, an ordinary continuation or a completed join.
The value names in `info` refer to the argument acts at launch even if
the starter has since written the argument bindings. The call's writes, each
giving its root a new version, whose written places hold what an operation
table row gives there and otherwise a value of their own [STATE-3], before the
postconditions are added; the result, by the same rule (`callResult`); and each postcondition of the callee that the call's
route selects, with the arguments' values before the call in place of the
parameters read at entry, the result in place of the result binder, and the
new version of each referent the call writes in place of a read at the exit
[MSR-3], a routed postcondition holding where its result holds its variant,
then each type invariant REL-3 gives as a postcondition, read as one over
the result or the referent its binder names. Multiple ordinary header
paths use a private observation of the selected argument. -/
def callContinuation (σ : StateSetting) (st : State σ) (info : CallInfo σ) : State σ :=
  let (batch, m) := callReadMap σ st info
  let st := info.contract.ensures.zipIdx.foldl (fun (t : State σ) (e, k) =>
    let (body, tag) := e.atResult info.contract.result
    t.addWritten st batch info s!"{info.site} postcondition {k}" body m tag) batch
  info.carriedPosts.zipIdx.foldl (fun (st : State σ) (s, k) =>
    st.addMapped s!"{info.site} invariant {k}" s m .call) st

/-- Check a routed clause where it was written. Replacing its binders
by payload paths at the call can increase the size of the expression. -/
def Ensures.formedForMap (σ : RelSetting) (ctx : PlaceCtx σ) (e : Ensures) : Bool :=
  match e.route with
  | none => (statedFailure σ ctx .postcondition e.body).isNone
  | some rt => (routeFailure σ ctx rt).isNone &&
    (statedFailure σ (routedCtx σ ctx rt) .postcondition e.body).isNone

def CallInfo.clausesFormed {σ : StateSetting} (info : CallInfo σ) : Bool :=
  let ctx := info.returnCtx
  info.contract.ensures.all (Ensures.formedForMap σ.toRelSetting ctx) &&
    (invariantPositions σ.toRelSetting info.ctx).all fun (x, c, k) =>
      let ty := if x == info.contract.result then some info.resultTy
        else (ctx.params.lookup x).bind σ.referent
      k != .postcondition || ty.any fun bt => carriedFormed σ ctx bt c

/-- Follow the same type transitions as `RowRegion.region`. A group
selects elements before the suffix. A measure ends the path. -/
def RowRegion.typedAt (σ : StateSetting) (row : RowRegion) (ty : σ.Ty) : Bool :=
  (pathTy σ ty row.path).any fun base =>
    match row.selection with
    | .whole => (pathTy σ base row.suffix).isSome
    | .measure m => row.suffix.isEmpty && σ.hasMeasure base m
    | .all | .interval .. | .window .. | .page .. | .segment .. =>
      (σ.element base).any fun el => (pathTy σ el row.suffix).isSome

/-- A slice keeps its root path for version lookup. Its canonical parent
names the place or run checked by `State.sliceFormed`, which can be a row
inside that root. A run with no parent starts at the path itself [REF-4]. -/
def State.runBackingElement {σ : StateSetting} (st : State σ) (t : RefTarget)
    (backing : σ.Ty) : Option σ.Ty :=
  match t.capture with
  | .interval _ _ _ (some parent) => ((st.tyOf parent).bind σ.referent).bind σ.element
  | _ => σ.element backing

/-- The arguments and generated names of a call: each value and
reference it passes stands for a value of the state, its result is new to
the state, and no node of it has a name the continuation gives what it makes,
each of which begins with the call's site. No reference the callee writes through may
name a length of selected entries (`RefTarget.writable`), or entries selected of a map:
its type gives no element there, and a selection that a header saved is told by its
target (`State.fromMap`). The state still has the parameters
its referents' observations read (`State.formalsRooted`), as at a write. -/
def CallInfo.argumentsFormed {σ : StateSetting} (info : CallInfo σ) (st : State σ) : Bool :=
  let keys := info.values.map (·.1) ++ info.refs.map (·.1)
  let arg := fun (x : String) (ty : σ.Ty) =>
    let args := if (σ.referent ty).isSome then info.refs else info.values
    (args.lookup x).any fun v => st.readsVal v && (st.tyOf (st.canon v)).any (σ.sameTy ty)
  st.formalsRooted && info.ctx.params.map (·.1) == info.contract.params &&
    decide info.contract.params.Nodup && decide keys.Nodup &&
    keys.length == info.contract.params.length && !keys.contains info.contract.result &&
    info.ctx.params.all (fun (x, ty) => arg x ty) &&
    info.valueAccesses.all (fun e => (info.values.lookup e.argument).isSome &&
      st.capturePath e.root e.path) &&
    info.refs.all (fun (_, r) => st.placesKnown r && (st.targetsOf st.nodes.length r).all fun t =>
      st.capturePath t.root t.path) &&
    (σ.rowWrites info.callee).all (fun w => (info.actualWrite st.canon w).any fun (ref, row) =>
      let ts := st.targetsOf st.nodes.length ref
      !ts.isEmpty && row.positions.all st.isVal &&
        ((st.tyOf ref).bind σ.referent).any fun ty =>
          row.typedAt σ ty && ts.all fun t =>
            t.writable && (st.versionType t.root t.path).any fun backing =>
              if t.capture.isSaved then !st.fromMap t
              else if !t.capture.isRun then (st.placeTy (st.rootVer t.root |>.getD t.ver) t).any (σ.sameTy · ty)
              else (σ.element ty).any fun el => (st.runBackingElement t backing).any (σ.sameTy el)) &&
    (info.ctx.results.lookup info.contract.result).all (σ.sameTy info.resultTy) &&
    !State.madeByTransfer (info.site ++ " ") &&
    st.fresh info.result && !info.result.startsWith (info.site ++ " ") &&
    st.aliases.all (fun a => !a.1.startsWith (info.site ++ " ")) &&
    st.nodes.all fun n => !n.name.startsWith (info.site ++ " ")

/-- What a return's clauses are read in: no result is a reference [TYPE-12], and
only a route's own binders stand for fields of the result [REL-5], so the
context names none. -/
def CallInfo.returnsFormed {σ : StateSetting} (info : CallInfo σ) : Bool :=
  info.ctx.routeFields.isEmpty && (σ.referent info.resultTy).isNone

def CallInfo.formedIn {σ : StateSetting} (info : CallInfo σ) (st : State σ) : Bool :=
  info.argumentsFormed st && (info.clausesFormed && info.returnsFormed)

-- spec CALL-6 0ab100b868d21ffc
/-- The frame a callee's exit is read in from a call: each parameter passed
by value holding the argument's value before the call, each reference
parameter the place the caller's reference names, the result binder the
returned value, with the store before the call as the entry and the store
after it as the exit. -/
def returnFrame (σ : StateSetting) (params : List (RootEntry σ.toRelSetting))
    (result : RootEntry σ.toRelSetting) (before after : Store) (history : σ.History) : RelFrame σ.toRelSetting :=
  { entry := before, now := after, history, roots := result :: params }

/-- Whether a call's callee is a member of the caller's component of the call
graph, where its postconditions are induction hypotheses. -/
def sameComponent (σ : StateSetting) (caller callee : String) : Bool :=
  (σ.component caller).contains callee

/-- The routes of a contract: a route is a result's variant, and every
unrouted postcondition belongs to each route; a contract with no routed
postcondition has one route, its unrouted postconditions. -/
def routesOf (c : Contract) : List (Option String × List Ensures) :=
  let unrouted := c.ensures.filter (·.route.isNone)
  let variants := (c.ensures.filterMap fun e => e.route.map (·.variant)).eraseDups
  if variants.isEmpty then [(none, unrouted)]
  else variants.map fun v => (some v, unrouted ++ c.ensures.filter fun e => e.route.map (·.variant) == some v)

-- spec CALL-6 462ec65049a03fc7
-- spec CALL-6 21ab60044be41602
-- spec CALL-6 5ccd9fae3d4b8425
/-- A CALL-6 rejection, judged in the semantic stage: at the function's
declaration, payload the route and its postconditions, with a repair
[DIAG-5]. -/
structure RejectionCall6 where
  fn : String
  route : Option String
  postconditions : List Stated
  repair : String
  stage : Modules.Stage := .semantic

-- spec CALL-6 462ec65049a03fc7
-- spec CALL-6 0ab100b868d21ffc
/-- The state where the value `r` holds a route's variant: that fact, named
`site`, and each of the route's field binders a name reading a root whose
one version holds that variant's payload field of `r`. A route's
postconditions are judged in it: at the function's declaration
(`routeState`), and at each exit whose returned value may hold the variant,
where a routed postcondition is owed in the state where the result holds
its variant [REL-6] (`exitState`). The binders' roots are those of the frame
the postcondition is read in, which no program point holds: this is a state
obligations are derived in, not one a point's arrivals are covered by. Each
binder's root is named apart from the roots the state's nodes read, so no
node's content reads the place of a root that has none. -/
def State.onRoute {σ : StateSetting} (st : State σ) (r variant : String) (binds : List FieldBind)
    (site : String) : State σ :=
  let x := st.canon r
  let st := st.addFact (st.unused site) [] (.rel (.isV (.name x) false variant)) .call
  match binds, st.tyOf x with
  | [], _ => st
  | _, none => st
  | _, some ty =>
    let whole := st.unused s!"{site} whole {x}"
    let st := st.addNode whole (.ver (.value x)) ty
    binds.foldl (fun (st : State σ) b =>
      let v := st.unused s!"{site} {b.bound}"
      let st := st.readVer v whole [.payload variant b.field]
      let root := st.unused s!"{site} root {b.bound}" st.nodeRoots
      st.declare b.bound root v (st.unused s!"{site} version {b.bound}" [root])) st

-- spec CALL-6 0ab100b868d21ffc
/-- An exit's state as its postconditions read it [REL-3], `r` naming the
returned value: the names it reads are the parameters and the result binder
alone, REL-3's postcondition row; the result binder reads `r`, and each
parameter the version its root had at the function's entry, a parameter's
value there and a reference parameter's reference, through which a
postcondition reads the referent at the exit or at entry, whatever the body
later set the parameter's own root to. Its roots `exit x` are those of the
frame a postcondition is read in, as `State.onRoute`'s are, and are named
apart from the roots the state's nodes read, so that no node's content reads
the place of a root that has none. -/
def exitView {σ : StateSetting} (sig : EntrySig σ) (st : State σ) (r : String) : State σ :=
  let st := sig.params.foldl (fun (s : State σ) (x, _, _) =>
    let root := s.unused ("exit parameter " ++ x) s.nodeRoots
    { s.setRoot root (entryVerName x) with names := (x, root) :: s.names }) { st with names := [] }
  let root := st.unused "exit result" st.nodeRoots
  st.declare sig.contract.result root r (st.unused "exit result version" [root])

/-- Only roots introduced by the view have no machine placement. -/
def viewValuation {σ : StateSetting} (old view : State σ) (v : SValuation) : SValuation :=
  { v with place := fun x =>
    if (view.rootVer x).isSome && (old.rootVer x).isNone then none else v.place x }

/-- A stepped read belongs to its enclosing postcondition, including
a read in a later endpoint. The source index distinguishes clauses
that select the same variant with different field binders. -/
def exitRoute (c : Contract) (o : Obligation) : Option (Nat × Route) := do
  let i ← match o with
    | .routed i .. | .defined .postcondition i _ | .scopedDefined .postcondition i .. => some i
    | _ => none
  let e ← c.ensures[i]?
  let rt ← e.route
  return (i, rt)

/-- Extend the ordinary return frame by a route's actual fields.
A missing field, wrong type or shadowed name fails the construction. -/
def payloadFrame (σ : StateSetting) (f : RelFrame σ.toRelSetting) (result : String)
    (rt : Route) : Option (RelFrame σ.toRelSetting) := do
  let e ← f.lookup result
  let fields ← rt.binds.mapM fun b => do
    let (c, ty, _) ← stepPayload σ.toRelSetting rt.variant b.field (.held e.root e.held, e.ty, false)
    let w ← c.value?
    guard (typedHeld σ (.owned w) ty && (f.lookup b.bound).isNone && (σ.constant b.bound).isNone)
    return ({ name := b.bound, root := e.root, held := .owned w, ty } : RootEntry σ.toRelSetting)
  guard (decide (fields.map (·.name)).Nodup)
  return { f with roots := fields ++ f.roots }

/-- Check outer reads at the actual return. Only an explicit different
tag discharges a routed obligation without projecting its fields. -/
def exitCheck (σ : StateSetting) (c : Contract) (f : RelFrame σ.toRelSetting) (o : Obligation)
    (check : RelFrame σ.toRelSetting → Bool) : Bool :=
  match exitRoute c o with
  | none => check f
  | some (_, rt) =>
    match evalRel σ.toRelSetting f (.isV (.name c.result) false rt.variant) with
    | some false => true
    | some true => (payloadFrame σ f c.result rt).any check
    | none => false

/-- Only REF-4 runs carry a count independent of the store. An array
also supplies an element type, and Entries also selects a sequence. -/
def StateSetting.capturesLength (σ : StateSetting) (ty : σ.Ty) : Bool :=
  (σ.rangeCells.any fun tc => tc.run ty) && (σ.entryElement ty).isNone && (σ.element ty).isSome

/-- Classify a formal using the state signature alone. A signature made
from a declared call need not carry the source's list of range modes. -/
def EntrySig.captures {σ : StateSetting} (sig : EntrySig σ) (x : String) : Bool :=
  sig.params.any fun (y, ty, ref) =>
    y == x && ref && (σ.referent ty).any σ.capturesLength

/-- The callee's signature as its caller reads it: a parameter is a reference
where its type has a referent. -/
def CallInfo.sig {σ : StateSetting} (info : CallInfo σ) : EntrySig σ :=
  { fn := info.callee, contract := info.contract, ctx := info.ctx,
    params := info.ctx.params.map fun (x, ty) => (x, ty, (σ.referent ty).isSome) }

/-- Only a direct count of an ordinary range formal is absent from
the contract footprint. A mixed clause still reads the same parameter
through its other occurrences. -/
def CallInfo.capturedCount {σ : StateSetting} (info : CallInfo σ) (u : ReadUse) : Bool :=
  u.term.directLength?.isSome && info.sig.captures u.root

/-- The runtime witness for a direct count must be an ordinary range
parameter. In particular an Entries parameter cannot use its stored list
of places as a substitute for reading its KeySet. -/
def contractCount (σ : StateSetting) (c : Contract) (f : RelFrame σ.toRelSetting)
    (x : String) : Option Int := do
  guard (c.params.contains x)
  let e ← f.lookup x
  let ty ← σ.referent e.ty
  guard (σ.capturesLength ty)
  f.retainedLength x

/-- Instantiation at return uses the argument value [REL-3]. Only the
two direct count forms in formation order can turn into literals. In
particular an index below the same root still goes through stepDeref. -/
abbrev ArgumentCounts := String → Option Int

mutual
def Term.withCounts (counts : ArgumentCounts) : Term → Term
  | .lit b s z => .lit b s z
  | .flt b p => .flt b p
  | .name x => .name x
  | .entry t => .entry (Term.withCounts counts t)
  | .field t k => .field (Term.withCounts counts t) k
  | .payload t v k => .payload (Term.withCounts counts t) v k
  | .deref t => .deref (Term.withCounts counts t)
  | .index t i => .index (Term.withCounts counts t) (Term.withCounts counts i)
  | .measure t k =>
    match (Term.measure t k).directLength?.bind (fun p => counts p.1) with
    | some n => .lit 64 false n
    | none => .measure (Term.withCounts counts t) k
  | .row r tys args => .row r tys (Terms.withCounts counts args)
  | .add a b => .add (Term.withCounts counts a) (Term.withCounts counts b)
  | .sub a b => .sub (Term.withCounts counts a) (Term.withCounts counts b)
  | .mul a b => .mul (Term.withCounts counts a) (Term.withCounts counts b)

def Terms.withCounts (counts : ArgumentCounts) : Terms → Terms
  | .nil => .nil
  | .cons t ts => .cons (Term.withCounts counts t) (Terms.withCounts counts ts)
end

theorem Term.withCounts_direct {counts : ArgumentCounts} {x : String} {early : Bool}
    {t : Term} {n : Int} (direct : t.directLength? = some (x, early)) (count : counts x = some n) :
    t.withCounts counts = .lit 64 false n := by
  have shape : ∃ a, t = .measure a "len" := by
    unfold Term.directLength? at direct
    split at direct
    · exact ⟨_, rfl⟩
    · cases direct
  obtain ⟨a, rfl⟩ := shape
  simp only [Term.withCounts, direct, Option.bind_some, count]

def Rel.withCounts (counts : ArgumentCounts) : Rel → Rel
  | .truth1 op a => .truth1 op (Rel.withCounts counts a)
  | .truth2 op a b => .truth2 op (Rel.withCounts counts a) (Rel.withCounts counts b)
  | .cmp op a b => .cmp op (a.norm.withCounts counts) (b.norm.withCounts counts)
  | .defined q a b => .defined q (a.norm.withCounts counts) (b.norm.withCounts counts)
  | .paired a b => .paired (a.norm.withCounts counts) (b.norm.withCounts counts)
  | .unchanged t => .paired ((t.normAt false).withCounts counts) ((t.normAt true).withCounts counts)
  | .isV t neg v => .isV (t.norm.withCounts counts) neg v
  | .bare t => .bare (t.norm.withCounts counts)

/-- A binder takes its name only after both endpoints have been read. -/
def ArgumentCounts.under (counts : ArgumentCounts) (bs : List Binder) : ArgumentCounts :=
  fun x => if bs.any (·.var == x) then none else counts x

def bindersWithCounts (counts : ArgumentCounts) : List Binder → List Binder
  | [] => []
  | b :: bs =>
    { b with lo := b.lo.norm.withCounts counts, hi := b.hi.norm.withCounts counts } ::
      bindersWithCounts (ArgumentCounts.under counts [b]) bs

def Stated.withCounts (counts : ArgumentCounts) : Stated → Stated
  | .rel r => .rel (r.withCounts counts)
  | .range c =>
    let inside := ArgumentCounts.under counts c.binders
    .range { c with
      binders := bindersWithCounts counts c.binders
      guards := c.guards.map (·.withCounts inside)
      concl := c.concl.map (·.withCounts inside) }

/-- Route selection still inspects the actual result. Only the clause
body reads the captured argument counts. -/
def returnClause (σ : StateSetting) (c : Contract) (f : RelFrame σ.toRelSetting)
    (p : Stated × Option String) : Stated × Option String :=
  (p.1.withCounts (contractCount σ c f), p.2)

-- spec CALL-6 0ab100b868d21ffc
/-- The postconditions of a call's callee hold at the exit it returned from.
At a call to a member of the caller's component of the call graph, the type
invariants REL-3 gives as postconditions among them, this is the induction
hypothesis on the order in which the component's calls return: each holds
at delivery as at any call, and holds for the program only when
every instance of every member derives them at each exit its route selects
[REL-6]. This is partial correctness: a call that never returns hands back
nothing, and so has no continuation arrival. -/
def PostconditionsAtReturn (σ : StateSetting) (info : CallInfo σ) (f : RelFrame σ.toRelSetting) : Prop :=
  ∀ e ∈ info.contract.ensures, ExitHolds σ.toRelSetting f info.contract.result
    (returnClause σ info.contract f (e.atResult info.contract.result))

/-- Check a root in its own clause or domain obligation. The entry and
current versions use the same retained count, but their other reads
remain separate. -/
def ExitOccurrence.rootHeld (σ : StateSetting) (c : Contract) (g : RelFrame σ.toRelSetting)
    (o : ExitOccurrence) (t : Term) : Bool :=
  match t.throughParameter? with
  | some (x, early) =>
    if o.onlyLengths x early && (contractCount σ c g x).isSome then true
    else readHolds σ.toRelSetting g t
  | none => readHolds σ.toRelSetting g t

def ExitOccurrence.readsHeld (σ : StateSetting) (c : Contract) (f : RelFrame σ.toRelSetting)
    (o : ExitOccurrence) : Bool :=
  exitCheck σ c f o.obligation fun g => o.obligation.rootReads.all (o.rootHeld σ c g)

/-- A standalone obligation can identify direct counts in its own
terms, but cannot infer that a bare prefix belongs to another term.
For a generated batch use the occurrences from ExitOccurrence.ofList. -/
def exitReads (σ : StateSetting) (c : Contract) (f : RelFrame σ.toRelSetting) (o : Obligation) : Bool :=
  (ExitOccurrence.mk o none).readsHeld σ c f

-- spec CALL-6 0ab100b868d21ffc
/-- The state an exit derives an obligation it owes in [REL-6], `r` naming
the returned value: a routed postcondition's, the exit's view on its route
(`State.onRoute`); every other obligation's, the exit's view
(`exitView`). -/
def exitState {σ : StateSetting} (sig : EntrySig σ) (st : State σ) (r : String) (o : Obligation) :
    State σ :=
  let st := exitView sig st r
  match exitRoute sig.contract o with
  | some (i, rt) => st.onRoute r rt.variant rt.binds s!"exit route {i}"
  | none => st

/-- A scoped range prefix is not a comparable value. Its domain check
resolves the reference leg and the extent. The matching measure must
derive under the original binders, including their endpoint obligations.
Only a written postcondition on an ordinary REF-4 parameter can use this
rule. The occurrence list keeps the measure's own obligation as well. -/
def ExitOccurrence.countDomain {σ : StateSetting} (sig : EntrySig σ)
    (derives : State σ → Obligation → Bool) (view : State σ) (o : ExitOccurrence) : Bool :=
  match o.obligation, o.lengthPrefix with
  | .scopedDefined .postcondition i bs t, some (x, early) =>
    !bs.isEmpty && t.throughParameter? == some (x, early) &&
      bs.all (·.var != x) && (sig.ranges.lookup x).isSome &&
      sig.captures x &&
      ObligationProblem.rangeReferent view t &&
      derives view (.scopedDefined .postcondition i bs (.measure t "len"))
  | _, _ => false

def ExitOccurrence.derived {σ : StateSetting} (sig : EntrySig σ)
    (derives : State σ → Obligation → Bool) (asked : Obligation → State σ) (o : ExitOccurrence) : Bool :=
  let view := asked o.obligation
  derives view o.obligation || o.countDomain sig derives view

/-- The original ordered batch, including every separate prefix. -/
def ExitDerived {σ : StateSetting} (sig : EntrySig σ) (derives : State σ → Obligation → Bool)
    (asked : Obligation → State σ) (os : List Obligation) : Prop :=
  ∀ o ∈ ExitOccurrence.ofList os, o.derived sig derives asked = true

theorem ExitDerived.ordinary {σ : StateSetting} {sig : EntrySig σ}
    {derives : State σ → Obligation → Bool} {asked : Obligation → State σ} {os : List Obligation}
    (checked : ExitDerived sig derives asked os) {o : Obligation} (mem : o ∈ os)
    (plain : ∀ purpose, (ExitOccurrence.mk o purpose).countDomain sig derives (asked o) = false) :
    derives (asked o) o = true := by
  rw [← ExitOccurrence.obligations os] at mem
  obtain ⟨⟨item, purpose⟩, here, eq⟩ := List.mem_map.mp mem
  change item = o at eq
  subst item
  have h := checked _ here
  change (derives (asked o) o || (ExitOccurrence.mk o purpose).countDomain sig derives (asked o)) = true at h
  rwa [plain, Bool.or_false] at h

-- spec CALL-6 462ec65049a03fc7
/-- The state a route of a contract is judged in: the function's entry
state, the result a value of its own holding the route's variant
(`State.onRoute`), and the route's postconditions over the parameters'
values at entry and the result, each binder read as its payload field of
the result (`Ensures.atResult`). -/
def routeState (σ : StateSetting) (sig : EntrySig σ) (resultTy : σ.Ty) (route : Option String)
    (posts : List Ensures) : State σ :=
  let initial := stateAtEntry σ sig
  let r := initial.unused ("result of " ++ sig.fn)
  let st := initial.addValue r .own resultTy
  let bodies := posts.map fun e => (e.atResult sig.contract.result).1
  let (st, m) := st.valuesFor (bodies.flatMap Stated.names).eraseDups st.rootVer
    (some (bodies.flatMap Stated.readUses))
  let m := { m with name := fun y => if y == sig.contract.result then some r else m.name y }
  let st := match route with
    | some v => st.onRoute r v [] "route"
    | none => st
  posts.zipIdx.foldl (fun (st : State σ) (e, k) =>
    st.addMapped s!"postcondition {k}" (e.atResult sig.contract.result).1 m .call) st

-- spec CALL-6 462ec65049a03fc7
/-- The judgment of a contract at its function's declaration: a contract
whose postconditions of one route, with its requirements, are contradictory
while its requirements alone are not rejects, naming the first such route;
a contract whose requirements are contradictory makes its instance
uninhabited [STATE-1] and is not rejected here. -/
def call6Rejection (σ : StateSetting) (derives : State σ → Obligation → Bool) (sig : EntrySig σ)
    (resultTy : σ.Ty) : Option RejectionCall6 :=
  if Uninhabited derives (stateAtEntry σ sig) then none
  else
    (routesOf sig.contract).findSome? fun (route, posts) =>
      if contradictoryIn derives (routeState σ sig resultTy route posts) then
        some { fn := sig.fn, route, postconditions := posts.map (·.body),
               repair := "weaken or remove a postcondition of the route so that it can hold with the requirements" }
      else none

end Kernel
