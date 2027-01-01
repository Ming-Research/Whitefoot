module

public import Whitefoot.Realize
public import Whitefoot.OwnStatements

/-!
# Chapter 7's and chapter 9's views describe one program

Chapter 7 reads a function as a body of ownership events over places
(`Body`), chapter 9 as a boundary and a body of nodes over paths
(`Boundary`, `BodyView`). `ViewsAgree` says that the two describe one
program: a map gives each function of chapter 7's program its name and each
of its nodes chapter 9's node, and what the two views say of the same
function, argument, access and row is the same once chapter 9's paths are
resolved (`OverlapAt.resolve`). Its part about the program alone,
`viewsAgree`, is computable. The reading of a program (#762) proves the
condition of the two views it gives. Acceptance does not read it.

Chapter 7's rows end before a position or a window's part (`RowStep`), and
its premises on a call's arguments compare a reference argument whole where
the callee's row does not name it. So two judgments of a call are asked of
coarser boundaries besides chapter 9's own (`coarseCallsOk`), and a program
that passes chapter 9 and not these is outside what is proved.
`Fixtures/TwoViews.lean` and `Fixtures/ViewsRefused.lean` show such calls.
#2018 gives chapter 7's rows positions, removing the first check.
#2047 takes the parameters a row does not name out of the comparison, after
which the second is not needed.
-/

@[expose] public section


namespace Kernel

variable {T K : Type}

/-- Which function and node of chapter 9's view each of chapter 7's is. More
than one node of chapter 7's may be one node of chapter 9's. It is chosen by
the proof about a program, as a valuation is. -/
structure ViewMap where
  name : Nat → String
  node : Nat → Nat → Nat

/-! ## Coarser boundaries -/

/-- Whether a row of chapter 7 keeps the step (`RowStep`). -/
def RStep.isStatic : RStep → Bool
  | .field _ | .payload .. | .measure _ => true
  | _ => false

/-- The steps before the first one a row of chapter 7 does not keep. -/
def staticSteps (steps : List RStep) : List RStep := steps.takeWhile RStep.isStatic

/-- A path's steps before its unknown descendant, all of them where it has
none. -/
def anchorSteps (steps : List RStep) : List RStep := steps.takeWhile fun s => !s.isBelow

/-- The boundary with each row path ended before its first position or window
part: the row chapter 7 states. -/
def Boundary.cut (b : Boundary T K) : Boundary T K :=
  { b with row := b.row.map fun e => { e with steps := staticSteps e.steps } }

/-- The boundary with a row that reads each reference parameter whole. -/
def Boundary.wholeRefs (b : Boundary T K) : Boundary T K :=
  { b with row := b.refParams.map fun x => { cat := .reads, root := x, steps := [] } }

/-- An argument without the reads of a copied value, but for the paths of
`kept`. Chapter 7 compares no copied argument with a callee's writes except
an update's target, which its node writes. -/
def CallArg.sparing (kept : List CodePath) : CallArg → CallArg
  | .byValue false place offsets v => .byValue false (place.filter kept.contains) (offsets.filter kept.contains) v
  | a => a

/-- The paths a node writes itself. -/
def BodyView.written (b : BodyView T) (i : Nat) : List CodePath :=
  ((b.contributes i).filter (·.write)).map (·.path)

/-- EFF-5 of the call, its contract's reads included, with the boundary
`Boundary.cut` and copied arguments spared. A place the contract reads that
chapter 9 holds apart from a written one by a position may lie under what the
cut row writes. -/
def cutCallOk [DecidableEq T] [TypeSys T] [ContractReads K] (callee : Boundary T K) (o : OverlapAt T)
    (kept : List CodePath) (site : CallSite) : Bool :=
  (eff5Check o callee.cut { site with args := site.args.map (CallArg.sparing kept) }).isNone

/-- EFF-5's comparison of a call's accesses and key sets with no contract
read: what chapter 9 compares of those its own judgment has compared. -/
def accessesApart [DecidableEq T] (callee : Boundary T K) (o : OverlapAt T) (site : CallSite) : Bool :=
  (firstOverlap o (comparedPairs (callAccesses callee site.args) [] (keySetReads site))).isNone

/-- `accessesApart` of the call with the row `Boundary.wholeRefs`. -/
def wholeCallOk [DecidableEq T] (callee : Boundary T K) (o : OverlapAt T) (site : CallSite) : Bool :=
  accessesApart callee.wholeRefs o site

/-- Whether `ok` holds of every call of a program, given the callee's
boundary, the answers at the node with the function's row (`withRow`), the
paths the node writes and the call. -/
def callsAll [DecidableEq T] [TypeSys T] [ContractReads K] (prog : Prog T K) (states : String → Nat → OverlapAt T)
    (ok : Boundary T K → OverlapAt T → List CodePath → CallSite → Bool) : Bool :=
  prog.all fun f =>
    match f.body with
    | none => true
    | some b => (List.range b.nodes.length).all fun i =>
      match (b.node i).callSite? with
      | none => true
      | some site =>
        match boundaryOf prog site.callee with
        | none => true
        | some callee => ok callee ((states f.name i).withRow f.boundary) (b.written i) site

/-- The limit of what is proved of a program's calls: EFF-5 accepts each call
under the two coarser boundaries as well. An array passed twice whose callee
writes one element and reads another, by its row or by its contract, and a value
moved beside a reference into it that the callee's row does not name, pass
chapter 9 and fail this (`Fixtures/TwoViews.lean`, `Fixtures/ViewsRefused.lean`).
#2018 removes `cutCallOk` and #2047 removes `wholeCallOk`. -/
def coarseCallsOk [DecidableEq T] [TypeSys T] [ContractReads K] (prog : Prog T K) (states : String → Nat → OverlapAt T) :
    Bool :=
  callsAll prog states fun callee o kept site => cutCallOk callee o kept site && wholeCallOk callee o site

/-- The limit of what is proved of a function's reference parameters: where a
function's row and contract hold two places apart (`rowApart`), its row alone
does. Chapter 7's rows state no contract and no invariant of a parameter's
type. #2018 removes it. -/
def RowAloneSeparates [DecidableEq T] [TypeSys T] [ContractReads K] (prog : Prog T K) (states : String → Nat → OverlapAt T) :
    Prop :=
  ∀ f ∈ prog, ∀ i p q, rowApart f.boundary (states f.name i) p q = true →
    coversApart f.boundary.rowCovers f.boundary (states f.name i) p q = true

/-! ## The two views of a path -/

variable [DecidableEq T]

/-- Whether one of `paths` resolves to location `l`. -/
def OverlapAt.names (o : OverlapAt T) (paths : List CodePath) (l : Loc T) : Bool :=
  paths.any fun a => o.resolve a == some l

/-- Whether a path resolves step by step: to a location at its own root whose
known prefix holds no referent step, each of the path's own prefixes above an
unknown descendant naming that prefix of the location. -/
def OverlapAt.stepwise (o : OverlapAt T) (a : CodePath) : Bool :=
  match o.resolve a with
  | none => false
  | some l =>
    l.root == a.root && !l.known.hasDeref &&
      (List.range ((anchorSteps a.steps).length + 1)).all fun n =>
        o.resolve { a with steps := a.steps.take n } == some (.path (l.known.take n))

/-- Whether a step names a window's part. -/
def StepR.isPart : StepR T → Bool
  | .part .. => true
  | _ => false

/-- Whether a step names no window part, which no source writes [TYPE-10], and
one that selects elements has a subscript that tells them apart [TYPE-12,
REF-4]. -/
def StepR.plain (tc : TypeCells T) (s : StepR T) : Bool := !s.isPart && (!s.selectsElems || s.injectiveIn tc)

/-- Whether every step of a location is `StepR.plain`. OWN-7 judges two such
locations alike in either order. -/
def Loc.plain (tc : TypeCells T) : Loc T → Bool
  | .path p => p.steps.all (StepR.plain tc)
  | .cover a _ suffix _ => a.steps.all (StepR.plain tc) && suffix.all (StepR.plain tc)

/-- What a node's step contributes to its function's row before it is
projected (`exhibited`): its own accesses, and those of the call it makes. -/
def nodeContributes (prog : Prog T K) (b : BodyView T) (i : Nat) : List PathAccess :=
  b.contributes i ++
    match b.node i with
    | .call site _ | .tail site _ =>
      (match boundaryOf prog site.callee with
       | some callee => (callAccesses callee site.args).map (·.access)
       | none => [])
    | _ => []

/-! ## What the views say of one function -/

/-- Whether a row entry of each view is the other's. -/
def OverlapAt.sameEntry (o : OverlapAt T) (e : Entry) (x : RowEntry) : Bool :=
  (x.cat == .writes) == (e.cat == .writes) && x.path.param == e.root &&
    o.resolve { root := .refParam e.root, steps := staticSteps e.steps } == some (.path x.path.place)

/-- Whether chapter 7's row is chapter 9's with each path ended before its
first position or window part. -/
def OverlapAt.sameRow (o : OverlapAt T) (row : EffRow) (row' : List RowEntry) : Bool :=
  row.all (fun e => row'.any (o.sameEntry e) && o.stepwise { root := .refParam e.root, steps := e.steps }) &&
    row'.all fun x => row.any fun e => o.sameEntry e x

/-- The parameters of a boundary as a body of chapter 7 declares them. -/
def Boundary.bodyParams (b : Boundary T K) : List (String × T × BindMode) :=
  b.params.map fun p => (p.name, p.type, if p.mode == .owned then .own else .ref)

/-- What chapter 9 gives of the node that node `j` of function `fn` is: its
function, that function's body, the node's number and its answers. -/
def viewAt (prog : Prog T K) (states : String → Nat → OverlapAt T) (vm : ViewMap) (fn j : Nat) :
    Option (Fn T K × BodyView T × Nat × OverlapAt T) :=
  (prog.fn? (vm.name fn)).bind fun f => f.body.map fun b =>
    (f, b, vm.node fn j, states (vm.name fn) (vm.node fn j))

/-- The call an event makes, with its arguments from the callee's first
parameter on, an update's target the first of them, and how many of them the
event does not list. -/
def Ev.madeCall (c : Ctx T) : Ev T → Option (Nat × List (Arg T) × Nat)
  | .call f args .. => some (f, args, 0)
  | .update p f args _ => some (f, .own (.use p (if targetConsumed c p then .move else .bare)) :: args, 1)
  | .start f args _ => some (f, args.map .own, 0)
  | _ => none

/-- Whether an argument of each view is the other's: a reference argument
names one set of locations, a moved one consumes one place, and each location
a copied one reads is among those chapter 9's reads. -/
def OverlapAt.sameArg (o : OverlapAt T) (st : AState T) : Arg T → CallArg → Bool
  | .ref p, .ref paths =>
    (Kernel.resolve st p).all (o.names paths) && paths.all fun a => (Kernel.resolve st p).any fun l => o.resolve a == some l
  | .own (.use p sp), .byValue move place offsets _ =>
    move == (sp == .move) && (Kernel.resolve st p).all (o.names (place.toList ++ if move then [] else offsets)) &&
      place.all fun a => (Kernel.resolve st p).any fun l => o.resolve a == some l
  | .own (.lit _), .byValue move place _ _ => !move && place.isNone
  | _, _ => false

/-- Simple integer selectors read the binding itself. A byte key reads
the range named by its holder, represented by one static path [OP-4]. -/
def RPlace.selectorInputs (p : RPlace T) (b : Body T) : List (RPlace T) :=
  let integers := (p.steps.flatMap StepR.offsets).filterMap fun i =>
    (b.syms.find? (·.1 == i)).map fun pair => wholeOf pair.2
  integers ++ p.keyOperands b

/-- The reads needed to select a by-value argument belong to that
argument in the pairwise comparison [EFF-5]. -/
def OverlapAt.sameOffsets (o : OverlapAt T) (b : Body T) (st : AState T) : Arg T → CallArg → Bool
  | .own (.use p _), .byValue _ _ offsets _ =>
    let inner := p.innerPlaces b
    let named := fun q => (Kernel.resolve st q).all (o.names offsets)
    inner.all named && (p :: inner).all fun q => (q.selectorInputs b).all named
  | _, _ => true

/-- The paths a call names, with its callee's row substituted, and those its
borrows' offsets are read from. -/
def callPaths (callee : Boundary T K) (site : CallSite) : List CodePath :=
  site.args.flatMap (fun
    | .ref paths => paths
    | .byValue _ place offsets _ => place.toList ++ offsets) ++
    (callee.cut.substRow site.args).map (·.access.path) ++ site.selectors.map (·.2) ++ site.borrowOffsets.map (·.2)

/-- Whether the key sets the reference arguments depend on are the call's
selectors [PRE-1]. -/
def OverlapAt.sameSelectors (o : OverlapAt T) (st : AState T) (args : List (Arg T)) (site : CallSite) : Bool :=
  ((List.range args.length).all fun i =>
    match args[i]? with
    | some (.ref p) => (dependenciesOf st p).all fun d =>
        site.selectors.any fun s => s.1 == i && o.resolve s.2 == some d.selector
    | _ => true) &&
    site.selectors.all fun s =>
      match args[s.1]? with
      | some (.ref p) => (dependenciesOf st p).any fun d => o.resolve s.2 == some d.selector
      | _ => false

/-- The place a reference argument writes: the entries borrow that the call's own node formed
for it (`ReadBodies.callArguments`), or the place itself. -/
def Ctx.writtenArg (c : Ctx T) (p : RPlace T) : RPlace T :=
  match p with
  | ⟨.binding x, [.deref]⟩ => ((c.body.nodes[c.node]?).bind fun n => n.evs.findSome? fun
      | .formEntries y m _ i => if y == x then some (m.extend [.keys i]) else none
      | _ => none).getD p
  | _ => p

/-- The places that evaluating the offsets, endpoints and keys written in a place reads, those
an offset's own place writes before it. An offset the body has no entry for leaves none. -/
def Ctx.offsetReads (c : Ctx T) : Nat → RPlace T → Option (List (RPlace T))
  | 0, _ => none
  | n + 1, p => (((writtenSteps c p).2.flatMap StepR.syms).mapM fun i =>
      match c.body.capturedFrom.lookup i with
      | none => none
      | some none => some []
      | some (some q) => (c.offsetReads n q).map (· ++ [q])).map List.flatten

/-- The reads of a reference argument's offsets [GRAM-13]. An offset is captured after the ones
its own place writes, so their number bounds the nesting. -/
def Ctx.argumentReads (c : Ctx T) (p : RPlace T) : Option (List (RPlace T)) :=
  c.offsetReads (c.body.capturedFrom.length + 1) (c.writtenArg p)

-- spec EFF-5 6976b8d963d284c0
/-- Whether the reads the call lists for its borrows' offsets are those of its reference
arguments, each under the argument that writes it: no read is left out, and none is another
argument's or no argument's [EFF-5]. -/
def OverlapAt.sameBorrowOffsets (o : OverlapAt T) (c : Ctx T) (st : AState T) (args : List (Arg T)) (site : CallSite) : Bool :=
  ((List.range args.length).all fun i =>
    match args[i]? with
    | some (.ref p) => (c.argumentReads p).any fun reads => reads.all fun q => (Kernel.resolve st q).all fun l =>
        site.borrowOffsets.any fun s => s.1 == i && o.resolve s.2 == some l
    | _ => true) &&
    site.borrowOffsets.all fun s =>
      match args[s.1]? with
      | some (.ref p) => (c.argumentReads p).any fun reads => reads.any fun q => (Kernel.resolve st q).any fun l =>
          o.resolve s.2 == some l
      | _ => false

/-- Whether the callee's row substituted at the call is one set of accesses in
both views, chapter 9's cut (`Boundary.cut`). -/
def OverlapAt.sameEffects (o : OverlapAt T) (st : AState T) (off : Nat) (effects : List CallEffect)
    (sub : List (Nat × RowCat × RPlace T)) : Bool :=
  sub.all (fun (i, k, p) => (Kernel.resolve st p).all fun l => effects.any fun e =>
    e.arg == i + off && e.access.write == (k == .writes) && o.resolve e.access.path == some l) &&
    effects.all fun e => sub.any fun (i, k, p) =>
      e.arg == i + off && e.access.write == (k == .writes) &&
        (Kernel.resolve st p).any fun l => o.resolve e.access.path == some l

/-! ## What forming a reference reads -/

/-- The places an event forms a reference to by a `borrow_expr` written in it:
a binding's or a rebinding's, a range's and a map's entries', a reference
argument's, an exchange's two, an end take's window and a match's scrutinee. A
`borrow_expr` that only passes on a reference variable has no step of its own
(`writtenSteps`). -/
def Ev.formedPlaces (c : Ctx T) : Ev T → List (RPlace T)
  | .formRef _ p => [p]
  | .formRange _ b lo hi => ((c.body.placeTy c.tc b).map fun t => b.extend [.range t lo hi]).toList
  | .formEntries _ m _ i => [m.extend [.keys i]]
  | .swap p q => [p, q]
  | .pop b _ | .selectRef b .. => [b]
  | e => e.refArgs

-- spec REF-1 d155d2c814af9168
/-- The locations an event reads by forming references: where a subscript the
`borrow_expr` itself writes has a base with a `head`, which decides the slot
the subscript selects, forming the reference reads the place it names. A
subscript of a reference formed earlier was read when that one was formed, so
only the steps written here count (`writtenSteps`). Forming `&s[i]` also reads
`s[i].len` and forming `&s.all` reads `s.len`, the length each captures
[REF-4]. The machine's word for the one is the boundaries of the whole run,
which do not tell its segments apart, so the location says which is read. -/
def Ev.formationReads (c : Ctx T) (st : AState T) (e : Ev T) : List (Loc T) :=
  (e.formedPlaces c).flatMap fun p =>
    let written := (writtenSteps c p).2
    (if written.any fun s => s.baseTy?.any fun t => (c.tc.subscript t).reads then Kernel.resolve st p else []) ++
      match written.getLast? with
      | some (.segment ..) => (Kernel.resolve st p).map (·.extend [.measure Layout.len])
      | some (.segAll _) => (Kernel.resolve st (p.take (p.steps.length - 1))).map (·.extend [.measure Layout.len])
      | _ => []

/-! ## What a source reads by name -/

/-- The places an event's source reads the value of, beside its guard's: its
operands, a tested, selected or plainly read place, each handle, a key set and an
update's target. The reads that resolve them are not among them
(`resolveAccesses`). -/
def Ev.readPlaces (e : Ev T) : List (RPlace T) :=
  (e.operands.filterMap fun
    | .use p _ => some p
    | .lit _ => none) ++
    match e with
    | .read p | .branch p | .test p _ | .handle _ p | .decide p _ | .update p .. => [p]
    | .atomicBegin x p g => (g.named x p).map (·.2)
    | .formEntries _ _ keys _ => [keys]
    | _ => []

/-- The locations of the places an event's source reads the value of, its
guard's in the state the statement begins with [SHARE-2]. -/
def Ev.sourceReads (c : Ctx T) (st : AState T) (e : Ev T) : List (Loc T) :=
  (e.readPlaces ++ e.writtenEvent.operandPlaces c.body).flatMap (Kernel.resolve st) ++
    (e.guardPlaces.flatMap fun p => p :: p.innerPlaces c.body).flatMap (Kernel.resolve (evStep c st e).1)

/-! ## The relation's clauses about the program -/

section Clauses
variable (tc : TypeCells T) (pr : Nat → Nat → Query T → Bool) (bodies : OwnProgram T)
  (prog : Prog T K) (states : String → Nat → OverlapAt T) (vm : ViewMap)

/-- Each function of chapter 7's program is chapter 9's of a name of its own,
and those are all of chapter 9's. -/
def functionsAgree : Bool :=
  decide ((List.range bodies.length).map vm.name).Nodup &&
    ((List.range bodies.length).all fun k => (prog.fn? (vm.name k)).isSome) &&
    prog.all fun f => (List.range bodies.length).any fun k => vm.name k == f.name

/-- Whether `ok` holds of each function's body and chapter 9's function. -/
def functionsAll (ok : Nat → Body T → Fn T K → Bool) : Bool :=
  (List.range bodies.length).all fun k =>
    match bodies[k]?, prog.fn? (vm.name k) with
    | some b, some f => ok k b f
    | _, _ => true

/-- The parameters, distinct by name, and the result types, in order [FN-1],
are the same. -/
def signaturesAgree : Bool :=
  functionsAll bodies prog vm fun _ b f =>
    decide (f.boundary.params.map (·.name)).Nodup && decide (b.params = f.boundary.bodyParams) &&
      decide (f.boundary.results = b.results)

/-- Each body is numbered (`BodyView.numbered`), the first executable
node from its entry is the image of node 0, each
node's number is one of the body's, and the roots an atomic statement opens
are those chapter 7's body binds, each with the type its declaration gives. A function with no body has none in either
view. -/
def bodiesAgree : Bool :=
  functionsAll bodies prog vm fun k b f =>
    match f.body with
    | none => b.nodes.isEmpty
    | some v => v.numbered && firstExecution v v.vertices v.entry == some (vm.node k 0) &&
      (List.range b.nodes.length).all fun j =>
        decide (vm.node k j < v.nodes.length) &&
          (decide ((states (vm.name k) (vm.node k j)).openedNames = b.atomicBinders) &&
            (states (vm.name k) (vm.node k j)).opened.all fun (x, t) => decide (b.decl? x = some (t, .ref)))

/-- Compare the rows at every node. For a declaration without a body,
use the function's resolver at index zero once. Only path resolution is
read there, with no node, site or analysis answers required. -/
def rowsAgree : Bool :=
  functionsAll bodies prog vm fun k b f =>
    ((List.range b.nodes.length).all fun j =>
      (states (vm.name k) (vm.node k j)).sameRow f.boundary.row b.row) &&
    (f.body.isSome || (states (vm.name k) 0).sameRow f.boundary.row b.row)

/-- Whether node `n` of chapter 9 is one an event of function `fn` makes: a
call of the same function, begun as a start where the event starts it, with
as many destinations, a marked call to the enclosing function ending in a
transfer; or a return of as many values as chapter 9's writes, or of at most
one where that writes none. A failure exit returns one value [ERR-3]. -/
def sameNode (fn : Nat) (n : NodeView T) : Ev T → Bool
  | .call f _ _ ds tail =>
    match n with
    | .call site dests => !tail && site.callee == vm.name f && !site.starts && dests == ds.length
    | .tail site facts =>
      tail && site.callee == vm.name f && (!facts.directSelf || site.callee == vm.name fn) && ds.isEmpty
    | _ => false
  | .update _ f _ _ =>
    match n with
    | .call site _ => site.callee == vm.name f && !site.starts
    | _ => false
  | .start f _ dest =>
    match n with
    | .call site dests => site.callee == vm.name f && site.starts && dests == dest.toList.length
    | _ => false
  | .ret ss _ =>
    match n with
    | .ret written => (written.isEmpty && decide (ss.length ≤ 1)) || ss.length == written.length
    | .propagate .. => ss.length == 1
    | _ => false
  | _ => true

/-- The function an event passes control or arguments to. -/
def Ev.callee? : Ev T → Option Nat
  | .call f .. | .update _ f .. | .start f .. => some f
  | _ => none

/-- Each event stands at the node it is one of (`sameNode`), and its callee is
a function of the program. -/
def nodesAgree : Bool :=
  functionsAll bodies prog vm fun k b f =>
    match f.body with
    | none => true
    | some v => (List.range b.nodes.length).all fun j =>
      match b.nodes[j]? with
      | some node => node.evs.all fun e =>
          sameNode vm k (v.node (vm.node k j)) e && e.callee?.all (· < bodies.length)
      | none => true

/-- Whether an access chapter 7 reads at a location is one chapter 9's node
contributes, a write a written one. A location under a reference parameter is
one a contributed path of its root reaches (`OverlapAt.reached`): what the path
resolves to, or, for a read, a descriptor word that says which place a position
of it selects [OP-4]. A path that names a storage's `len` reaches its word
`cap` (`StepR.positionWords`), which counts only where `total`: where the word
is a run's element total (`SAccess.ofTotal`), whether the two end a path or
what a loop-header summary has below its target (`Loc.lengthBeside`). A
location in the state of an object is at the binding of an atomic statement
chapter 9 has the body open (`OverlapAt.opened`). -/
def OverlapAt.sameAccess (o : OverlapAt T) (contributed : List PathAccess) (write total : Bool) (l : Loc T) :
    Bool :=
  !l.known.hasDeref &&
    match l.root with
    | .refParam _ => contributed.any fun a => (!write || a.write) && a.path.root == l.root &&
        (o.reached write a.path).contains l &&
          (total || (o.resolve a.path).all fun w =>
            l.known.lengthBeside != some w.known && l.lengthBeside != some w)
    | .state x => o.openedNames.contains x
    | _ => true

/-- Whether a location the source reads by name, under a reference parameter, is
one a contributed path resolves to. A word that only a position of the path
reads (`OverlapAt.reached`) is not enough: a view that says `r[i]` is read does
not say that the source reads `r^.cap` [MSR-1, EFF-2]. -/
def OverlapAt.namesRead (o : OverlapAt T) (contributed : List PathAccess) (l : Loc T) : Bool :=
  !l.known.hasDeref &&
    match l.root with
    | .refParam _ => o.names (contributed.map (·.path)) l
    | .state x => o.openedNames.contains x
    | _ => true

/-- Every access of an event, the reads of an atomic statement's guard
included, is one its node contributes (`OverlapAt.sameAccess`), each place the
source reads by name is one a contributed path names (`OverlapAt.namesRead`),
and so is an update's write of its target, which its first argument names; and
each contributed path at a reference parameter resolves step by step. -/
def accessesAt (fn : Nat) (c : Ctx T) (st : AState T) (e : Ev T) : Bool :=
  match viewAt prog states vm fn c.node with
  | none => false
  | some (_, v, n, o) =>
    (evAccesses oneRead c st 0 e ++ e.guardAccesses oneRead c st).all (fun a =>
        a.locs.all (o.sameAccess (nodeContributes prog v n) (a.kind != .read) (a.ofTotal c))) &&
      (e.sourceReads c st).all (o.namesRead (nodeContributes prog v n)) &&
      (nodeContributes prog v n).all (fun a =>
        match a.path.root with
        | .refParam _ => o.stepwise a.path
        | _ => true) &&
      match e with
      | .update p .. => (Kernel.resolve st p).all fun l =>
          !l.known.hasDeref &&
            match (((v.node n).callSite?.bind fun s => s.args[0]?) : Option CallArg) with
            | some (CallArg.byValue _ place offsets _) =>
              ((place.toList ++ offsets).filter (v.written n).contains).any fun a => o.resolve a == some l
            | _ => false
      | _ => true

/-- Every access of every event is contributed (`accessesAt`). -/
def accessesAgree : Bool :=
  programEvsAll tc pr bodies fun fn _ c st e => accessesAt prog states vm fn c st e

/-- Every read an event makes by forming a reference (`Ev.formationReads`) is
one a path its node contributes names (`OverlapAt.namesRead`), so that the
effect row and the overlap judgment of chapter 9 count it [REF-1, REF-4,
EFF-2]. -/
def formationsAt (fn : Nat) (c : Ctx T) (st : AState T) (e : Ev T) : Bool :=
  match viewAt prog states vm fn c.node with
  | none => false
  | some (_, v, n, o) => (e.formationReads c st).all (o.namesRead (nodeContributes prog v n))

/-- Every formation's read is contributed (`formationsAt`). -/
def formationsAgree : Bool :=
  programEvsAll tc pr bodies fun fn _ c st e => formationsAt prog states vm fn c st e

/-- The call an event makes has chapter 9's arguments, key sets, reads of its
borrows' offsets and substituted row, over paths that resolve step by step to locations OWN-7
judges alike in either order (`Loc.plain`). -/
def argumentsAt (fn : Nat) (c : Ctx T) (st : AState T) (e : Ev T) : Bool :=
  match e.madeCall c with
  | none => true
  | some (_, args, off) =>
    match viewAt prog states vm fn c.node with
    | none => false
    | some (_, v, n, o) =>
      match (v.node n).callSite? with
      | none => false
      | some site =>
        match boundaryOf prog site.callee with
        | none => false
        | some callee =>
          args.length == site.args.length &&
            ((List.range args.length).all fun i =>
              match args[i]?, site.args[i]? with
              | some a, some b => o.sameArg st a b && o.sameOffsets c.body st a b
              | _, _ => false) &&
            o.sameSelectors st args site && o.sameBorrowOffsets c st args site &&
            ((callPaths callee site).all fun a => o.stepwise a && (o.resolve a).any (Loc.plain tc)) &&
            match e.calledRow bodies with
            | some (sub, _) => o.sameEffects st off (callee.cut.substRow site.args) sub
            | none => true

/-- Every call is the same in both views (`argumentsAt`). -/
def argumentsAgree : Bool :=
  programEvsAll tc pr bodies fun fn _ c st e => argumentsAt tc bodies prog states vm fn c st e

/-- The part of `ViewsAgree` about the program alone. -/
def viewsAgree : Bool :=
  functionsAgree bodies prog vm && signaturesAgree bodies prog vm && bodiesAgree bodies prog states vm &&
    rowsAgree bodies prog states vm && nodesAgree bodies prog vm && accessesAgree tc pr bodies prog states vm &&
    argumentsAgree tc pr bodies prog states vm && writesFromRows bodies &&
    formationsAgree tc pr bodies prog states vm

/-- Chapter 7's bodies and chapter 9's functions describe one program under
the map `vm`: the clauses of `viewsAgree`; one table of type cells; and one
answer to each of OWN-7's questions at a node, the state's with the
function's row answering whether two roots are apart (`OverlapAt.withRow`),
which the state itself never answers. -/
structure ViewsAgree [TypeSys T] [ContractReads K] : Prop where
  program : viewsAgree tc pr bodies prog states vm = true
  cells : ∀ k j, (states (vm.name k) (vm.node k j)).tc = tc
  answers : ∀ k f, k < bodies.length → prog.fn? (vm.name k) = some f → ∀ j q,
    pr k j q = ((states (vm.name k) (vm.node k j)).withRow f.boundary).pr q
  raw : ∀ k j p q, (states (vm.name k) (vm.node k j)).pr (.apart p q) = false

end Clauses

/-! ## What typing gives of a write

Neither chapter judges these; chapter 6's typing of the source does (#762). -/

/-- The written place an event writes, a callee's substituted `writes` entry,
an update's target and an end take's window included, with what it resolves to
in the state before the event. -/
def writtenPlaces (bodies : OwnProgram T) (c : Ctx T) (st : AState T) (e : Ev T) : List (RPlace T × List (Loc T)) :=
  (evAccesses oneRead c st 0 e).filterMap (fun a => if a.kind == .read then none else a.place.map (·, a.locs)) ++
    (match e.calledRow bodies with
     | some (sub, _) => sub.filterMap fun (_, k, p) => if k == .writes then some (p, Kernel.resolve st p) else none
     | none => []) ++
    match e with
    | .update p .. | .pop p _ => [(p, Kernel.resolve st p)]
    | _ => []

/-- Whether each written place with parts resolves to locations whose known
prefixes all have parts: what holds a place with parts has parts, and a
location has the type of the path it resolves [TYPE-12, REF-1]. -/
def writtenStructural (tc : TypeCells T) (pr : Nat → Nat → Query T → Bool) (bodies : OwnProgram T) : Bool :=
  programEvsAll tc pr bodies fun _ b c st e =>
    (writtenPlaces bodies c st e).all fun (p, ls) => !b.structural tc p || ls.all fun l =>
      (List.range (l.known.steps.length + 1)).all fun k => b.structural tc (l.known.take k)

/-- Whether a location is outside every named constant. -/
def Loc.notConstant (l : Loc T) : Bool :=
  match l.root with
  | .constant _ => false
  | _ => true

/-- Whether an event writes no named constant itself. -/
def constantKeptAt (c : Ctx T) (st : AState T) (e : Ev T) : Bool :=
  (evAccesses oneRead c st 0 e).all (fun a => a.kind == .read || a.locs.all Loc.notConstant) &&
    match e with
    | .update p .. => (Kernel.resolve st p).all Loc.notConstant
    | _ => true

/-- Whether no event writes a named constant itself [SET-1]. A callee's writes
are CONST-2's (`ConstArgsUnwritten`). -/
def constantsUnwritten (tc : TypeCells T) (pr : Nat → Nat → Query T → Bool) (bodies : OwnProgram T) : Bool :=
  programEvsAll tc pr bodies fun _ _ c st e => constantKeptAt c st e

/-- Each source node has the same site in both views. A supplied point
instead names the linked function, and is its entry exactly where the
layout puts that entry. The reading owes these correspondences and #2088
owes one valuation meeting both chapters' statements. -/
structure RunsAgree {P Ty : Type} (vm : ViewMap) (nodeOf : NodeMap P Ty) (r : Realization T P)
    (val : Machine P → Frame P → Valuation) : Prop where
  site : ∀ pt fn j, nodeOf pt = some (fn, j) → r.site pt = some (vm.name fn, vm.node fn j)
  placed : ∀ pt name i, r.site pt = some (name, i) → ∃ fn j, nodeOf pt = some (fn, j)
  values : ∀ m f, r.val m f = val m f
  supplied : ∀ pt a, nodeOf.supplied pt = some a →
    nodeOf pt = none ∧ r.supplied pt = some (vm.name a.fn) ∧
      (a.entry = true ↔ r.entry (vm.name a.fn) = some pt)
  marked : ∀ pt name, r.supplied pt = some name → ∃ a, nodeOf.supplied pt = some a

omit [DecidableEq T] in
/-- A linked point cannot acquire a source site through the reverse map. -/
theorem RunsAgree.no_site {P Ty : Type} {vm : ViewMap} {nodeOf : NodeMap P Ty} {r : Realization T P}
    {val : Machine P → Frame P → Valuation} (h : RunsAgree vm nodeOf r val)
    {pt : P} {a : SuppliedPoint Ty} (atPoint : nodeOf.supplied pt = some a) : r.site pt = none := by
  cases site : r.site pt with
  | none => rfl
  | some pair =>
    obtain ⟨_, _, node⟩ := h.placed pt pair.1 pair.2 site
    cases (h.supplied pt a atPoint).1.symm.trans node

omit [DecidableEq T] in
/-- A supplied start reads its result walk at the declaration of the
actual entry. The shared layout rules out the same instance's resume. -/
theorem RunsAgree.supplied_start {P Ty : Type} {vm : ViewMap} {nodeOf : NodeMap P Ty}
    {r : Realization T P} {val : Machine P → Frame P → Valuation}
    {tc : TypeCells Ty} {prog : OwnProgram Ty} {pt next : P} {a : SuppliedPoint Ty}
    {args : List (String × Held)} {dest : Option Place} {walk : Option (Owned → List ObjId)}
    (h : RunsAgree vm nodeOf r val) (marked : nodeOf.supplied pt = some a)
    (ok : StartWalkAgrees tc prog nodeOf (.start pt args dest next walk)) :
    r.entry (vm.name a.fn) = some pt ∧ walk = startResultWalk tc prog[a.fn]? dest.isSome := by
  obtain ⟨absent, _, phase⟩ := h.supplied pt a marked
  obtain ⟨fn, entered, eq⟩ := ok
  unfold NodeMap.entryFunction at entered
  rw [absent, marked] at entered
  cases first : a.entry with
  | false => simp [first] at entered
  | true =>
    have same : a.fn = fn := by simpa [first] using entered
    subst fn
    exact ⟨phase.mp first, eq⟩

/-- What the store before a step owes to `apartGround` at two places a node's
answers hold apart: wherever two entries of chapter 7's row cover them, one a
`writes` entry, or one covers the first and the second is a constant, both
paths select and select nothing in common, not even the base of a range
(`coveringPathsApart`). An entry of chapter 7's row ends before a position, so
#2018 owes that both select and that neither selects the base of a range the
other selects; #814 owes that their places do not overlap, from part L4's
`rowsApartHeld`. -/
def EntriesApartAt (tc : TypeCells T) (pr : Query T → Bool) (b : Body T) (val : Valuation) (st : Store) (act : ActId)
    (p q : RPlace T) : Prop :=
  ∀ e ∈ b.row, ∀ x, p.root = .refParam x →
    (∀ f ∈ b.row, ∀ y, q.root = .refParam y → entryCovers tc pr x false p e = true →
      entryCovers tc pr y false q f = true → (e.cat = .writes ∨ f.cat = .writes) →
      coveringPathsApart tc val st act e.path.place f.path.place = true) ∧
    ∀ c, q.root = .constant c → entryCovers tc pr x true p e = true →
      coveringPathsApart tc val st act e.path.place ⟨.constant c, []⟩ = true

/-- `EntriesApartAt` at every running frame, in the activation it is read in and up
to the first launch that takes a permission (#2118 owes the rest), for the places its node's answers
hold apart, asked in the order the answer has and, for a constant named
first, in the other. -/
def CutEntriesApart {C P : Type} [Code C P] [PointReading P] (c : C) (env : Env) (tc : TypeCells T)
    (pr : Nat → Nat → Query T → Bool) (bodies : OwnProgram T) (nodeOf : P → Option (Nat × Nat))
    (val : Machine P → Frame P → Valuation) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat) (b : Body T),
    OrderedFrame c env m s st f → nodeOf f.point = some (fn, j) → bodies[fn]? = some b →
    ∀ p q, pr fn j (.apart p q) = true → EntriesApartAt tc (pr fn j) b (val m f) m.store f.readAct p q ∧
      ((∃ k, p.root = .constant k) → EntriesApartAt tc (pr fn j) b (val m f) m.store f.readAct q p)

end Kernel
