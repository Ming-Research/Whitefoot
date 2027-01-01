module

public import Whitefoot.RowPrefix
public import Whitefoot.StatementHeaders
public import Whitefoot.StuckOwners

/-!
# What a row attempts, whether or not it completes

`RealizesProgram` compares what a completed row did with its node. It says
nothing of a row that is stuck, since such a row makes no step. The
statements of part L4 on stuck reasons need the comparison for those rows
too: each access a row attempts is its node's next, whether or not the store
lets it happen. `RowsAttemptTheirNode` says so, beside `RealizesProgram`,
and does not say that an attempted access is defined. A completed row that
claims only words and realizes its node meets it (`attempts_of_realized`), so it
adds nothing about the rows `RealizesProgram` already judges.

The other premises here are read of what no row shows: whether an atomic
statement's header is read-only as its handle is, and which place each read of
its guard names (`HeadersMatchTheirStatements`); that a statement on a
read-only handle writes nothing of its state (`readOnlyStatesKept`); that the roots and subscripts of a program's places, a guard's included, name
bindings the state holds (`programPlacesNamed`); and that a result no binding
receives owns nothing (`resultsReceived`).
-/

@[expose] public section


namespace Kernel

/-! ## Following a row -/

/-- What comes next in a row: an access, with the value a write would store;
a stuck reason the row gives itself; or its end. -/
inductive Attempt where
  | access (a : Access) (value : Option Held)
  | outside (why : String)
  | finish

/-- What a row does next, its place taken through the member's copies as
`execRow` takes it. -/
def Row.attempt {P : Type} (r : StrandReach) : Row P → Attempt
  | .read p _ => .access { kind := .read, place := p.redirectBy r.redirect } none
  | .consume p _ mark => .access { kind := .consume, place := p.redirectBy r.redirect, updateTarget := mark } none
  | .write p v _ => .access { kind := .write, place := p.redirectBy r.redirect } (some v)
  | .claim p _ _ => .access { kind := .write, place := p.redirectBy r.redirect, claim := true } none
  | .outside why => .outside why
  | .finish _ => .finish

/-- What the word a claim is at holds after the claim, made in the store `now`
[SHARE-3]: the value the claim writes, or the one it found where it writes
none. `Row.attempt` cannot give it, since the claim computes it from the value
it finds. -/
def Row.claimed {P : Type} (r : StrandReach) (now : Store) : Row P → Option Held
  | .claim p update _ => (now.get? (p.redirectBy r.redirect)).map fun old => (update old).getD old
  | _ => none

/-- Whether `check` holds at each point an execution of a row reaches, given
the store and the records there: before each access it attempts, the one it is
stuck at included, and at its end. The row goes on as `execRow` does
(`attempt_made`). -/
def Row.attemptsAll {P : Type} (r : StrandReach) (check : Row P → Store → List RowEvent → Bool) :
    Row P → Store → List RowEvent → Bool
  | .read p k, s, acc =>
    check (.read p k) s acc &&
      let a : Access := { kind := .read, place := p.redirectBy r.redirect }
      match a.defined s r.holding, s.get? a.place with
      | true, some h => attemptsAll r check (k h) s (acc ++ [.access a none])
      | _, _ => true
  | .consume p k mark, s, acc =>
    check (.consume p k mark) s acc &&
      let a : Access := { kind := .consume, place := p.redirectBy r.redirect, updateTarget := mark }
      match a.defined s r.writeHolding, s.get? a.place, s.put a.place none with
      | true, some h, some s' =>
        attemptsAll r check (k h) s' (acc ++ [.access a (if mark then some h else none)])
      | _, _, _ => true
  | .write p v next, s, acc =>
    check (.write p v next) s acc &&
      let a : Access := { kind := .write, place := p.redirectBy r.redirect }
      match a.defined s r.writeHolding, s.put a.place (some v) with
      | true, some s' => attemptsAll r check next s' (acc ++ RowEvent.ofWrite a a.place v)
      | _, _ => true
  | .claim p update k, s, acc =>
    check (.claim p update k) s acc &&
      let a : Access := { kind := .write, place := p.redirectBy r.redirect, claim := true }
      match a.defined s r.writeHolding, s.get? a.place with
      | true, some old =>
        match update old with
        | none => attemptsAll r check (k old) s (acc ++ [.access a none])
        | some new =>
          match s.put a.place (some new) with
          | some s' => attemptsAll r check (k old) s' (acc ++ [.access a (some new)])
          | none => true
      | _, _ => true
  | .outside why, s, acc => check (.outside why) s acc
  | .finish c, s, acc => check (.finish c) s acc

/-! ## The comparison at one attempt -/

section
variable {Ty : Type} [DecidableEq Ty]

omit [DecidableEq Ty] in
/-- What the static access at index `m` leaves at its place, `ws` naming what
each writing access among them leaves, in order (`evWrites`); `none` where
that access does not write. -/
def writeEntryAt : Nat → List (SAccess Ty) → List (Written Ty) → Option (Written Ty)
  | _, [], _ => none
  | 0, sa :: _, ws => if sa.kind == .write then ws.head? else none
  | m + 1, sa :: sas, ws => writeEntryAt m sas (if sa.kind == .write then ws.tail else ws)

/-- What the static access at index `m` of the events from index `k` on
leaves at its place, `n` accesses having been made before them. -/
def nodeWriteAt (kw : ReadWidths) (c : Ctx Ty) (before : Nat → Option Store) (accs : List Access) :
    Nat → Nat → AState Ty → List (Ev Ty) → Nat → Option (Written Ty)
  | _, _, _, [], _ => none
  | k, n, st, e :: es, m =>
    let sas := evAccesses kw c st k e
    if m < sas.length then writeEntryAt m sas (evWrites kw c st before accs k n e)
    else nodeWriteAt kw c before accs (k + 1) (n + sas.length) (evStep c st e).1 es (m - sas.length)

/-- Whether a write of `v` leaves what `Written` says: a reference where the
node's event writes one. `Written.leaves` leaves that to the checks on a
completed row that compare the reference itself, which read the row's records
to its end. -/
def Written.stores (tc : TypeCells Ty) (v : Held) : Written Ty → Bool
  | .reference => v.targets.isSome
  | w => w.leaves tc (some v)

/-- Whether each reference recorded so far for a binding the node forms is
the one it forms, in order: `matchRefRecords` for a row that may end early. A
record that is no source binding's is judged only in a completed row, whose
final store that judgment reads. That each such binding's write leaves a
record is not said here but of the write (`Written.stores`). -/
def recordsFollow (tc : TypeCells Ty) (val : Valuation) (st : Store) (act : ActId) :
    List (RefCapture Ty) → List RowEvent → Bool
  | _, [] => true
  | bs, .access .. :: rows => recordsFollow tc val st act bs rows
  | [], .refBind .. :: rows => recordsFollow tc val st act [] rows
  | b :: bs, .refBind r ts base :: rows =>
    if r == .binding act b.name then b.matchesRecord tc val st act ts base && recordsFollow tc val st act bs rows
    else recordsFollow tc val st act (b :: bs) rows

/-- `rowSources` of the events whose accesses are all among the first `n` of
the row. -/
def rowSourcesTo (c : Ctx Ty) (prog : OwnProgram Ty) (val : Valuation) (entry : Store)
    (rt : Store → Root → Option Ty) (act : ActId) (before : Nat → Option Store) (n : Nat) :
    CaptureState Ty → List (Ev Ty) → Bool
  | _, [] => true
  | s, e :: es =>
    if n < s.accesses + (evAccesses (keyWidths val) c s.input s.index e).length then true
    else eventSources c prog val entry rt act before s e &&
      rowSourcesTo c prog val entry rt act before n (captureEvent c val act before s e) es

/-- `variantHeld` of the selections whose operand is read among the accesses
`accs` made so far, for a row that may end early: an event's accesses are
counted from index `n`, and a selection's operand is taken by its first ones.
A selection whose operand is still to be read is not judged. -/
def variantsHeldTo (kw : ReadWidths) (c : Ctx Ty) (before : Nat → Option Store) (accs : List Access) :
    Nat → Nat → AState Ty → List (Ev Ty) → Bool
  | _, _, _, [] => true
  | k, n, st, e :: es =>
    ((match e with
      | .select l _ _ _ => decide (accs.length < n + (leafAccesses kw c st l).length)
      | _ => true) || variantHeld kw c st before accs n e) &&
      variantsHeldTo kw c before accs (k + 1) (n + (evAccesses kw c st k e).length) (evStep c st e).1 es

/-- Whether what a row does next, after the records `acc`, is its node's next
access. The records so far are the node's, their bound references
(`recordsFollow`) and the sources of those (`rowSourcesTo`) included. The
access is at a place one of the static access's locations selects
(`accessMatches`), its written place as the step resolves it then
(`accessHeld`), and a write stores what the node's event gives it
(`nodeWriteAt`): its value, or a reference where the event writes one
(`Written.stores`). Each owned selection whose operand is read by then took a
value of the variant its event names (`variantsHeldTo`), as the branch that
enters the arm tested: without it the fields the selection binds would hold
values of another variant's, and a read of a part of one could be stuck. The
access is a claim only where it is the event's access of a cell's word, and then
exactly where the event claims (`accessMatches`), and leaves there what the
event says a write leaves (`Row.claimed`) [SHARE-3]. An update's first
argument is compared with the control's destination only once the row ends
with a control, so here its own place stands for that. A reason the row gives
itself is not one of chapter 7's.

The access is not said to be defined: whether its place exists, holds a value
and admits it is what the statements on stuck reasons conclude. The read of a
byte of a map's key is compared with that byte where its place holds a value
(`keyHeld`). -/
def attemptRealizes {P : Type} (c : Ctx Ty) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (r : StrandReach) (frames : List (Frame P)) (val : Valuation) (entry : Store) (act : ActId)
    (before : Nat → Option Store) (st0 : AState Ty) (node : Node Ty)
    (row : Row P) (now : Store) (acc : List RowEvent) : Bool :=
  let accs := RowEvent.accesses acc
  let rt := stackRootTy prog nodeOf frames
  recordsFollow c.tc val entry act (nodeCaptures c val act before st0 node.evs) acc &&
    rowSourcesTo c prog val entry rt act before accs.length ⟨st0, 0, 0, []⟩ node.evs &&
    variantsHeldTo (keyWidths val) c before accs 0 0 st0 node.evs &&
    match row.attempt r with
    | .finish => true
    | .outside why => stuckOwner why != some .ownership
    | .access a value =>
      ((nodeAccesses (keyWidths val) c st0 node.evs)[accs.length]?).any fun sa =>
        (!a.claim || sa.isWord) && accessMatches c.tc val entry now act [a.place] a sa && accessHeld c val entry now (rt now) act acc a sa &&
          (value.all fun v =>
            (nodeWriteAt (keyWidths val) c before accs 0 0 st0 node.evs accs.length).any (·.stores c.tc v)) &&
          (row.claimed r now).all fun v =>
            (nodeWriteAt (keyWidths val) c before accs 0 0 st0 node.evs accs.length).any (·.stores c.tc v)

end

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- Whether what is left of a row can be of `node`, as far as the references the
node prepares go: the row of a node that prepares any ends by going to a point
that saves exactly them, each under its name with the value its variable holds
[PAR-1]. -/
def savesPrepared [PointReading P] (act : ActId) (node : Node Ty) (row : Row P) (now : Store) : Bool :=
  (node.evs.all fun e => e.preparedName.isNone) || match row with
    | .finish (.goto q) => (PointReading.saved q).any fun refs =>
      node.evs.map Ev.preparedName == refs.map (fun x => some x.1) &&
        refs.all fun x => (now.root? (.binding act x.1)).any x.2.sameRef
    | .finish _ | .outside _ => false
    | _ => true

/-- At every running frame, each access its row attempts, completed or stuck,
is its node's next (`attemptRealizes`), and the row saves the references its
node prepares (`savesPrepared`). Part L2's construct table owes it, as
it owes `RealizesProgram` for the rows that complete. -/
def RowsAttemptTheirNode [PointReading P] (R : Realized C P Ty) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat) (c : Ctx Ty) (a : AState Ty)
    (node : Node Ty),
    OrderedFrame R.code R.env m s st f → R.nodeOf f.point = some (fn, j) →
    nodeAt? R.tc R.prog R.pr fn j = some (c, a, node) →
    (Code.rowAt R.code f.point f.act).attemptsAll st.reach
      (attemptRealizes c R.prog R.nodeOf st.reach (readFrames R.nodeOf st.frames) (R.val m f) m.store f.readAct
        (rowStoreBefore R.code m st f) a node) m.store [] = true ∧
      (Code.rowAt R.code f.point f.act).attemptsAll st.reach
        (fun row now _ => savesPrepared f.readAct node row now) m.store [] = true

/-- Whether an exchange among a node's events, the first at index `k` after `n`
accesses, has only its two reads and two writes left once the row has made
`made` accesses. How many accesses find its places is `evAccesses`' to say. -/
def exchangeNext (kw : ReadWidths) (c : Ctx Ty) (made : Nat) : Nat → Nat → AState Ty → List (Ev Ty) → Bool
  | _, _, _, [] => false
  | k, n, st, e :: es =>
    let upTo := n + (evAccesses kw c st k e).length
    (match e with
      | .swap _ _ => made + 4 == upTo
      | _ => false) || exchangeNext kw c made (k + 1) upTo (evStep c st e).1 es

/-- Where a row stands at an exchange of two places, that exchange is an event
of its node. The judgment of OP-11 is of the event, and `RowsAttemptTheirNode`
compares each access apart, so without this a node whose other events read two
places and then write them would pass for the exchange and go unjudged. Both
rows that exchange two places are such: that of `swap` in the source and that
of the supplied definition of `swap`, whose own body has the event, since a
call has no access at its callee's places. -/
def ExchangesAtTheirEvents (R : Realized C P Ty) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat) (c : Ctx Ty) (a : AState Ty)
    (node : Node Ty),
    RunningFrame R.code R.env m s st f → R.nodeOf f.point = some (fn, j) →
    nodeAt? R.tc R.prog R.pr fn j = some (c, a, node) →
    ∀ (p q : Place) (next : Row P) (now : Store) (acc : List RowEvent),
      RowPrefix st.reach (Code.rowAt R.code f.point f.act) m.store (Row.exchange p q next) now acc →
      exchangeNext (keyWidths (R.val m f)) c (RowEvent.accesses acc).length 0 0 a node.evs = true

end

/-! ## An atomic statement's header -/

/-- Whether `check` holds of each read an evaluation of a guard's test
attempts, given the reads before it, and of a reason the test gives itself.
The evaluation goes on as `evalTest` does. -/
def Test.attemptsAll (holding : List ObjId) (check : Test → List Access → Bool) :
    Test → Store → List Access → Bool
  | .read p k, s, acc =>
    check (.read p k) acc &&
      let a : Access := { kind := .read, place := p }
      match p.root, a.defined s holding, s.get? p with
      | .word _, _, _ => true
      | _, true, some h => attemptsAll holding check (k h) s (acc ++ [a])
      | _, _, _ => true
  | .result _, _, _ => true
  | .outside why, _, acc => check (.outside why) acc

section
variable {Ty : Type} [DecidableEq Ty]

/-- The reads the guard of a node's atomic statement makes at the point, in
order (`Ev.guardAccesses`). -/
def guardReads (kw : ReadWidths) (c : Ctx Ty) (st0 : AState Ty) (node : Node Ty) : List (SAccess Ty) :=
  match node.evs with
  | [e] => e.guardAccesses kw c st0
  | _ => []

/-- Whether what a guard's test attempts after the reads `acc` is the next
read its statement's guard makes, in the store `now`: at a place that read's
locations select (`accessMatches`), its written place as resolved then
(`accessHeld`). A reason the test gives itself is not one of chapter 7's. The
read is not said to be defined. -/
def guardRealizes {P : Type} (c : Ctx Ty) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (frames : List (Frame P)) (val : Valuation) (now : Store) (act : ActId) (st0 : AState Ty)
    (node : Node Ty) (t : Test) (acc : List Access) : Bool :=
  match t with
  | .read p _ =>
    let a : Access := { kind := .read, place := p }
    ((guardReads (keyWidths val) c st0 node)[acc.length]?).any fun sa =>
      accessMatches c.tc val now now act [p] a sa &&
        accessHeld c val now now (stackRootTy prog nodeOf frames now) act [] a sa
  | .outside why => stuckOwner why != some .ownership
  | .result _ => true

end

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The header of a begun atomic statement is its statement's: at the point it
is read-only exactly where the handle of the statement's target is [SHARE-2],
and each read its guard attempts there, completed or stuck, is the next one the
statement's guard makes (`guardRealizes`). A guard is evaluated once its strand owes
nothing, has read the one-word cells its header lists (a source's statement
lists none), and no other statement holds any object the statement names
(`atomicStep`); every step of the block comes after it.
`controlMatches` does not read the header a begin carries, so
`RealizesProgram` compares neither; part L2's construct table owes this. -/
def HeadersMatchTheirStatements [PointReading P] (R : Realized C P Ty) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (callers : List (Frame P)) (o : ObjId)
    (h : Atomic) (seen : List (Held × Nat)) (next : P) (fn j : Nat) (c : Ctx Ty) (a : AState Ty)
    (node : Node Ty),
    OrderedAt R.code R.env m → m.ended = none → m.strand? s = some st →
    st.pending = [] → st.mode = .atomic o h seen next → h.words[seen.length]? = none →
    (h.held o).any (fun i => m.strands.any fun x => x.id != st.id && x.holding.contains i) = false →
    st.frames = f :: callers →
    R.nodeOf f.point = some (fn, j) → nodeAt? R.tc R.prog R.pr fn j = some (c, a, node) →
    h.readOnly = readOnlyStatement c node ∧ (h.test (seen.map (·.1))).attemptsAll (h.held o)
      (guardRealizes c R.prog R.nodeOf (readFrames R.nodeOf st.frames) (R.val m f) m.store f.readAct a node)
      m.store [] = true

theorem HeadersMatchTheirStatements.readOnly [PointReading P] {R : Realized C P Ty} (h : HeadersMatchTheirStatements R) :
    HeadersReadOnly R :=
  fun m s st f callers o hd seen next fn j c a node path live found due mode words free frames point at' =>
    (h m s st f callers o hd seen next fn j c a node path live found due mode words free frames point at').1

end

/-! ## The form of a program's places, states and results -/

section
variable {Ty : Type}

/-- The captured values an event's places are resolved with, those its guard
reads included. -/
def Ev.captures (e : Ev Ty) : List Sym :=
  ((e.places ++ e.guardPlaces).flatMap (·.steps.flatMap StepR.syms)) ++
    match e with
    | .formRange _ _ lo hi => [lo, hi]
    | _ => []

/-- The captured values an event's places take as offsets or endpoints, those
its guard reads included. -/
def Ev.offsets (e : Ev Ty) : List Sym :=
  ((e.places ++ e.guardPlaces).flatMap (·.steps.flatMap StepR.offsets)) ++
    match e with
    | .formRange _ _ lo hi => [lo, hi]
    | _ => []

variable [DecidableEq Ty]

/-- Whether none of the accesses reads one of the bindings `xs` after an
earlier one consumed it. -/
def readsKept (xs : List String) : List (SAccess Ty) → Bool
  | [] => true
  | a :: as =>
    (a.kind != .consume || xs.all fun x => !(a.locs.any fun l => l.root == .binding x) ||
      as.all fun b => b.kind != .read || !b.locs.contains (bindingLoc x)) && readsKept xs as

/-- Whether the state holds a value in binding `x`: it is live, or it is a
reference variable that is valid, as a map's key is read through [OWN-17,
REF-2, OP-4]. -/
def AState.readable (st : AState Ty) (x : String) : Bool :=
  st.live.contains x || (st.holders.find? (·.name == x)).any (·.invalid.isNone)

/-- The same root, type and binding checks for an integer operand as
for an explicit read. Guard holders include the newly bound states. -/
def operandNamed (c : Ctx Ty) (before st : AState Ty) (q : RPlace Ty) : Bool :=
  (match q.root with | .binding _ | .constant _ => true | _ => false) &&
  (accessRejection c st q).isNone && stepsTyped c.tc c.body q &&
  layoutTyped c.tc c.body q && keysTyped c.tc c.body q &&
  ((q.steps.flatMap StepR.syms).all fun i =>
    (c.body.syms.find? (·.1 == i)).all fun s => before.readable s.2) &&
  ((q.steps.flatMap StepR.offsets).all fun i =>
    (c.body.syms.find? (·.1 == i)).all fun s => !c.body.isRef s.2)

def operandsNamed (c : Ctx Ty) (st : AState Ty) (e : Ev Ty) : Bool :=
  let ps := e.operandPlaces c.body
  let gs := e.guardPlaces.flatMap (·.innerPlaces c.body)
  ps.all (operandNamed c st st) && gs.all (operandNamed c st (evStep c st e).1) &&
    readsKept ((ps.flatMap fun p => p.steps.flatMap StepR.syms).filterMap fun i =>
      (c.body.syms.find? (·.1 == i)).map (·.2)) (evAccesses oneRead c st 0 e)

/-- Whether each place an event of a reached node names, or its guard reads,
is rooted at a binding or a named constant, and each captured value it is
resolved with is read from a binding that holds one then: a live binding or a
valid reference variable before the event (`AState.readable`), consumed by no
earlier access of it [OWN-17, REF-2]. An offset or endpoint is the value of an
integer binding, never a reference variable's, while a composite subscript such as `xs[r^]` names its
own place, checked at the selector after earlier operands. That no write is of a constant [CONST-2] is
`rowsCover`'s. Part L2's construct table gives a program this form once #762
reads both views of it from one source. -/
def programPlacesNamed (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) : Bool :=
  programEvsAll tc pr prog fun _ b c st e =>
    operandsNamed c st e &&
    ((e.places ++ e.guardPlaces).all fun p => match p.root with
      | .binding _ | .constant _ => true
      | _ => false) &&
    (e.captures.all fun i => (b.syms.find? (·.1 == i)).all fun s => st.readable s.2) &&
    (e.offsets.all fun i => (b.syms.find? (·.1 == i)).all fun s => !b.isRef s.2) &&
    readsKept (e.captures.filterMap fun i => (b.syms.find? (·.1 == i)).map (·.2)) (evAccesses oneRead c st 0 e)

/-- Whether no reached event writes or consumes a part of the state of a
statement on a read-only handle: by an access of its own, by a callee's
`writes` entry substituted at the call, or by the result an update's callee
returns to its target [SHARE-2, EFF-5]. Chapter 7's analysis does not judge
it. Part L2's construct table gives a program this form once #762 reads both
views of it from one source, since chapter 12's judgment of the statement
refuses such a write. -/
def readOnlyStatesKept (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) : Bool :=
  programEvsAll tc pr prog fun _ b c st e =>
    let kept := fun (l : Loc Ty) => match l.root with
      | .state x => !b.readsOnly tc x
      | _ => true
    (evAccesses oneRead c st 0 e).all (fun acc => acc.kind == .read || acc.locs.all kept) &&
    (match e.calledRow prog with
     | some (sub, _) => sub.all fun (_, k, p) => k != .writes || (resolve st p).all kept
     | none => true) &&
    (match e with
     | .update p .. => (resolve st p).all kept
     | _ => true)

/-- Whether each call whose results no binding receives is of a function whose
results, if any, are each of a primitive type, whose values own nothing; and
whether a function that declares no result returns none. An expression
statement releases its call's results [STOR-3], so the construct table has to
give a result of another type a binding and its release. When `RowParams.discarded`
supplies the walks, the ordinary call receives hidden destinations and phase 3
releases them. Without the walks the call has no destinations. A return gives
what the signature declares [FN-1], from which a caller or a start knows what
it receives. `callsTyped` compares the results only where bindings receive
them. -/
def resultsReceived (tc : TypeCells Ty) (prog : OwnProgram Ty) : Bool :=
  prog.all fun b => b.nodes.all fun node => node.evs.all fun
    | .call f _ _ [] false => (prog[f]?).all fun cb => cb.results.all tc.primitive
    | .ret ss _ => ss.isEmpty || !b.results.isEmpty
    | _ => true

end

end Kernel
