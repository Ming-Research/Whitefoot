module

public import Whitefoot.ArgumentPaths
public import Whitefoot.Renaming
public import Whitefoot.Statements
public import Whitefoot.Concurrency
public import Whitefoot.Rows

/-!
# The statements of part L6

The sentences of chapter 9 and of HOST-2 and HOST-3 that state a consequence
rather than a definition, each written as a closed `Prop`. A statement
about executions takes `RealizesCalls` and the premises other parts owe
(`Realize.lean`), each by its name, and holds for every input.
-/

@[expose] public section


namespace Kernel

-- spec FN-1 7453851e98109215
/-- FN-1, line 2: a call is judged through the callee's boundary alone. Two
programs whose callees of one name have one boundary give a call the same
verdict, whatever the callees' definitions; so strengthening a requirement
or a postcondition, a change of the boundary, is a change every caller
sees. -/
def CallReadsBoundaryOnly : Prop :=
  ∀ (T K : Type) [DecidableEq T] [TypeSys T] [ContractReads K] (p q : Prog T K) (self : Boundary T K)
    (st : OverlapAt T) (i : Nat) (site : CallSite),
    boundaryOf p site.callee = boundaryOf q site.callee →
    callCheck p self st i site = callCheck q self st i site

theorem callReadsBoundaryOnly : CallReadsBoundaryOnly := by
  intro T K _ _ _ p q self st i site h
  unfold callCheck
  rw [h]

/-- Chapter 9 excludes its own stuck steps: in an execution of code that
realizes an accepted program, given the premises the other parts owe, no
strand is stuck for a reason chapter 9's judgments exclude (`L6Stuck`). This
is the form the first safety theorem (part L14) takes it in. -/
def CallStepsProgress : Prop :=
  ∀ (T K C P : Type) [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] [PointReading P]
    (tc : TypeCells T) (prog : Prog T K) (c : C) (r : Realization T P) (env : Env)
    (m : Machine P) (s : StrandId) (why : String),
    Accepted prog r.states → RealizesCalls c env prog r → ControlCellsStructural c prog r →
    MembersRealized c prog r → SuppliedCodeConfined c prog r →
    ValuesWellTyped tc c prog r env → TypeValuesExact tc r →
    ReturnsLeaveNoReleaseWork c env → DestinationsExist c env → ChildrenJoinedBeforeLeave c env →
    Reaches c env (Machine.start c) m → stepStrand c env m s = .stop (.stuck why) → ¬ L6Stuck why

/-- FN-11: a function of an accepted program completes only by a return: no
execution of code that realizes it reaches its body's normal exit. -/
def CompletesByReturn : Prop :=
  ∀ (T K C P : Type) [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] [PointReading P]
    (prog : Prog T K) (c : C) (r : Realization T P) (env : Env)
    (m : Machine P) (st : Strand P) (fr : Frame P) (fn : String) (f : Fn T K) (b : BodyView T),
    Accepted prog r.states → RealizesCalls c env prog r → ControlCellsStructural c prog r →
    MembersRealized c prog r → SuppliedCodeConfined c prog r →
    Reaches c env (Machine.start c) m → st ∈ m.strands → fr ∈ st.frames →
    prog.fn? fn = some f → f.body = some b → r.site fr.point ≠ some (fn, b.normalExit)

/-- EFF-2, EFF-5 and HOST-3: rows compose. What a step of an accepted
program's function does at the places its activation was passed (`PassedIn`),
one of another activation or of the state of an object its caller opened,
lies under the function's declared row:

- every access of the step's row, under a machine place an entry reaches in the
  store the access is made in (`Realization.reachedAt`): a write under a write
  entry's, a read under an entry's, at the number of the map's entries the path
  selects or at a word that says which place a position of the path selects;
- every place the step's call writes after its row (`Control.callWrites`), the
  destination of each result and what a host writes through the arguments,
  under a place a write entry names at the calling step. An update's target
  [OP-12] and an argument's referent may be under the caller's own reference
  parameters.

The two covers of what the body exhibits are premises. `rowCover_of_views`
gives the first through the first taken launch (#2118 owes the rest).
`writtenBackCovered` gives the second. They
speak of each cut of an exhibited path, and an entry that states the path is one
of these.

The cells an overlap site's join writes are not spoken of [PAR-4] (#2118). The
reads of a waiting guard are not a step of a running frame:
`GuardReadsDeclared` speaks of them. -/
def CallRowComposes : Prop :=
  ∀ (T K C P : Type) [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] [PointReading P]
    (prog : Prog T K) (c : C) (r : Realization T P) (env : Env)
    (m : Machine P) (s : StrandId) (st : Strand P) (fr : Frame P) (fn : String) (i : Nat)
    (f : Fn T K) (b : BodyView T) (store : Store) (evs : List RowEvent) (ctl : Control P),
    Accepted prog r.states → RowCoverHyp c env prog r → WrittenBackCoveredAt c env prog r m →
    RunningFrame c env m s st fr → r.site fr.point = some (fn, i) → prog.fn? fn = some f → f.body = some b →
    execRow st.reach (Code.rowAt c fr.point fr.act) m.store [] = .ok store evs ctl →
    (∀ (n : Nat) (a : Access) (now : Store), (RowEvent.accesses evs)[n]? = some a →
      rowStoreBefore c m st fr n = some now → PassedIn (r.states fn i).openedNames now fr.readAct a.place →
      ∃ e ∈ f.boundary.row, (a.writes = true → e.cat = .writes) ∧
        ∃ q ∈ r.reachedAt m now fr fn i a.writes ⟨.refParam e.root, e.steps⟩, q.covers a.place = true) ∧
    ∀ d ∈ ctl.callWrites, PassedIn (r.states fn i).openedNames m.store fr.readAct d →
      ∃ e ∈ f.boundary.row, e.cat = .writes ∧
        ∃ q ∈ r.placesAt m fr fn i ⟨.refParam e.root, e.steps⟩, q.covers d = true

/-- What a function's row and contract say of two places at a node holds at
machine `m`: at every running frame there, two resolved places `rowApart`
holds apart at the node are apart in the machine's store, as a call reaches them
too (`RowApartOn`). -/
def RowApartHoldsAt {T K C P : Type} [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] [PointReading P] (c : C) (env : Env)
    (prog : Prog T K) (r : Realization T P) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (fr : Frame P) (fn : String) (i : Nat) (f : Fn T K),
    RunningFrame c env m s st fr → r.site fr.point = some (fn, i) → prog.fn? fn = some f →
    RowApartOn (fun _ => True) f.boundary (r.states fn i) (r.val m fr) m.store fr.readAct

/-- `RowApartHoldsAt` of the parameters whose arguments are kept up to machine
`m` (`ParamKept`): of two reference parameters, both. Beside a named constant
or the state an atomic statement opens it speaks of every one. -/
def KeptRowApartAt {T K C P : Type} [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] [PointReading P] (c : C) (env : Env)
    (prog : Prog T K) (r : Realization T P) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (fr : Frame P) (fn : String) (i : Nat) (f : Fn T K),
    RunningFrame c env m s st fr → r.site fr.point = some (fn, i) → prog.fn? fn = some f →
    RowApartOn (ParamKept m f.boundary) f.boundary (r.states fn i) (r.val m fr) m.store fr.readAct

/-- Where no permission was taken, that is all of `RowApartHoldsAt`. -/
theorem KeptRowApartAt.all {T K C P : Type} [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] [PointReading P] {c : C} {env : Env}
    {prog : Prog T K} {r : Realization T P} {m : Machine P} (h : KeptRowApartAt c env prog r m) (inOrder : NoneTaken m) :
    RowApartHoldsAt c env prog r m :=
  fun s st fr fn i f run site hf p q ps qs y _ => h s st fr fn i f run site hf p q ps qs y fun _ _ _ _ => ⟨.inr inOrder, .inr inOrder⟩

/-- The same of a range whose upper end the length of its window may have
passed (`RowRangesApartOn`), at every running frame of machine `m`. -/
def RowRangesApartHoldsAt {T K C P : Type} [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] [PointReading P] (c : C) (env : Env)
    (prog : Prog T K) (r : Realization T P) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (fr : Frame P) (fn : String) (i : Nat) (f : Fn T K),
    RunningFrame c env m s st fr → r.site fr.point = some (fn, i) → prog.fn? fn = some f →
    RowRangesApartOn f.boundary (r.states fn i) (r.val m fr) m.store fr.readAct

/-- The captured index and range bounds beside a growing window, at the
running frame where its row is read. -/
def RowWindowsApartHoldsAt {T K C P : Type} [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P]
    [PointReading P] (c : C) (env : Env) (prog : Prog T K) (r : Realization T P) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (fr : Frame P) (fn : String) (i : Nat) (f : Fn T K),
    RunningFrame c env m s st fr → r.site fr.point = some (fn, i) → prog.fn? fn = some f →
    RowWindowsApartOn f.boundary (r.states fn i) (r.val m fr) m.store fr.readAct

/-- The entries of a function's row at one parameter that EFF-5 compares are
apart at every running frame of machine `m` (`OwnEntriesApart`).
`CallProof.ownEntriesApart` proves it from the premises of `RowApartSound`. -/
def OwnEntriesApartHoldsAt {T K C P : Type} [DecidableEq T] [Code C P] [PointReading P] (c : C) (env : Env)
    (prog : Prog T K) (r : Realization T P) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (fr : Frame P) (fn : String) (i : Nat) (f : Fn T K),
    RunningFrame c env m s st fr → r.site fr.point = some (fn, i) → prog.fn? fn = some f →
    OwnEntriesApart f.boundary (r.states fn i) (r.val m fr) m.store fr.readAct

attribute [local instance] PointReading.own in
/-- EFF-5, clause 1, and STATE-6: two places of different roots that a
function's row and contract hold apart (`rowApart`) are apart at any running
frame of it, in an execution of code that realizes an accepted program
(`KeptRowApartAt`). It says so of every parameter where no parallel group's
permission was taken in the execution (`KeptRowApartAt.all`), and of those the
function's row names otherwise. The
premises speak of the program's reading, of the machine `m` at turn `p` of an
execution (`RunTo`) and of those passed on the way to it, so an induction over
the execution can take it for the answers at `m`.

The proof (`rowApartSound`) is an induction over the steps that began each
activation, back to the entry, with every place read in the store of `m`. A
call, a start and a self-tail transfer pass reference arguments whose pairs
EFF-5 compared at the node over the state with the row's answer
(`OverlapAt.withRow`). In the store of `m` those paths still select what was
passed (`ArgumentsStillSelectAt`), and a cover of the callee goes on from it as
the compared path does (`PathsResolveByStep`, `CoverPositionsKeptAt`), a window
part that moved since the call included. So the call's judgment, applied to
that store, keeps the covers apart (`CoversApart`), with the hypothesis at the
caller for the answers of the caller's own row. An overlapped run's member has
its starter's covers [WAIT-2], and the entry's first activation those the call
`e` that started it compared [PROG-3] (`EntryCallMade`). A parameter written
beside a named constant is apart since no call passes a constant to a
parameter its callee writes (`ConstArgsUnwritten`, CONST-2), and one beside
the state an atomic statement of the function opens by
`ParametersMissOpenedStatesAt`. Two states of different types that its
statements open are apart since an object keeps the type it was created with
(`OpenedStatesApartAt`). A callee's parameter its row names is passed
storage of the caller's own, or of a parameter the caller's row names in turn
(`CallProof.caller_names`), so what the two kinds of execution keep goes from
caller to callee. -/
def RowApartSound : Prop :=
  ∀ (T K C P : Type) [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P]
    (prog : Prog T K) (c : C) (r : Realization T P) (env : Env) (e : EntryCall T) (ms : Nat → Machine P) (p : Nat),
    Accepted prog r.states → RealizesCalls c env prog r → ControlCellsStructural c prog r →
    MembersRealized c prog r → SuppliedCodeConfined c prog r → ConstArgsUnwritten prog →
    PathsResolveByStep prog r → (∀ fn i, LawfulCells (r.states fn i).tc) → RunTo c env ms p →
    (∀ n, Reaches c env n (ms p) →
      CoverPositionsKeptAt c env prog r n ∧ ParametersMissOpenedStatesAt c env prog r n ∧
        OpenedStatesApartAt c env r n) →
    (∀ n src n', stepAt c env n src = some n' → Reaches c env n' (ms p) → CallsJudgedTrulyAt c env prog r n) →
    EntryCallMade c prog r e → ArgumentsStillSelectAt c env prog r e ms p →
    KeptRowApartAt c env prog r (ms p)

/-- EFF-5: the arguments of a call of an accepted program do not interfere, at
one machine. Where the state's own answers and the row's are true there
(`AnswersHoldAt`, `RowApartHoldsAt`), at every step of a call or of a self-tail
transfer, which is judged as every call is [FN-10], of two compared effects of
which one writes:

- what the two select is apart, the bases of ranges and the numbers of
  selected entries included (`Sel.Apart`), where both paths meet the conditions OWN-7's judgment speaks
  under (`Realization.standsAt`);
- what one selects clears the storage at which a part of the other's path ends
  (`Sel.clears`), where the one path and that part meet them. -/
def ArgumentsDoNotInterfere : Prop :=
  ∀ (T K C P : Type) [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] [PointReading P]
    (prog : Prog T K) (c : C) (r : Realization T P) (env : Env)
    (m : Machine P) (s : StrandId) (st : Strand P) (fr : Frame P) (fn : String) (i : Nat) (f : Fn T K)
    (b : BodyView T) (site : CallSite) (callee : Boundary T K) (x y : CallEffect),
    Accepted prog r.states → PathsResolveByStep prog r → (∀ fn i, LawfulCells (r.states fn i).tc) →
    (∀ f ∈ prog, f.boundary.NamesNoSummary) →
    AnswersHoldAt c env r m → ReferencesHeldAt c env m → CoverTargetsHeldAt c env prog r m →
    RowApartHoldsAt c env prog r m →
    RunningFrame c env m s st fr → r.site fr.point = some (fn, i) → prog.fn? fn = some f →
    f.body = some b → (b.node i).callSite? = some site → boundaryOf prog site.callee = some callee →
    ((x, y) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args) (keySetReads site) ∨
      (y, x) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args) (keySetReads site)) →
    (x.access.write || y.access.write) = true → r.standsAt m fr fn i y.access.path = true →
    ∀ Y, r.selectedAt m fr fn i y.access.path = some Y →
      (∀ X, r.standsAt m fr fn i x.access.path = true → r.selectedAt m fr fn i x.access.path = some X →
        X.Apart Y) ∧
      ∀ n Z, r.standsAt m fr fn i (x.access.path.upTo n) = true →
        r.selectedAt m fr fn i (x.access.path.upTo n) = some Z → Y.clears Z

-- spec FN-10 1e51c8f184a719cf
/-- FN-10: a guaranteed self-tail transfer keeps the stack: the step that
transfers leaves the strand with as many frames as before. An unmarked call
carries no such guarantee, and the guarantee bounds only the frames the
transfer keeps, not what argument evaluation, release or the rest of the
program uses, and proves no termination. -/
def TailTransferKeepsStack : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m m' : Machine P) (s : StrandId)
    (st st' : Strand P) (f : Frame P) (callers : List (Frame P)) (e : P)
    (args : List (String × Held)) (rel : List (Place × (Owned → List ObjId))),
    m.strand? s = some st → st.frames = f :: callers → st.pending = [] → st.mode = .run →
    Code.rowAt c f.point f.act = .finish (.tail e args rel) →
    stepBy c env m s = some m' → m'.strand? s = some st' → st'.frames.length = st.frames.length

/-- FN-10: a self-tail transfer acts as a call of the function whose results
the caller returns at once, after the remaining releases: the new
activation starts at the entry with its parameters holding the captured
arguments, it returns to the replaced activation's destinations in the
replaced activation's caller, and the releases and then the end of the
replaced activation are owed before its first row. The arguments' names are
the function's parameters', which are distinct [FN-1]. -/
def TailTransferAsCall : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (e : P)
    (args : List (String × Held)) (rel : List (Place × (Owned → List ObjId))),
    m.strand? s = some st → st.frames = f :: callers → st.pending = [] → st.mode = .run →
    Code.rowAt c f.point f.act = .finish (.tail e args rel) → (args.map (·.1)).Nodup →
    stepBy c env m s = some m' →
    ∃ (st' : Strand P) (f' : Frame P), m'.strand? s = some st' ∧ st'.frames = f' :: callers ∧ f'.point = e ∧
      f'.dests = f.dests ∧ (∀ a ∈ args, m'.store.get? (Place.binding f'.act a.1) = some a.2) ∧
      st'.pending = st.pending ++ rel.map (fun (p, w) => Pending.release (st.reached p) w) ++
        [Pending.drop f.act]

/-- WAIT-1: a context that waits for a host outcome does so only under
waiting functions: in an execution of code that realizes an accepted
program, every activation of a strand stopped at a host wait is of a
function that waits. -/
def WaitingOnlyUnderWaiting : Prop :=
  ∀ (T K C P : Type) [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] [PointReading P]
    (prog : Prog T K) (c : C) (r : Realization T P) (env : Env)
    (m : Machine P) (s : StrandId) (st : Strand P),
    Accepted prog r.states → RealizesCalls c env prog r → ControlCellsStructural c prog r →
    MembersRealized c prog r → SuppliedCodeConfined c prog r →
    Reaches c env (Machine.start c) m → stepStrand c env m s = .stop (.waits .host) →
    m.strand? s = some st →
    ∀ fr ∈ st.frames, ∀ (fn : String) (i : Nat) (f : Fn T K),
      r.site fr.point = some (fn, i) → prog.fn? fn = some f → f.boundary.waits = true

/-- The number of arms of a match that select a value: the labeled arms
that name it, and the else arm when none does. -/
def armsSelecting (variant : Option String) (int : Option Int) (arms : List (List Label))
    (hasElse : Bool) : Nat :=
  let labeled := (arms.filter fun ls => ls.any fun l => l.selects variant int).length
  labeled + (if hasElse && labeled == 0 then 1 else 0)

/-- Owed by the reading of a program (#762) from GRAM-12's arm judgments: a
label of a match names a value of its scrutinee's type, a variant where the
type is an enum and an integer where it is an integer type. -/
def LabelsOfType {T : Type} [TypeSys T] (t : T) (arms : List (List Label)) : Prop :=
  ∀ l ∈ arms.flatten,
    match l with
    | .variant _ => (TypeSys.variants t).isSome = true
    | .int _ => TypeSys.variants t = none ∧ (TypeSys.intRange t).isSome = true

/-- ERR-2: a match that passes the coverage judgment selects each value of
its scrutinee's type by exactly one arm, given that the types' values are
what part L3 says they are and that the labels are of the type's kind
(`LabelsOfType`). -/
def MatchSelectsExactlyOne : Prop :=
  ∀ (T P : Type) [DecidableEq T] [TypeSys T] (tc : TypeCells T) (r : Realization T P) (t : T)
    (arms : List (List Label)) (hasElse : Bool) (v : Owned),
    TypeValuesExact tc r → LabelsOfType t arms → err2Check t arms hasElse = none → fitsTy tc t v = true →
    armsSelecting (r.variantOf t v) v.intValue arms hasElse = 1

/-- ERR-3: the forwarding construct dispatches its operand's variant. Read by
`forwardOutcome` with the enum's two tags, a success goes on by the success
continuation with its payload, which writes the binding and goes on, and a
failure by the failure continuation with the failure unchanged, which
returns it. It is said of `propagateCont`, the one dispatch both part L2's
rows and the forwarding node's row run (`NodeRealized`), whatever the two
continuations; the operand is evaluated once before it (`Evaluates`). -/
def PropagateForwards : Prop :=
  ∀ (P : Type) (okTag errTag : Nat) (onOk : Owned → Row P) (onErr : Held → Row P) (h : Bool) (x : Owned),
    okTag ≠ errTag →
    propagateCont (forwardOutcome okTag errTag) onOk onErr (.owned (.agg h okTag (.full x .nil))) = onOk x ∧
      propagateCont (forwardOutcome okTag errTag) onOk onErr (.owned (.agg h errTag (.full x .nil))) =
        onErr (.owned (.agg h errTag (.full x .nil)))

theorem propagateForwards : PropagateForwards := by
  intro P okTag errTag onOk onErr h x hne
  have hne' : errTag ≠ okTag := fun e => hne e.symm
  refine ⟨?_, ?_⟩
  · simp [propagateCont, forwardOutcome]
  · simp [propagateCont, forwardOutcome, hne']

section

variable {C P : Type} [Code C P]

/-- Check each transition of this particular path from the exit to `n`.
Splitting its source list keeps the same interleaving on both sides. -/
def OnReturnPath (c : C) (env : Env) (start : Machine P) (sources : List StepSource) (n : Machine P)
    (holds : Machine P → StepSource → Machine P → Prop) : Prop :=
  ∀ pre src post u u', sources = pre ++ src :: post →
    Confluence.Path (stepAt c env) start pre u → stepAt c env u src = some u' →
    Confluence.Path (stepAt c env) u' post n → holds u src u'

/-- The prefix ends before the strand's next ordinary row. Other sources
may still step when the strand's queue is empty [WAIT-2]. -/
def BeforeReturnRow (s : StrandId) (m : Machine P) (src : StepSource) (_ : Machine P) : Prop :=
  src = .strand s → (m.strand? s).any (fun st => !st.pending.isEmpty) = true

/-- No access overlaps the saved place, even a read or an equal write,
and the step neither begins nor ends its activation. -/
def LeavesResultAlone (q : Place) (u : Machine P) (_ : StepSource) (u' : Machine P) : Prop :=
  (stepEvents u u').all (fun e => match e.kind with
    | .access a => !a.place.overlaps q
    | _ => true) = true ∧
  match q.root with
  | .binding act _ => act ∈ u.store.acts ↔ act ∈ u'.store.acts
  | _ => True

/-- Isolation of the saved result between the exit's write and the sink's
consumption [EXEC-2, EXEC-3]. L2 supplies the temporary [GRAM-13, ERR-3],
L4 its ownership, separation from releases and confinement of references
[OWN-1, OWN-7, STOR-3, REF-3], and L12 separation across strands [WAIT-2,
WAIT-3, PAR-1]. This obligation remains open at their composition.

No L4 statement gives it. `EffectCover` covers external row writes,
`WaitingDestApart` concerns a waiting caller's destination and
`ReleaseFixedPerEdge` concerns the exit's initial list. Here every
intervening step, including a host step or further cleanup, must leave
the reached place alone. `RowCoverHyp` neither isolates that temporary
from its selected paths nor covers control writes. -/
def ResultUntouched (c : C) (env : Env) (start : Machine P) (sources : List StepSource)
    (n : Machine P) (q : Place) : Prop :=
  OnReturnPath c env start sources n (LeavesResultAlone q)

/-- One of the strand's own intervening steps takes the head of its
queue. The machine puts what this job generates ahead of the untouched
tail [EXEC-2, EXEC-6]. -/
def TakesPending (s : StrandId) (u : Machine P) (src : StepSource) (u' : Machine P) : Prop :=
  src = .strand s → ∃ st job rest raw effects,
    u.strand? s = some st ∧ st.pending = job :: rest ∧
    pendingStep u { st with steps := st.steps + 1, pending := rest } job = .next raw effects ∧
    u' = commit raw effects

/-- An ordinary caller with a receiving destination gets the failure at
that destination in the return step [FN-1]. -/
def CallerReceives (st : Strand P) (fr : Frame P) (v : Owned) (after : Machine P) : Prop :=
  ∀ d, st.frames.tail ≠ [] → fr.dests = [d] → after.store.get? (st.reached d) = some (.owned v)

/-- From the exit onwards the strand stays at the sink while it handles
the releases, the ends of life they cause and the releases those cause.
The value assertion needs protection only along the selected prefix.
The prefix may stop anywhere, including at exhaustion or termination. -/
def FailureAtSink (c : C) (env : Env) (start : Machine P) (s : StrandId) (st : Strand P)
    (fr : Frame P) (sink : P) (q : Place) (v : Owned) : Prop :=
  ∀ sources n, Confluence.Path (stepAt c env) start sources n →
    OnReturnPath c env start sources n (BeforeReturnRow s) →
    OnReturnPath c env start sources n (TakesPending s) ∧
    ∃ t, n.strand? s = some t ∧ t.mode = .run ∧ t.reach = st.reach ∧
      t.frames = { fr with point := sink } :: st.frames.tail ∧
      (∀ job ∈ t.pending, (∃ p walk, job = .release p walk) ∨ (∃ o, job = .endOfLife o none)) ∧
      (ResultUntouched c env start sources n (st.reached q) →
        n.store.get? (st.reached q) = some (.owned v) ∧
        ∀ after, t.pending = [] → stepAt c env n (.strand s) = some after →
          (∃ store events, execRow t.reach (Code.rowAt c sink fr.act) n.store [] =
            .ok store events (.ret [v])) ∧ CallerReceives st fr v after)

end

/-- ERR-3, FN-1, STOR-3. The step executing the forwarding row returns
the same failure immediately or saves it and queues the exit's releases.
In the latter case, whenever the strand next executes a row, it returns
the saved failure under `ResultUntouched`. No progress premise is needed. -/
def ForwardedFailureReturned : Prop :=
  ∀ (T K C P : Type) [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] [PointReading P]
    (prog : Prog T K) (c : C) (r : Realization T P) (env : Env)
    (m m₁ : Machine P) (s : StrandId) (st : Strand P) (fr : Frame P)
    (fn : String) (f : Fn T K) (b : BodyView T) (i : Nat) (mode : PassMode) (ty : T)
    (ev : (Held → Row P) → Row P) (onOk : Owned → Row P) (onErr : Held → Row P) (w v : Owned),
    Accepted prog r.states → RealizesCalls c env prog r → ControlCellsStructural c prog r →
    MembersRealized c prog r → RunningFrame c env m s st fr → stepAt c env m (.strand s) = some m₁ →
    r.site fr.point = some (fn, i) → prog.fn? fn = some f → f.body = some b →
    i ≠ b.normalExit → i ≠ b.returnSink → b.node i = .propagate mode ty →
    ForwardingRow c r f b fr.point fr.act ev onOk onErr →
    Passes ev st.reach m.store (.owned w) → forwardOutcome r.okTag r.errTag w = .ok (false, v) →
    ∃ store events ctl, execRow st.reach (Code.rowAt c fr.point fr.act) m.store [] = .ok store events ctl ∧
      ((ctl = .ret [v] ∧ CallerReceives st fr v m₁) ∨
       ∃ q ends rel sink next,
         ctl = .scopeExit ends rel sink ∧ WritesThen [q] [.owned v] (onErr (.owned v)) ctl ∧
         r.site sink = some (f.name, b.returnSink) ∧
         TakesToReturn (r.states f.name b.returnSink).tc.copy ([q].zip f.boundary.results) []
           (Code.rowAt c sink fr.act) ∧
         m₁.store.get? (st.reached q) = some (.owned v) ∧ m₁.strand? s = some next ∧
         next.pending = rel.map (fun x => Pending.release (st.reached x.1) x.2) ∧
         FailureAtSink c env m₁ s st fr sink q v)

/-- HOST-2: every execution's external history has the shape of HOST-2's
event table: a call is started once, its outcome produced at most once and
only after it starts, the context resumes once with the produced outcome,
and no event follows an end. It holds for every input, so it takes no
`HostPermits` (`Host.lean`). -/
def HostHistoryWellFormed : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m : Machine P),
    Reaches c env (Machine.start c) m → WellFormedHistory (history m.trace)

/-- HOST-2 and EXEC-8 (SKELETON's S3): the step that ends an execution keeps
everything before it: the trace so far is kept, a place no access of the
ending step writes holds what it held, so an outcome the host produced and
what it wrote stay, and no step follows. It holds for every input. -/
def EndKeepsProducedEffects : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m m' : Machine P) (src : StepSource) (p : Place),
    Reaches c env (Machine.start c) m → m.ended = none → stepAt c env m src = some m' →
    m'.ended.isSome = true →
    m.trace.toList <+: m'.trace.toList ∧ (∀ src', stepAt c env m' src' = none) ∧
      (((m'.trace.toList.drop m.trace.size).all fun e =>
          match e.kind with
          | .access a => !(a.writes && a.place.overlaps p)
          | _ => true) = true →
        m'.store.get? p = m.store.get? p)

/-- HOST-3: the host writes through a waiting host call's arguments only the
places its `Control.host` names, which a realization takes from the write
entries of the host function's substituted row (`DestinationsRealized`): every
access of a host step, a production or a termination, is a write, by a
context whose outstanding call names a write place that the context reaches
as the place written (`Strand.reached`): in a member that accumulates a cell,
the cell's place is its copy's. A
host call that does not wait writes the same places in its own step
(`applyControl`). It holds for every input. -/
def HostCallWithinRow : Prop :=
  ∀ (P : Type) (env : Env) (m m' : Machine P) (s : StrandId),
    (produceStep env m s = some m' ∨ terminateStep env m = some m') →
    ∀ e ∈ m'.trace.toList.drop m.trace.size, ∀ a : Access, e.kind = .access a →
      a.kind = .write ∧ ∃ st ∈ m.strands, st.id = e.strand ∧
        ∃ (k : Nat) (dest : Place) (writes : List Place) (next : P),
          st.mode = .host k dest writes next none ∧ ∃ w ∈ writes, a.place = st.reached w

/-- Collect the results before any write can overwrite a later source. -/
def readResults {P : Type} : List Place → (List Held → Row P) → Row P
  | [], k => k []
  | p :: ps, k => .read p fun h => readResults ps fun hs => k (h :: hs)

/-- Write the saved results in return order, then resume the caller. -/
def copyRow {P : Type} (src dst : List Place) (next : P) : Row P :=
  readResults (src.take dst.length) fun vs => writeAll (dst.zip vs) (.finish (.goto next))

/-- What deduplication reads of a call node's control as `NodeRealized`
gives it for a call that starts no strand: the argument values, the places
that receive the results and the point the caller goes on at. -/
structure CallEnd (P : Type) where
  args : List Held
  dests : List Place
  next : P

/-- A call node's control read as a call of a function with a definition; any
other control is none. A host function's call reads an input, so it is never
licensed (`LicensedReadsNone`). -/
def callEnd {P : Type} : Control P → Option (CallEnd P)
  | .call _ args dests resume => some ⟨args.map (·.2), dests, resume⟩
  | _ => none

/-- Code `c'` is code `c` with the call at node `j` of function `fn`
deduplicated with the call at node `i` of the same activation: it copies the
results that call's destinations `src` hold to its own destinations `dst` and
goes on where the call would resume. Every other row, the entry, what it
receives and the named constants are `c`'s. -/
def DedupedAt {T C P : Type} [Code C P] (c c' : C) (r : Realization T P) (fn : String) (i j : Nat) :
    Prop :=
  Code.entry c' = Code.entry c ∧ Code.consts (P := P) c' = Code.consts (P := P) c ∧
  Code.entryStart (P := P) c' = Code.entryStart (P := P) c ∧
  (∀ pt act, r.site pt ≠ some (fn, j) → Code.rowAt c' pt act = Code.rowAt c pt act) ∧
  ∀ pt act, r.site pt = some (fn, j) →
    ∃ (src dst : List Place) (resume : P), src.length = dst.length ∧
      Code.rowAt c' pt act = copyRow src dst resume ∧
      (∀ pt' : P, r.site pt' = some (fn, i) →
        RowEnds (fun ctl => ∃ ce, callEnd ctl = some ce ∧ ce.dests = src) (fun _ => True)
          (Code.rowAt c pt' act)) ∧
      RowEnds (fun ctl => ∃ ce, callEnd ctl = some ce ∧ ce.dests = dst ∧ ce.next = resume)
        (fun _ => True) (Code.rowAt c pt act)

/-- The calls at nodes `i` and `j` of function `fn` receive equal argument
values in each activation: no write between them reaches what they read.
Parts L4 and L8 give it from the program. -/
def ArgsUnchangedBetween {T C P : Type} [Code C P] (c : C) (r : Realization T P) (env : Env)
    (fn : String) (i j : Nat) : Prop :=
  ∀ (m m' : Machine P) (s s' : StrandId) (st st' : Strand P) (fr fr' : Frame P) (store store' : Store)
    (accs accs' : List RowEvent) (ctl ctl' : Control P) (ce ce' : CallEnd P),
    Reaches c env (Machine.start c) m → Reaches c env m m' →
    m.strand? s = some st → st.frames.head? = some fr → r.site fr.point = some (fn, i) →
    m'.strand? s' = some st' → st'.frames.head? = some fr' → r.site fr'.point = some (fn, j) →
    fr'.act = fr.act →
    execRow st.reach (Code.rowAt c fr.point fr.act) m.store [] = .ok store accs ctl →
    execRow st'.reach (Code.rowAt c fr'.point fr'.act) m'.store [] = .ok store' accs' ctl' →
    callEnd ctl = some ce → callEnd ctl' = some ce' → ce.args = ce'.args

/-- The call at node `j` of function `fn` takes nothing from its caller: its
step only reads, no one-word cell's word among the places, and no argument's
release does work. So the copy that replaces the call leaves no argument
unconsumed and no release undone. EFF-3's licence asks none of this; where a
call takes an argument, a compiler that deduplicates it also releases the
argument, which `DedupedAt`'s copy does not. Parts L3 and L4 give it from the
program. -/
def CallTakesNothing {T C P : Type} [Code C P] (c : C) (r : Realization T P) (env : Env)
    (fn : String) (j : Nat) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (st : Strand P) (fr : Frame P) (store : Store)
    (evs : List RowEvent) (ctl : Control P) (ce : CallEnd P),
    Reaches c env (Machine.start c) m → m.strand? s = some st → st.frames.head? = some fr →
    r.site fr.point = some (fn, j) →
    execRow st.reach (Code.rowAt c fr.point fr.act) m.store [] = .ok store evs ctl →
    callEnd ctl = some ce →
    (∀ a ∈ RowEvent.accesses evs, a.kind = .read ∧ a.shared = false) ∧
      ∀ h ∈ ce.args, h.releaseWork = false

/-- The results of the call at node `i` of function `fn` are kept until node
`j`: wherever an execution has a frame at node `j`, an earlier machine of the
same run has that strand's frame, in the same activation, at node `i`, whose
call (`callEnd`) a later machine has completed, the frame back in that
activation at the point the call resumes at; and no access after that
completion, before the frame reaches node `j`, writes a place that overlaps
one of the call's destinations. These are the dominance and no-write facts
that EFF-3's "an equal call" presupposes of a deduplicated call; parts L4 and
L8 give them from the program. -/
def ResultsKeptBetween {T C P : Type} [Code C P] (c : C) (r : Realization T P) (env : Env)
    (fn : String) (i j : Nat) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (st : Strand P) (fr : Frame P),
    Reaches c env (Machine.start c) m → m.strand? s = some st → st.frames.head? = some fr →
    r.site fr.point = some (fn, j) →
    ∃ (m₀ m₁ : Machine P) (st₀ st₁ : Strand P) (fr₀ fr₁ : Frame P) (store : Store)
      (accs : List RowEvent) (ctl : Control P) (ce : CallEnd P),
      Reaches c env (Machine.start c) m₀ ∧ Reaches c env m₀ m₁ ∧ Reaches c env m₁ m ∧
      m₀.strand? s = some st₀ ∧ st₀.frames.head? = some fr₀ ∧ r.site fr₀.point = some (fn, i) ∧
      fr₀.act = fr.act ∧
      execRow st₀.reach (Code.rowAt c fr₀.point fr₀.act) m₀.store [] = .ok store accs ctl ∧
      callEnd ctl = some ce ∧
      m₁.strand? s = some st₁ ∧ st₁.frames.head? = some fr₁ ∧ fr₁.point = ce.next ∧
      fr₁.act = fr.act ∧
      ∀ e ∈ m.trace.toList.drop m₁.trace.size, ∀ a : Access, e.kind = .access a → a.writes = true →
        ∀ d ∈ ce.dests, a.place.overlaps d = false

/-- EFF-3: deduplicating a licensed call with an equal call with equal
arguments changes no observable behavior.

The licence is EFF-3's conditions: the boundary's, that the row is empty, no
one-word cell is reached and the call does not wait (`licensed`); and those
of what executing the call does, each said of the rows of the functions it may
run, that it creates no storage identity (`LicensedCreatesNone`), makes no
shared effect (`LicensedSharesNone`), reads no input of the execution
(`LicensedReadsNone`) and executes no starting call (`LicensedStartsNone`).
So it makes no host call, and two calls with equal arguments return equal
results.

The other premises are the program's and the code's. The program is accepted
and the code realizes it (`RealizesCalls`, `ControlCellsStructural`,
`MembersRealized`, `SuppliedCodeConfined`), its rows access what their
node's paths name (`RowCoverHyp`), so a callee with an empty row reads
nothing of its caller,
and use identities only as names (`RowsFollowRenaming`). No execution of the
code has a stuck strand or a race (`SafeRuns`), and each overlap site's cells
accumulate by lawful operations (`CellsAccumulate`, `CellsLawfulIn`), so an
overlap site in the callee gives one result under either choice [PAR-1]. The
two calls receive equal arguments (`ArgsUnchangedBetween`), the first call's
results stay in its destinations until the second (`ResultsKeptBetween`), and
the second takes nothing that its copy would leave behind
(`CallTakesNothing`).

`DedupedAt` replaces node `j` in every activation, so the node may run many
times, in a loop or in each call of its function. Each run leaves out steps of
its context, an activation, and, where the callee reaches an overlap site, a
count of sites and the origins of the site's members. A later member or
started context of the same origin therefore has another name, and nothing
else of what is observed changes. So for each complete execution of `c` there
is one of `c'` that receives the same inputs (`Inputs.rename`) and is observed
the same (`SameObserved`), both under one renaming, which is injective
(`Permutation.injective`). What an environment holds besides the inputs is
chosen anew: the trusted base's exhaustion is keyed by a strand's count of
steps, and the implementation's choice at each overlap site by an origin's
count of sites. -/
def PureLicenceSound : Prop :=
  ∀ (T K C P : Type) [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] [PointReading P]
    (prog : Prog T K) (c c' : C) (r : Realization T P) (env : Env) (fn : String) (i j : Nat)
    (site : CallSite) (d d' : Nat) (f : Fn T K) (b : BodyView T) (callee : Boundary T K)
    (V : CellDomain),
    Accepted prog r.states → RealizesCalls c env prog r → ControlCellsStructural c prog r →
    MembersRealized c prog r → SuppliedCodeConfined c prog r → RowCoverHyp c env prog r → RowsFollowRenaming c →
    SafeRuns c env → CellsAccumulate c V →
    (∀ m : Machine P, Reaches c env (Machine.start c) m → CellsLawfulIn c V env m) →
    prog.fn? fn = some f → f.body = some b → b.node i = .call site d → b.node j = .call site d' →
    boundaryOf prog site.callee = some callee → licensed callee false false = true →
    LicensedCreatesNone c prog r site.callee → LicensedSharesNone c prog r site.callee →
    LicensedReadsNone c prog r site.callee → LicensedStartsNone c prog r site.callee →
    ArgsUnchangedBetween c r env fn i j → CallTakesNothing c r env fn j →
    ResultsKeptBetween c r env fn i j → DedupedAt c c' r fn i j →
    ∀ m₁ : Machine P, Reaches c env (Machine.start c) m₁ → Final c env m₁ →
      ∃ (ρ : Renaming) (exhaust : Exhaust) (overlap : StrandId → Nat → Bool) (m₂ : Machine P),
        let env' : Env := { inputs := env.inputs.rename ρ, exhaust, overlap }
        Reaches c' env' (Machine.start c') m₂ ∧ Final c' env' m₂ ∧
          SameObserved ρ m₁.trace m₂.trace m₁.ended m₂.ended

end Kernel
