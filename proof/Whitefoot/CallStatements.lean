import Whitefoot.Realize
import Whitefoot.Statements

/-!
# The statements of part L6

The sentences of chapter 9 and of HOST-2 and HOST-3 that state a consequence
rather than a definition, each written as a closed `Prop` and listed in
`theorems.txt`. A statement about executions takes `RealizesCalls` and the
premises other parts owe (`Realize.lean`), each by its name. A statement
whose truth depends on what the host produces takes the histories the host
permits (`HostPermits`) as a parameter; the others hold for every input.
-/

namespace Kernel

-- spec FN-1 7453851e98109215
/-- FN-1, line 2: a call is judged through the callee's boundary alone. Two
programs whose callees of one name have one boundary give a call the same
verdict, whatever the callees' definitions; so strengthening a requirement
or a postcondition, a change of the boundary, is a change every caller
sees. -/
def CallReadsBoundaryOnly : Prop :=
  ∀ (T K : Type) [DecidableEq T] [ContractReads K] (p q : Prog T K) (self : Boundary T K)
    (st : OverlapAt T) (i : Nat) (site : CallSite),
    boundaryOf p site.callee = boundaryOf q site.callee →
    callCheck p self st i site = callCheck q self st i site

theorem callReadsBoundaryOnly : CallReadsBoundaryOnly := by
  intro T K _ _ p q self st i site h
  unfold callCheck
  rw [h]

/-- Chapter 9 excludes its own stuck steps: in an execution of code that
realizes an accepted program, given the premises the other parts owe, no
strand is stuck for a reason chapter 9's judgments exclude (`L6Stuck`). This
is the form the first safety theorem (part L14) takes it in. -/
def CallStepsProgress : Prop :=
  ∀ (T K C P : Type) [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P]
    (prog : Prog T K) (c : C) (r : Realization T P) (env : Env)
    (m : Machine P) (s : StrandId) (why : String),
    Accepted prog r.states → RealizesCalls c env prog r → ControlCellsStructural c prog r →
    SuppliedCodeConfined c prog r →
    ValuesWellTyped c prog r env → TypeValuesExact r →
    ReturnsLeaveNoReleaseWork c env → DestinationsExist c env → ChildrenJoinedBeforeLeave c env →
    Reaches c env (Machine.start c) m → stepStrand c env m s = .stop (.stuck why) → ¬ L6Stuck why

/-- FN-11: a function of an accepted program completes only by a return: no
execution of code that realizes it reaches its body's normal exit. -/
def CompletesByReturn : Prop :=
  ∀ (T K C P : Type) [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P]
    (prog : Prog T K) (c : C) (r : Realization T P) (env : Env)
    (m : Machine P) (st : Strand P) (fr : Frame P) (fn : String) (f : Fn T K) (b : BodyView T),
    Accepted prog r.states → RealizesCalls c env prog r → ControlCellsStructural c prog r →
    SuppliedCodeConfined c prog r →
    Reaches c env (Machine.start c) m → st ∈ m.strands → fr ∈ st.frames →
    prog.fn? fn = some f → f.body = some b → r.site fr.point ≠ some (fn, b.normalExit)

/-- EFF-2, EFF-5 and HOST-3: rows compose. Given part L4's effect-cover
lemma (`RowCoverHyp`), every access the row of a running frame of an
accepted program's function makes at a place of another activation
(`OutsideActivation`), through a callee's reference parameter included, lies
under a machine place of an entry of the function's declared row, a write
under a write entry. A return writes its results into the destinations its
call named, which may be in another activation: an update's target [OP-12]
under a reference parameter of the caller. Such a write lies under a write
entry of the caller's row, since the caller's node contributes the target's
path, which its body exhibits, and the destination is a place of that path
(`DestinationsRealized`). A host's writes are `HostCallWithinRow`'s. -/
def CallRowComposes : Prop :=
  ∀ (T K C P : Type) [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P]
    (prog : Prog T K) (c : C) (r : Realization T P) (env : Env)
    (m : Machine P) (s : StrandId) (st : Strand P) (fr : Frame P) (fn : String) (i : Nat)
    (f : Fn T K) (b : BodyView T) (store : Store) (evs : List RowEvent) (ctl : Control P),
    Accepted prog r.states → RealizesCalls c env prog r → RowCoverHyp c env prog r →
    RunningFrame c env m s st fr → r.site fr.point = some (fn, i) →
    prog.fn? fn = some f → f.body = some b →
    execRow st.reach (Code.rowAt c fr.point fr.act) m.store [] = .ok store evs ctl →
    (∀ a ∈ RowEvent.accesses evs, OutsideActivation fr.act a.place →
      ∃ e ∈ f.boundary.row, (a.writes = true → e.cat = .writes) ∧
        ∃ q ∈ r.placesAt m fr fn i ⟨.refParam e.root, e.steps⟩, q.covers a.place = true) ∧
    ∀ (rs : List Owned) (g : Frame P) (rest : List (Frame P)) (gn : String) (k : Nat) (gf : Fn T K),
      ctl = .ret rs → st.frames = fr :: g :: rest → r.site g.point = some (gn, k) →
      prog.fn? gn = some gf →
      ∀ d ∈ fr.dests, OutsideActivation g.act d →
        ∃ e ∈ gf.boundary.row, e.cat = .writes ∧
          ∃ q ∈ r.placesAt m g gn k ⟨.refParam e.root, e.steps⟩, q.covers d = true

/-- What a function's row and contract say of two places at a node holds at
every running frame there: two resolved places `rowApart` holds apart at the
node of the frame's function select no overlapping places. -/
def RowApartHolds {T K C P : Type} [DecidableEq T] [ContractReads K] [Code C P] (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T P) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (st : Strand P) (fr : Frame P) (fn : String) (i : Nat) (f : Fn T K)
    (p q : RPlace T),
    RunningFrame c env m s st fr → r.site fr.point = some (fn, i) → prog.fn? fn = some f →
    rowApart f.boundary (r.states fn i) p q = true →
    ∀ x ∈ r.selAt m fr fn i p, ∀ y ∈ r.selAt m fr fn i q, x.overlaps y = false

/-- EFF-5, clause 1, and STATE-6: two places of different roots that a
function's row and contract hold apart (`rowApart`) do not overlap at any
running frame of it, in an execution of code that realizes an accepted
program. The proof is an induction over activations. A call, a start and a
self-tail transfer each pass reference arguments whose pairs EFF-5 compared
at its node over the state with the row's answer (`OverlapAt.withRow`): two
row effects, and a footprint read of one argument against a row effect of
another (`comparedPairs`). The callee's parameters select the places the
arguments named there (`RefArgsRealized`), so two of the callee's paths
covered at different parameters, one by a `writes` entry and the other by an
entry or a read of its requirements (`selfFootprint`), lie inside a pair the caller
proved disjoint: by `ResolvedOverlapSound` for the state's answers, by this
statement at the caller for the caller's own row. A kept position of a
footprint read is `.same` at the node only where the state proves it equal
to its value at the call. A reference parameter written beside a named
constant is apart since no call passes a constant to a parameter its callee
writes (`ConstArgsUnwritten`, CONST-2). One beside the state an atomic
statement of the function opens is apart since the statement begins only
where its strand holds no state (`ParametersMissOpenedStates`). Each cover selects, at every frame
of an activation, within the places its caller compared for it
(`CoversSelectCallPlaces`). The entry's first activation is the base: at its
entry node by `EntryReferentsApart`, at its other nodes by the second clause
of `CoversSelectCallPlaces`. That clause excludes a reading whose valuation
moves a cover after the entry node: an entry `g(v, w, i, j)` whose row is
`reads(w[j]), writes(v[i])`, started with one array for both and `i` and `j`
apart, with both positions 0 at a later node, where `v[i]` selects a place it
did not select at the entry node. Every other activation is begun by a
step: at a call node by a call, a start or a self-tail transfer, as above;
at another node by an overlapped run's start of its members [WAIT-2], each a
new activation that runs at nodes of the starter's function
(`ControlCellsStructural`) with the starter's reference arguments, whose
covers select within what the same covers selected at the starter's frame at
that step (the third clause of `CoversSelectCallPlaces`), where this
statement at the starter holds two covers apart, each covering itself. The
third clause excludes a reading that passes a member another reference than
the starter's for one parameter, as `Fixtures/CallsTesting.lean`'s
overlapped run shows. The statement does not yet speak of an
activation that writes what a cover's step reads, the limit
`CoversSelectCallPlaces` states with its example. Nor does it yet speak of
a program in which an overlapped run's member completes: `RealizesCalls`
admits no member's return, as its doc comment says, so the member step
speaks only of members that have not returned. -/
def RowApartSound : Prop :=
  ∀ (T K C P : Type) [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P]
    (prog : Prog T K) (c : C) (r : Realization T P) (env : Env),
    Accepted prog r.states → RealizesCalls c env prog r → ControlCellsStructural c prog r →
    SuppliedCodeConfined c prog r → ResolvedOverlapSound c env r → ConstArgsUnwritten prog →
    CoversSelectCallPlaces c env prog r → EntryReferentsApart c env prog r →
    ParametersMissOpenedStates c env prog r → RowApartHolds c env prog r

/-- EFF-5: the arguments of a call of an accepted program do not interfere.
Given that OWN-7's `disjoint` verdicts over the state's answers are true
(part L4, `ResolvedOverlapSound`) and that what the function's row and
contract hold apart is (`RowApartHolds`, which `RowApartSound` gives), at
every step of a call or of a self-tail transfer, which is judged as every call
is [FN-10], two compared effects of which one writes name places that do not
overlap. -/
def ArgumentsDoNotInterfere : Prop :=
  ∀ (T K C P : Type) [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P]
    (prog : Prog T K) (c : C) (r : Realization T P) (env : Env)
    (m : Machine P) (s : StrandId) (st : Strand P) (fr : Frame P) (fn : String) (i : Nat) (f : Fn T K)
    (b : BodyView T) (site : CallSite) (callee : Boundary T K) (x y : CallEffect),
    Accepted prog r.states → RealizesCalls c env prog r → ResolvedOverlapSound c env r →
    RowApartHolds c env prog r →
    RunningFrame c env m s st fr → r.site fr.point = some (fn, i) → prog.fn? fn = some f →
    f.body = some b → (b.node i).callSite? = some site → boundaryOf prog site.callee = some callee →
    (x, y) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args) (keySetReads site) →
    (x.access.write || y.access.write) = true →
    ∀ p ∈ r.placesAt m fr fn i x.access.path, ∀ q ∈ r.placesAt m fr fn i y.access.path,
      p.overlaps q = false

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
replaced activation are owed before its first row. -/
def TailTransferAsCall : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (e : P)
    (args : List (String × Held)) (rel : List (Place × (Owned → List ObjId))),
    m.strand? s = some st → st.frames = f :: callers → st.pending = [] → st.mode = .run →
    Code.rowAt c f.point f.act = .finish (.tail e args rel) →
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
  ∀ (T K C P : Type) [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P]
    (prog : Prog T K) (c : C) (r : Realization T P) (env : Env)
    (m : Machine P) (s : StrandId) (st : Strand P),
    Accepted prog r.states → RealizesCalls c env prog r → ControlCellsStructural c prog r →
    SuppliedCodeConfined c prog r →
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

/-- ERR-2: a match that passes the coverage judgment selects each value of
its scrutinee's type by exactly one arm, given that the types' values are
what part L3 says they are. -/
def MatchSelectsExactlyOne : Prop :=
  ∀ (T P : Type) [TypeSys T] (r : Realization T P) (t : T) (arms : List (List Label))
    (hasElse : Bool) (v : Owned),
    TypeValuesExact r → err2Check t arms hasElse = none → TypeSys.values t v →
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
  ∀ (T K C P : Type) [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P]
    (prog : Prog T K) (c : C) (r : Realization T P) (env : Env)
    (m m₁ : Machine P) (s : StrandId) (st : Strand P) (fr : Frame P)
    (fn : String) (f : Fn T K) (b : BodyView T) (i : Nat) (mode : PassMode) (ty : T)
    (ev : (Held → Row P) → Row P) (onOk : Owned → Row P) (onErr : Held → Row P) (w v : Owned),
    Accepted prog r.states → RealizesCalls c env prog r → ControlCellsStructural c prog r →
    RunningFrame c env m s st fr → stepAt c env m (.strand s) = some m₁ →
    r.site fr.point = some (fn, i) → prog.fn? fn = some f → f.body = some b →
    i ≠ b.normalExit → i ≠ b.returnSink → b.node i = .propagate mode ty →
    ForwardingRow c r f b fr.point fr.act ev onOk onErr →
    Passes ev st.reach m.store (.owned w) → forwardOutcome r.okTag r.errTag w = .ok (false, v) →
    ∃ store events ctl, execRow st.reach (Code.rowAt c fr.point fr.act) m.store [] = .ok store events ctl ∧
      ((ctl = .ret [v] ∧ CallerReceives st fr v m₁) ∨
       ∃ q ends rel sink next,
         ctl = .scopeExit ends rel sink ∧ WritesThen [q] [.owned v] (onErr (.owned v)) ctl ∧
         r.site sink = some (f.name, b.returnSink) ∧ ConsumesToReturn [q] [] (Code.rowAt c sink fr.act) ∧
         m₁.store.get? (st.reached q) = some (.owned v) ∧ m₁.strand? s = some next ∧
         next.pending = rel.map (fun x => Pending.release (st.reached x.1) x.2) ∧
         FailureAtSink c env m₁ s st fr sink q v)

/-- HOST-2: every execution's external history has the shape of HOST-2's
event table: a call is started once, its outcome produced at most once and
only after it starts, the context resumes once with the produced outcome,
and no event follows an end. It holds for every input, so it takes no
`HostPermits`. -/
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
context whose outstanding call names the place among its write places. A
host call that does not wait writes the same places in its own step
(`applyControl`). It holds for every input. -/
def HostCallWithinRow : Prop :=
  ∀ (P : Type) (env : Env) (m m' : Machine P) (s : StrandId),
    (produceStep env m s = some m' ∨ terminateStep env m = some m') →
    ∀ e ∈ m'.trace.toList.drop m.trace.size, ∀ a : Access, e.kind = .access a →
      a.kind = .write ∧ ∃ st ∈ m.strands, st.id = e.strand ∧
        ∃ (k : Nat) (dest : Place) (writes : List Place) (next : P),
          st.mode = .host k dest writes next none ∧ a.place ∈ writes

/-- A premise no rule of the draft gives [EFF-3]: a host function with an
empty row that does not wait gives equal outcomes for equal arguments within
one permitted history. Appendix B states it of no host function, and without
it EFF-3's licence has no ground for host functions; `PureLicenceSound`
takes it as a hypothesis for a host callee. Such a call completes in its own
step, one event (`EvKind.hostNow`). -/
def HostDeterministic {T K : Type} (prog : Prog T K) (permits : HostPermits) : Prop :=
  ∀ (h : List Event) (s s' o o' : StrandId) (fn : String) (args : List Owned) (k k' : Nat)
    (v v' : Held) (ws ws' : List Held) (xs xs' : List Access) (f : Fn T K),
    permits h → prog.fn? fn = some f → f.host = true → f.boundary.row = [] →
    f.boundary.waits = false →
    Event.mk s (.hostNow fn args k v ws xs) o false ∈ h → Event.mk s' (.hostNow fn args k' v' ws' xs') o' false ∈ h →
    v = v'

/-- A history with the events of the host calls of functions `fns` left
out: each call, its produced outcome and its resume, or the one event of a
call that does not wait. A call is known by its origin and its count among
that origin's host calls. -/
def dropCalls (fns : List String) : List (StrandId × Nat) → List Event → List Event
  | _, [] => []
  | gone, e :: rest =>
    match e.kind with
    | .hostCall fn _ k =>
      if fns.contains fn then dropCalls fns ((e.origin, k) :: gone) rest
      else e :: dropCalls fns gone rest
    | .hostProduce k _ _ =>
      if gone.contains (e.origin, k) then dropCalls fns gone rest else e :: dropCalls fns gone rest
    | .hostResume k =>
      if gone.contains (e.origin, k) then dropCalls fns gone rest else e :: dropCalls fns gone rest
    | .hostNow fn _ _ _ _ _ =>
      if fns.contains fn then dropCalls fns gone rest else e :: dropCalls fns gone rest
    | _ => e :: dropCalls fns gone rest

/-- The events of a history with each origin's host calls renumbered:
`seen` holds, for each call already met, its origin, its count in the
history and its new count. An origin's calls get the counts 0, 1, 2 and on
in their order of occurrence, and a produced outcome or a resume follows its
call's new count. A call that does not wait is kept without the accesses its
step made, whose places name activations. -/
def renumberHost : List (StrandId × Nat × Nat) → List Event → List Event
  | _, [] => []
  | seen, e :: rest =>
    let renamed := fun (k : Nat) =>
      ((seen.find? fun x => x.1 == e.origin && x.2.1 == k).map (·.2.2)).getD k
    let n := (seen.filter fun x => x.1 == e.origin).length
    match e.kind with
    | .hostCall fn args k =>
      { e with kind := .hostCall fn args n } :: renumberHost ((e.origin, k, n) :: seen) rest
    | .hostProduce k v ws => { e with kind := .hostProduce (renamed k) v ws } :: renumberHost seen rest
    | .hostResume k => { e with kind := .hostResume (renamed k) } :: renumberHost seen rest
    | .hostNow fn args k v ws _ =>
      { e with kind := .hostNow fn args n v ws [] } :: renumberHost ((e.origin, k, n) :: seen) rest
    | _ => e :: renumberHost seen rest

/-- A history with each origin's host calls numbered by their order of
occurrence in it. Two executions whose origins make the same host calls
apart from some left out have equal normalized histories, wherever in each
context the left-out calls fell. -/
def normalizeHost (h : List Event) : List Event := renumberHost [] h

/-- Two environments that agree on every input but those keyed by a count
that a deduplication shifts: the host's outcomes and writes and the order of
host effects (by an origin's count of host calls or the count of host
effects), where the host terminates (by the count of host effects; the
status is the same), each input value (by an origin's count of them), and
exhaustion (by a strand's count of steps). Positions and scan costs are
independent of these counts and stay fixed. The implementation's choice at
each overlap site is the same: it is keyed by an origin's count of sites,
which no deduplication shifts, since a licensed callee's code starts no
overlapped run (`LicensedStartsNone`). -/
def OnlyCountedInputsDiffer (env env' : Env) : Prop :=
  env'.inputs.sharedOrder = env.inputs.sharedOrder ∧
    env'.inputs.handleEndOrder = env.inputs.handleEndOrder ∧
    env'.inputs.firstEnd = env.inputs.firstEnd ∧
    env'.inputs.termination.map Prod.snd = env.inputs.termination.map Prod.snd ∧
    env'.inputs.maps = env.inputs.maps ∧
    env'.overlap = env.overlap

/-- The rows of a step that copies the values of `src` to `dst`, in order,
and goes on at `next`. -/
def copyRow {P : Type} : List Place → List Place → P → Row P
  | s :: ss, d :: ds, next => .read s fun h => .write d h (copyRow ss ds next)
  | _, _, next => .finish (.goto next)

/-- What deduplication reads of a call node's control as `NodeRealized`
gives it for a call that starts no strand: the argument values, the places
that receive the results and the point the caller goes on at. -/
structure CallEnd (P : Type) where
  args : List Held
  dests : List Place
  next : P

/-- A call node's control read as a call of `callee`: a host call of it when
a host module declares it (`host`), whose outcome goes to its one
destination, or a call, whose results go to its destinations; any other
control is none. -/
def callEnd {P : Type} (callee : String) (host : Bool) : Control P → Option (CallEnd P)
  | .host fn args _ dest _ next =>
    if host && fn == callee then some ⟨args.map Held.owned, [dest], next⟩ else none
  | .call _ args dests resume => if host then none else some ⟨args.map (·.2), dests, resume⟩
  | _ => none

/-- The host functions a call of `callee` may call: `callee` itself when a
host module declares it, and otherwise each host function a call node of a
function it reaches names (`fnReach`). `NodeRealized` admits a host call
only at a call node of the function it calls, so these bound the host calls
a call of `callee` makes. -/
def hostReach {T K : Type} (prog : Prog T K) (callee : String) : List String :=
  (fnReach prog callee).filter prog.isHost

/-- Code `c'` is code `c` with the call of `callee` at node `j` of function
`fn` deduplicated with its call at node `i` of the same activation: it
copies the results that call's destinations `src` hold to its own
destinations `dst` and goes on where the call would resume, and every other
row is `c`'s. The two calls are read as `NodeRealized` realizes them, a host
call for a host callee and a call for a callee with a definition
(`callEnd`). -/
def DedupedAt {T K C P : Type} [Code C P] (c c' : C) (r : Realization T P) (prog : Prog T K)
    (fn callee : String) (i j : Nat) : Prop :=
  (∀ pt act, r.site pt ≠ some (fn, j) → Code.rowAt c' pt act = Code.rowAt c pt act) ∧
  ∀ pt act, r.site pt = some (fn, j) →
    ∃ (src dst : List Place) (resume : P), src.length = dst.length ∧
      Code.rowAt c' pt act = copyRow src dst resume ∧
      (∀ pt' : P, r.site pt' = some (fn, i) →
        RowEnds (fun ctl => ∃ ce, callEnd callee (prog.isHost callee) ctl = some ce ∧ ce.dests = src)
          (fun _ => True) (Code.rowAt c pt' act)) ∧
      RowEnds (fun ctl => ∃ ce, callEnd callee (prog.isHost callee) ctl = some ce ∧ ce.dests = dst ∧
          ce.next = resume)
        (fun _ => True) (Code.rowAt c pt act)

/-- The calls of `callee` at nodes `i` and `j` of function `fn` receive equal
argument values in each activation: no write between them reaches what they
read. Parts L4 and L8 give it from the program. -/
def ArgsUnchangedBetween {T K C P : Type} [Code C P] (c : C) (r : Realization T P) (env : Env)
    (prog : Prog T K) (fn callee : String) (i j : Nat) : Prop :=
  ∀ (m m' : Machine P) (s s' : StrandId) (st st' : Strand P) (fr fr' : Frame P) (store store' : Store)
    (accs accs' : List RowEvent) (ctl ctl' : Control P) (ce ce' : CallEnd P),
    Reaches c env (Machine.start c) m → Reaches c env m m' →
    m.strand? s = some st → st.frames.head? = some fr → r.site fr.point = some (fn, i) →
    m'.strand? s' = some st' → st'.frames.head? = some fr' → r.site fr'.point = some (fn, j) →
    fr'.act = fr.act →
    execRow st.reach (Code.rowAt c fr.point fr.act) m.store [] = .ok store accs ctl →
    execRow st'.reach (Code.rowAt c fr'.point fr'.act) m'.store [] = .ok store' accs' ctl' →
    callEnd callee (prog.isHost callee) ctl = some ce → callEnd callee (prog.isHost callee) ctl' = some ce' →
    ce.args = ce'.args

/-- The results of the call of `callee` at node `i` of function `fn` are kept
until node `j`: wherever an execution has a frame at node `j`, an earlier
machine of the same run has that strand's frame, in the same activation, at
node `i`, whose call (`callEnd`) a later machine has completed, the frame
back in that activation at the point the call resumes at; and no access
after that completion, before the frame reaches node `j`, writes a place
that overlaps one of the call's destinations. These are the dominance and
no-write facts that EFF-3's "an equal call" presupposes of a deduplicated
call; parts L4 and L8 give them from the program. -/
def ResultsKeptBetween {T K C P : Type} [Code C P] (c : C) (r : Realization T P) (env : Env)
    (prog : Prog T K) (fn callee : String) (i j : Nat) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (st : Strand P) (fr : Frame P),
    Reaches c env (Machine.start c) m → m.strand? s = some st → st.frames.head? = some fr →
    r.site fr.point = some (fn, j) →
    ∃ (m₀ m₁ : Machine P) (st₀ st₁ : Strand P) (fr₀ fr₁ : Frame P) (store : Store)
      (accs : List RowEvent) (ctl : Control P) (ce : CallEnd P),
      Reaches c env (Machine.start c) m₀ ∧ Reaches c env m₀ m₁ ∧ Reaches c env m₁ m ∧
      m₀.strand? s = some st₀ ∧ st₀.frames.head? = some fr₀ ∧ r.site fr₀.point = some (fn, i) ∧
      fr₀.act = fr.act ∧
      execRow st₀.reach (Code.rowAt c fr₀.point fr₀.act) m₀.store [] = .ok store accs ctl ∧
      callEnd callee (prog.isHost callee) ctl = some ce ∧
      m₁.strand? s = some st₁ ∧ st₁.frames.head? = some fr₁ ∧ fr₁.point = ce.next ∧
      fr₁.act = fr.act ∧
      ∀ e ∈ m.trace.toList.drop m₁.trace.size, ∀ a : Access, e.kind = .access a → a.writes = true →
        ∀ d ∈ ce.dests, a.place.overlaps d = false

/-- EFF-3: deduplicating a licensed call with an equal call with equal
arguments changes no observable behavior, apart from the host calls the
deduplicated call can make. A licensed callee (`licensed`) has an empty row,
reaches no one-word cell, creates no new storage identity and does not wait,
so by WAIT-1 nothing it reaches ends the execution. Its code agrees with the
licence by premises the statement takes by name: no row of a function it may
run creates an object (`LicensedCreatesNone`) or makes a shared effect
(`LicensedSharesNone`), EFF-3's own conditions [EXEC-2, SHARE-3], which
parts L3 and L4 owe; and the code it may run is the realized bodies' and the
confined supplied definitions' (`ControlCellsStructural`,
`SuppliedCodeConfined`). The two calls receive equal arguments
(`ArgsUnchangedBetween`), and the first call's results stay in its
destinations until the second (`ResultsKeptBetween`), which parts L4 and L8
owe. The callee may be a host function or a function with a definition; the
host's histories are permitted ones (`HostPermits`); a host callee is
deterministic (`HostDeterministic`), and a callee with a definition returns
equal results for equal arguments (`SourceCallDeterministic`), premises no
rule of the draft gives; and the callee starts no strand
(`LicensedStartsNone`), a third.

`DedupedAt` replaces node `j` in every activation, so the node may run many
times, in a loop or in each call of its function, and each run leaves out
steps and host calls and shifts the later counts of its context. So the
deduplicated code runs under inputs that differ only where those counts key
them (`OnlyCountedInputsDiffer`), and the two histories are compared with the
events of the host functions the callee reaches (`hostReach`) left out of
both (`dropCalls`), and each origin's remaining host calls numbered by
their order of occurrence (`normalizeHost`). The events compared name no
activation, `normalizeHost` leaving out the accesses a call that does not
wait carries, so
the calls of those host functions made outside the deduplicated call are
left out too, and the activations a deduplicated call of a function with a
definition does not begin, which renumber its context's later activations,
change no event: a produced outcome names the values the host writes, not
their places. Every other host call's outcome and writes are in the compared
lists, so they pin the inputs `c'` runs under. The outcomes of the reached
host calls `c'` keeps are in neither list; no event carries an input value
or an exhaustion, so the input values, exhaustion and termination count of
those inputs are bounded only by the later compared host events and the end
status. The overlap choice is the one `c` ran under. What the callee's body reads reaches the rest of the execution only
through its results, which the determinism premises make equal to those `c`
received. -/
def PureLicenceSound : Prop :=
  ∀ (T K C P : Type) [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P]
    (prog : Prog T K) (c c' : C) (r : Realization T P) (env : Env)
    (permits : HostPermits) (fn : String) (i j : Nat) (site : CallSite) (d d' : Nat)
    (f : Fn T K) (b : BodyView T) (callee : Boundary T K),
    Accepted prog r.states → RealizesCalls c env prog r → ControlCellsStructural c prog r →
    SuppliedCodeConfined c prog r → InputsPermitted permits c env →
    (prog.isHost site.callee = true → HostDeterministic prog permits) →
    (prog.isHost site.callee = false → SourceCallDeterministic c r env site.callee) →
    LicensedStartsNone c prog r site.callee → LicensedCreatesNone c prog r site.callee →
    LicensedSharesNone c prog r site.callee →
    prog.fn? fn = some f → f.body = some b → b.node i = .call site d → b.node j = .call site d' →
    boundaryOf prog site.callee = some callee → licensed callee false false = true →
    ArgsUnchangedBetween c r env prog fn site.callee i j →
    ResultsKeptBetween c r env prog fn site.callee i j → DedupedAt c c' r prog fn site.callee i j →
    ∀ m₁ : Machine P, Reaches c env (Machine.start c) m₁ → Final c env m₁ →
      ∃ (env' : Env) (m₂ : Machine P), OnlyCountedInputsDiffer env env' ∧
        Reaches c' env' (Machine.start c') m₂ ∧ Final c' env' m₂ ∧
        normalizeHost (dropCalls (hostReach prog site.callee) [] (history m₂.trace)) =
          normalizeHost (dropCalls (hostReach prog site.callee) [] (history m₁.trace)) ∧
        m₂.ended = m₁.ended

end Kernel
