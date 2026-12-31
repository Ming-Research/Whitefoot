module

public import Whitefoot.OwnProofs.Interface

/-!
# The obligations of the frame invariant's induction, one per kind of step

`OwnProofs/Interface.lean` says what they are for; `framesAgree_of_obligations`
proves the invariant from them.
-/

@[expose] public section


namespace Kernel

/-! ## The obligations, one per kind of step -/

/-- Block E (#926): the machine a realized run starts with agrees: the
entry's arguments are bound as a call binds them (`EntryRealized`), and its
state on entry is the entry state, whose reference variables' descriptions
are joined with the header's summary where node 0 is a loop head
(`enterHolders`). -/
def StartAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty),
    R.Reached (Machine.start R.code) → R.AllAgree (Machine.start R.code)

/-- Block E (#1072): a step a strand owes after a scope exit or a close, a release
or an end of life, keeps the invariant. -/
def OwedStepAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P),
    R.StepFrom m s st m' → st.pending ≠ [] → R.AllAgree m'

/-- Block D (#817): a realized row step that goes on at a node of its
function keeps the invariant (`RowEventsAgreeShared`, `EdgeKeepsAgreement`,
`SuspendedFramesAgree`). -/
def GotoStepAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.goto n) → R.AllAgree m'

/-- Block E (#1071): a realized row step that leaves scopes keeps the
invariant: the bindings that leave scope, and the releases the strand then
owes. -/
def ScopeExitStepAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (es : List String) (rs : List (Place × (Owned → List ObjId))) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.scopeExit es rs n) → R.AllAgree m'

/-- Block D (#817): a realized row step that creates an object keeps
the invariant. -/
def CreateStepAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (k : ObjKind) (w : Owned → List ObjId) (v : Owned) (d : Place) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.create k w v d n) → R.AllAgree m'

/-- Block F, part 3 (#930): a realized row step that calls keeps the
invariant: the callee's frame agrees with its entry state, and the caller
waits on it. -/
def CallEntryAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (entry : P) (args : List (String × Held)) (dests : List Place) (resume : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.call entry args dests resume) → R.AllAgree m'

/-- A realized row step that ends in a self-tail transfer keeps the
invariant: the activation that replaces the running one agrees with the
entry state of the function, and every frame below waits for it as it waited
for the replaced one. -/
def TailStepAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (entry : P) (args : List (String × Held)) (rel : List (Place × (Owned → List ObjId))),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.tail entry args rel) → R.AllAgree m'

/-- Block F, part 3 (#930): a realized row step that returns keeps the
invariant: the caller resumes with its result written. -/
def ReturnAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (r : List Owned),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.ret r) → R.AllAgree m'

/-- Block D (#1514): a step of one strand, of whatever kind, leaves every
other strand of the machine as it was and its frames in agreement. -/
def OtherStrandsAgree : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s t : StrandId)
    (st other : Strand P),
    R.StepFrom m s st m' → m'.ended = none → t ≠ s → m.strand? t = some other →
    m'.strand? t = some other ∧ R.StackAgrees m' other.awaited (pendingPlaces other.pending) other.frames

/-- A realized row step that starts a strand keeps the invariant: the
starting frame goes on at its node's successor, its arguments moved or copied
into the started strand, whose one frame agrees with the state on entry to
its function [WAIT-3]. -/
def StartStepAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (entry : P) (args : List (String × Held)) (dest : Option Place) (n : P) (walk : Option (Owned → List ObjId)),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.start entry args dest n walk) → R.AllAgree m'

/-- A realized row step that joins every strand its frame started, or the one
whose result goes to a binding, keeps the invariant: the strand waits at the
join's node, whose only event is the join (`nodeFormed`), its frame judged
against the state on entry to the node [WAIT-3]. -/
def JoinStepAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (ctl : Control P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs ctl → ((∃ n, ctl = .join n) ∨ ∃ d n, ctl = .joinOne d n) →
    R.AllAgree m'

/-- A realized row step that gives a further handle keeps the invariant: the
object the handle its node's event reads names gains a handle, written to the
event's binding [EXEC-2]. -/
def ShareStepAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (o : ObjId) (d : Place) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.share o d n) → R.AllAgree m'

/-- A realized row step that closes a handle keeps the invariant: the binding
of the handle is consumed, and the analysis holds valid no reference to it. -/
def CloseStepAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (handle dest : Place) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.close handle dest n) → R.AllAgree m'

/-- A realized row step that begins an atomic statement keeps the invariant:
its binding holds the reference to the whole state of the object the handle
it read names, and the strand waits at the begin's node, whose only event is
the begin (`nodeFormed`), its frame judged against the state on entry to the
node, until the statement takes effect [SHARE-2, SHARE-3]. -/
def AtomicBeginStepAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (o : ObjId) (h : Atomic) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.atomicBegin o h n) → R.AllAgree m'

/-- A realized row step that completes an atomic statement keeps the
invariant: the strand no longer holds the object, whose life may end there if
the statement held its last handle, and the analysis ends every reference
rooted at the statement's state at the end (`evStep`), before the binding's
scope exit that follows (`Body.atomicsFormed`) [SHARE-3, EXEC-2]. -/
def AtomicEndStepAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.atomicEnd n) → R.AllAgree m'

/-- Block F, part 1 (#819): every other step keeps the invariant: a step of
a strand in the mode that joins, which writes each joined strand's result to
its binding and ends the joined strands' first activations [WAIT-3]; a step
of a strand whose atomic statement has begun and not taken effect, which reads
a guard's word, takes effect, holding the object, and goes on at the
statement's block, or starts its guard's reads again [SHARE-3]; and a step of
a strand with no frame or whose row is not defined, which gives no machine. The
resume of a strand that waited on the host is `HostResumeAgrees`'s. A
realized run reaches no overlap site: `controlMatches` admits no control that
does (`reached_strands`, `OwnProofs/Strands.lean`). -/
def OtherStepsAgree : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P),
    R.StepFrom m s st m' → st.pending = [] →
    ¬ (st.mode = .run ∧ ∃ f callers store evs ctl, st.frames = f :: callers ∧
        R.result m st f = .ok store evs ctl) →
    ¬ st.atHost → R.AllAgree m'

/-- A realized row step that takes an input keeps the invariant: the input's
value, of the shape of its binding's type, goes to the event's binding [EXEC-7]. -/
def InputStepAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (d : Place) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.input d n) → R.AllAgree m'

/-- A realized row step whose host call ends the execution keeps the
invariant, which then asks only that the machine keep its trace [HOST-2]. -/
def EndExecutionStepAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (name : String) (args : List Owned) (status : Held) (d : Option Place),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.endExecution name args status d) → R.AllAgree m'

/-- A realized row step that calls a host function keeps the invariant. One
that waits leaves the frame at the point the call goes on at, but for the
place its outcome goes to (`Strand.awaited`); one that does not writes what
the host gives and its outcome in the same step [HOST-2, WAIT-2]. -/
def HostCallStepAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (name : String) (args : List Owned) (waits : Bool) (d : Place) (writes : List Place) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.host name args waits d writes n) → R.AllAgree m'

/-- The step in which a strand takes the outcome of its host call keeps the
invariant: the outcome fills the one place the strand's first frame did not
hold what its state gives it [HOST-2, WAIT-2]. -/
def HostResumeAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P),
    R.StepFrom m s st m' → st.pending = [] → st.atHost → R.AllAgree m'

/-- A step of the host keeps the invariant. The host produces the outcome of
a strand's waiting host call, which writes what the host gives through the
call's arguments, or terminates the execution [HOST-2], after which the
invariant asks only that the machine keep its trace. Both invariants hold of
every machine so far (`Realized.AgreedRun`), the one the call was made at
included. -/
def HostStepsAgree : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P)
    (src : StepSource),
    R.Reached m → R.AgreedRun m → R.Carries m src m' → (∀ s, src ≠ .strand s) → R.Goes m src m' →
    R.AllAgree m'

/-- Every step keeps the fit of the states strands hold with their
statements' types (`SeqRun.OpenFit`), and that of the storage of the entry's
caller with the types it gave (`SeqRun.CallerFit`). -/
def StepsKeepStates : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P)
    (src : StepSource),
    R.Reached m → R.Edge m src m' → R.AgreedRun m → R.Goes m src m' →
    R.OpenFit m' ∧ R.CallerFit m'

/-! ## The obligations of the second invariant, one per kind of step

Each takes the hypotheses of the frame invariant's obligation of its kind,
`SeqRun.StepFrom` holding both invariants at the step's machine, and
concludes the second invariant at the next machine (`Realized.AllShare`).
Block D's part 5c proves them: the start in part 5c2, the others in part
5c5. -/

/-- Part 5c2: the machine a realized run starts with has the second
invariant: its frame's state on entry reads below the identities of the head
node 0 is, if it is one, under the map those identities take there. -/
def StartShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty),
    R.Reached (Machine.start R.code) → R.AllShare (Machine.start R.code)

/-- Part 5c5: a step a strand owes after a scope exit or a close, a release or an
end of life, keeps the second invariant. -/
def OwedStepShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P),
    R.StepFrom m s st m' → st.pending ≠ [] → R.AllShare m'

/-- Part 5c5: a realized row step that goes on at a node of its function
keeps the second invariant (`RowKeepsSharing`,
and `EdgeKeepsSharing` under the frame's valuations before and after the
step, which `CapturesKept` relates by `CapturesCarried`). -/
def GotoStepShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.goto n) → R.AllShare m'

/-- Part 5c5: a realized row step that leaves scopes keeps the second
invariant. -/
def ScopeExitStepShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (es : List String) (rs : List (Place × (Owned → List ObjId))) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.scopeExit es rs n) → R.AllShare m'

/-- Part 5c5: a realized row step that creates an object keeps the
second invariant. -/
def CreateStepShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (k : ObjKind) (w : Owned → List ObjId) (v : Owned) (d : Place) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.create k w v d n) → R.AllShare m'

/-- Part 5c5: a realized row step that calls keeps the second invariant: the
callee's frame on entry to its body, and the caller, which waits while the
callee writes, at the node it resumes at. -/
def CallEntryShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (entry : P) (args : List (String × Held)) (dests : List Place) (resume : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.call entry args dests resume) → R.AllShare m'

/-- A realized row step that ends in a self-tail transfer keeps the second
invariant: the new activation's frame on entry to its body, and every frame
below, which goes on waiting. -/
def TailStepShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (entry : P) (args : List (String × Held)) (rel : List (Place × (Owned → List ObjId))),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.tail entry args rel) → R.AllShare m'

/-- Part 5c5: a realized row step that returns keeps the second invariant:
the caller resumes with its result written. -/
def ReturnShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (r : List Owned),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.ret r) → R.AllShare m'

/-- Part 5c5: every other step keeps the second invariant: a step of a
strand in the mode that joins, a step of a strand whose atomic statement has
begun and not taken effect, and a step that gives no machine. -/
def OtherStepsShare : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P),
    R.StepFrom m s st m' → st.pending = [] →
    ¬ (st.mode = .run ∧ ∃ f callers store evs ctl, st.frames = f :: callers ∧
        R.result m st f = .ok store evs ctl) →
    ¬ st.atHost → R.AllShare m'

/-- Part 5c5: a realized row step that starts a strand keeps the second
invariant: the starting frame at its node's successor, and the started
strand's one frame on entry to its function. -/
def StartStepShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (entry : P) (args : List (String × Held)) (dest : Option Place) (n : P) (walk : Option (Owned → List ObjId)),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.start entry args dest n walk) → R.AllShare m'

/-- Part 5c5: a realized row step that joins every strand its frame started,
or the one whose result goes to a binding, keeps the second invariant. -/
def JoinStepShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (ctl : Control P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs ctl → ((∃ n, ctl = .join n) ∨ ∃ d n, ctl = .joinOne d n) →
    R.AllShare m'

/-- A realized row step that takes an input keeps the second invariant. -/
def InputStepShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (d : Place) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.input d n) → R.AllShare m'

/-- A realized row step whose host call ends the execution keeps the second
invariant, which asks nothing of an execution that has ended. -/
def EndExecutionStepShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (name : String) (args : List Owned) (status : Held) (d : Option Place),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.endExecution name args status d) → R.AllShare m'

/-- A realized row step that calls a host function keeps the second
invariant. -/
def HostCallStepShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (name : String) (args : List Owned) (waits : Bool) (d : Place) (writes : List Place) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.host name args waits d writes n) → R.AllShare m'

/-- The step in which a strand takes the outcome of its host call keeps the
second invariant. -/
def HostResumeShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P),
    R.StepFrom m s st m' → st.pending = [] → st.atHost → R.AllShare m'

/-- A step of the host keeps the second invariant: what the host writes
through a call's arguments leaves every frame's references as they were, and
once the host has terminated the execution the invariant asks nothing of the
machine. -/
def HostStepsShare : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P)
    (src : StepSource),
    R.Reached m → R.AgreedRun m → R.Carries m src m' → (∀ s, src ≠ .strand s) → R.Goes m src m' →
    R.AllShare m'

/-- A realized row step that gives a further handle keeps the second
invariant. -/
def ShareStepShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (o : ObjId) (d : Place) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.share o d n) → R.AllShare m'

/-- A realized row step that closes a handle keeps the second invariant. -/
def CloseStepShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (handle dest : Place) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.close handle dest n) → R.AllShare m'

/-- A realized row step that begins an atomic statement keeps the second
invariant: the strand waits at the begin's node. -/
def AtomicBeginStepShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (o : ObjId) (h : Atomic) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.atomicBegin o h n) → R.AllShare m'

/-- A realized row step that completes an atomic statement keeps the second
invariant. -/
def AtomicEndStepShares : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.atomicEnd n) → R.AllShare m'

/-- A shift (`SeqRun.Shift`) keeps the frame invariant. -/
def ShiftsAgree : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId),
    R.Reached m → R.AgreedRun m → R.Edge m (.strand s) m' → R.Goes m (.strand s) m' → R.Shift m s m' → R.AllAgree m'

/-- A shift (`SeqRun.Shift`) keeps the second invariant. -/
def ShiftsShare : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId),
    R.Reached m → R.AgreedRun m → R.Edge m (.strand s) m' → R.Goes m (.strand s) m' → R.Shift m s m' → R.AllShare m'

/-! ## The induction -/

/-- Preserve both invariants on one transition. The destination supplies
only the structural entry witnesses and liveness of held objects. -/
theorem agreedRun_step_of_obligations (hOwed : OwedStepAgrees)
    (hGoto : GotoStepAgrees) (hExit : ScopeExitStepAgrees) (hCreate : CreateStepAgrees)
    (hCall : CallEntryAgrees) (hTail : TailStepAgrees) (hRet : ReturnAgrees) (hOther : OtherStepsAgree)
    (hStartStep : StartStepAgrees) (hJoinStep : JoinStepAgrees) (hShareStep : ShareStepAgrees)
    (hCloseStep : CloseStepAgrees)
    (hBeginStep : AtomicBeginStepAgrees) (hEndStep : AtomicEndStepAgrees) (hHost : HostStepsAgree)
    (hInput : InputStepAgrees) (hEnd : EndExecutionStepAgrees) (hCallHost : HostCallStepAgrees)
    (hResume : HostResumeAgrees)
    (sOwed : OwedStepShares) (sGoto : GotoStepShares)
    (sExit : ScopeExitStepShares) (sCreate : CreateStepShares) (sCall : CallEntryShares)
    (sTail : TailStepShares) (sRet : ReturnShares) (sOther : OtherStepsShare) (sStartStep : StartStepShares)
    (sJoinStep : JoinStepShares) (sShareStep : ShareStepShares) (sCloseStep : CloseStepShares) (sBeginStep : AtomicBeginStepShares)
    (sEndStep : AtomicEndStepShares) (sHost : HostStepsShare)
    (sInput : InputStepShares) (sEnd : EndExecutionStepShares) (sCallHost : HostCallStepShares)
    (sResume : HostResumeShares) (hShift : ShiftsAgree) (sShift : ShiftsShare) (hStates : StepsKeepStates)
    {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m₁ m₂ : Machine P) (src : StepSource)
    (hreached : R.Reached m₁) (hafter : R.Edge m₁ src m₂) (history : R.AgreedRun m₁)
    (hstep : R.Goes m₁ src m₂) : R.AgreedRun m₂ := by
  have hr := hreached.2.2.1
  have hq : R.AllAgree m₁ ∧ R.AllShare m₁ := ⟨history.agree, history.share⟩
  suffices both : R.AllAgree m₂ ∧ R.AllShare m₂ from
    .step src history hstep both.1 both.2 (hStates C P Ty R m₁ m₂ src hreached hafter history hstep)
  cases src with
  | host s =>
    exact ⟨hHost C P Ty R m₁ m₂ (.host s) hreached history hafter.captures (by intro _ h; cases h) hstep,
      sHost C P Ty R m₁ m₂ (.host s) hreached history hafter.captures (by intro _ h; cases h) hstep⟩
  | terminate =>
    exact ⟨hHost C P Ty R m₁ m₂ .terminate hreached history hafter.captures (by intro _ h; cases h) hstep,
      sHost C P Ty R m₁ m₂ .terminate hreached history hafter.captures (by intro _ h; cases h) hstep⟩
  | strand s =>
    have goes := hstep
    have went := hr.steps goes
    cases went with
    | shift sh =>
      exact ⟨hShift C P Ty R m₁ m₂ s hreached history hafter goes sh,
        sShift C P Ty R m₁ m₂ s hreached history hafter goes sh⟩
    | honest hstep =>
    have hstep : stepBy R.code R.env m₁ s = some m₂ := hstep
    obtain ⟨_, _, hn⟩ := stepBy_next hstep
    obtain ⟨hend, ⟨st, hs, _⟩, _⟩ := stepStrand_next_shape hn
    have hfrom : R.StepFrom m₁ s st m₂ := by
      unfold SeqRun.StepFrom
      exact ⟨hreached, hq.1, hs, hstep, hq.2, history, hafter, goes⟩
    by_cases hpend : st.pending = []
    · by_cases hrow : st.mode = .run ∧ ∃ f callers store evs ctl, st.frames = f :: callers ∧
          R.result m₁ st f = .ok store evs ctl
      · obtain ⟨hmode, f, callers, store, evs, ctl, hfr, hres⟩ := hrow
        have hrun : R.Running m₁ s st f := by
          unfold SeqRun.Running
          exact ⟨⟨hr, hr.still hstep hs hpend hmode hfr⟩, hend, hs, hpend, hmode, callers, hfr⟩
        obtain ⟨fn, j, _, hrz⟩ := realizes_at hreached.1 hrun
        have hres' := hres
        unfold Realized.result at hres'
        rw [hres'] at hrz
        have hk := stepRealizes_controls hrz
        cases ctl with
        | goto n =>
          exact ⟨hGoto C P Ty R m₁ m₂ s st f callers store evs n hfrom hpend hmode hfr hres,
            sGoto C P Ty R m₁ m₂ s st f callers store evs n hfrom hpend hmode hfr hres⟩
        | scopeExit es rs n =>
          exact ⟨hExit C P Ty R m₁ m₂ s st f callers store evs es rs n hfrom hpend hmode hfr hres,
            sExit C P Ty R m₁ m₂ s st f callers store evs es rs n hfrom hpend hmode hfr hres⟩
        | call entry args dests resume =>
          exact ⟨hCall C P Ty R m₁ m₂ s st f callers store evs entry args dests resume hfrom hpend hmode hfr hres,
            sCall C P Ty R m₁ m₂ s st f callers store evs entry args dests resume hfrom hpend hmode hfr hres⟩
        | tail entry args rel =>
          exact ⟨hTail C P Ty R m₁ m₂ s st f callers store evs entry args rel hfrom hpend hmode hfr hres,
            sTail C P Ty R m₁ m₂ s st f callers store evs entry args rel hfrom hpend hmode hfr hres⟩
        | ret r =>
          exact ⟨hRet C P Ty R m₁ m₂ s st f callers store evs r hfrom hpend hmode hfr hres,
            sRet C P Ty R m₁ m₂ s st f callers store evs r hfrom hpend hmode hfr hres⟩
        | create k w v d n =>
          exact ⟨hCreate C P Ty R m₁ m₂ s st f callers store evs k w v d n hfrom hpend hmode hfr hres,
            sCreate C P Ty R m₁ m₂ s st f callers store evs k w v d n hfrom hpend hmode hfr hres⟩
        | start entry args dest n walk =>
          exact ⟨hStartStep C P Ty R m₁ m₂ s st f callers store evs entry args dest n walk hfrom hpend hmode hfr hres,
            sStartStep C P Ty R m₁ m₂ s st f callers store evs entry args dest n walk hfrom hpend hmode hfr hres⟩
        | join n =>
          exact ⟨hJoinStep C P Ty R m₁ m₂ s st f callers store evs _ hfrom hpend hmode hfr hres (.inl ⟨n, rfl⟩),
            sJoinStep C P Ty R m₁ m₂ s st f callers store evs _ hfrom hpend hmode hfr hres (.inl ⟨n, rfl⟩)⟩
        | joinOne d n =>
          exact ⟨hJoinStep C P Ty R m₁ m₂ s st f callers store evs _ hfrom hpend hmode hfr hres
              (.inr ⟨d, n, rfl⟩),
            sJoinStep C P Ty R m₁ m₂ s st f callers store evs _ hfrom hpend hmode hfr hres
              (.inr ⟨d, n, rfl⟩)⟩
        | share o d n =>
          exact ⟨hShareStep C P Ty R m₁ m₂ s st f callers store evs o d n hfrom hpend hmode hfr hres,
            sShareStep C P Ty R m₁ m₂ s st f callers store evs o d n hfrom hpend hmode hfr hres⟩
        | close handle dest n =>
          exact ⟨hCloseStep C P Ty R m₁ m₂ s st f callers store evs handle dest n hfrom hpend hmode hfr hres,
            sCloseStep C P Ty R m₁ m₂ s st f callers store evs handle dest n hfrom hpend hmode hfr hres⟩
        | atomicBegin o h n =>
          exact ⟨hBeginStep C P Ty R m₁ m₂ s st f callers store evs o h n hfrom hpend hmode hfr hres,
            sBeginStep C P Ty R m₁ m₂ s st f callers store evs o h n hfrom hpend hmode hfr hres⟩
        | atomicEnd n =>
          exact ⟨hEndStep C P Ty R m₁ m₂ s st f callers store evs n hfrom hpend hmode hfr hres,
            sEndStep C P Ty R m₁ m₂ s st f callers store evs n hfrom hpend hmode hfr hres⟩
        | input d n =>
          exact ⟨hInput C P Ty R m₁ m₂ s st f callers store evs d n hfrom hpend hmode hfr hres,
            sInput C P Ty R m₁ m₂ s st f callers store evs d n hfrom hpend hmode hfr hres⟩
        | endExecution name args status d =>
          exact ⟨hEnd C P Ty R m₁ m₂ s st f callers store evs name args status d hfrom hpend hmode hfr hres,
            sEnd C P Ty R m₁ m₂ s st f callers store evs name args status d hfrom hpend hmode hfr hres⟩
        | host name args waits d writes n =>
          exact ⟨hCallHost C P Ty R m₁ m₂ s st f callers store evs name args waits d writes n hfrom hpend hmode hfr hres,
            sCallHost C P Ty R m₁ m₂ s st f callers store evs name args waits d writes n hfrom hpend hmode hfr hres⟩
        | _ => simp [Control.realizable, Control.concurrent] at hk
      · by_cases host : st.atHost
        · exact ⟨hResume C P Ty R m₁ m₂ s st hfrom hpend host, sResume C P Ty R m₁ m₂ s st hfrom hpend host⟩
        · exact ⟨hOther C P Ty R m₁ m₂ s st hfrom hpend hrow host,
            sOther C P Ty R m₁ m₂ s st hfrom hpend hrow host⟩
    · exact ⟨hOwed C P Ty R m₁ m₂ s st hfrom hpend, sOwed C P Ty R m₁ m₂ s st hfrom hpend⟩

/-- Both invariants hold of every machine of a realized run and of every
machine before it (`SeqRun.AgreedRun`), by induction on the run from its
start: each step is of one kind, and that kind's two
obligations keep them, each strand step's given both at the step's machine
(`SeqRun.StepFrom`), with the run so far. A step of the host is `HostStepsAgree`'s and
`HostStepsShare`'s, and the resume of a strand that waited on the host
`HostResumeAgrees`'s and `HostResumeShares`'s, a shift `ShiftsAgree`'s and
`ShiftsShare`'s. A row step's control is one a
realized step ends with, or one that starts or joins a strand, shares or closes a
handle, or begins or completes an atomic statement (`stepRealizes_controls`). -/
theorem allAgree_of_reached (hStart : StartAgrees) (hOwed : OwedStepAgrees)
    (hGoto : GotoStepAgrees) (hExit : ScopeExitStepAgrees) (hCreate : CreateStepAgrees)
    (hCall : CallEntryAgrees) (hTail : TailStepAgrees) (hRet : ReturnAgrees) (hOther : OtherStepsAgree)
    (hStartStep : StartStepAgrees) (hJoinStep : JoinStepAgrees) (hShareStep : ShareStepAgrees)
    (hCloseStep : CloseStepAgrees)
    (hBeginStep : AtomicBeginStepAgrees) (hEndStep : AtomicEndStepAgrees) (hHost : HostStepsAgree)
    (hInput : InputStepAgrees) (hEnd : EndExecutionStepAgrees) (hCallHost : HostCallStepAgrees)
    (hResume : HostResumeAgrees)
    (sStart : StartShares) (sOwed : OwedStepShares) (sGoto : GotoStepShares)
    (sExit : ScopeExitStepShares) (sCreate : CreateStepShares) (sCall : CallEntryShares)
    (sTail : TailStepShares) (sRet : ReturnShares) (sOther : OtherStepsShare) (sStartStep : StartStepShares)
    (sJoinStep : JoinStepShares) (sShareStep : ShareStepShares) (sCloseStep : CloseStepShares) (sBeginStep : AtomicBeginStepShares)
    (sEndStep : AtomicEndStepShares) (sHost : HostStepsShare)
    (sInput : InputStepShares) (sEnd : EndExecutionStepShares) (sCallHost : HostCallStepShares)
    (sResume : HostResumeShares) (hShift : ShiftsAgree) (sShift : ShiftsShare) (hStates : StepsKeepStates)
    {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m : Machine P)
    (hp : R.Reached m) : R.AgreedRun m := by
  have first : R.Reached (Machine.start R.code) := hp.earlier hp.2.2.1.start hp.2.2.1.2
  refine hp.along (fun m => R.AgreedRun m) (.start (here := hp.2.2.1.start) (hStart C P Ty R first) (sStart C P Ty R first)) ?_
  intro m₁ m₂ src hreached hafter history hstep
  exact agreedRun_step_of_obligations
    hOwed hGoto hExit hCreate hCall hTail hRet hOther
    hStartStep hJoinStep hShareStep hCloseStep hBeginStep hEndStep hHost hInput
    hEnd hCallHost hResume sOwed sGoto sExit sCreate sCall
    sTail sRet sOther sStartStep sJoinStep sShareStep sCloseStep sBeginStep
    sEndStep sHost sInput sEnd sCallHost sResume hShift sShift hStates
    R m₁ m₂ src hreached (hafter.edge hreached.2.2.1 hstep) history hstep

/-- The reachable-machine result also gives the statement over runs,
whose extra trace premises the induction does not need. -/
theorem framesAgree_of_obligations (hStart : StartAgrees) (hOwed : OwedStepAgrees)
    (hGoto : GotoStepAgrees) (hExit : ScopeExitStepAgrees) (hCreate : CreateStepAgrees)
    (hCall : CallEntryAgrees) (hTail : TailStepAgrees) (hRet : ReturnAgrees) (hOther : OtherStepsAgree)
    (hStartStep : StartStepAgrees) (hJoinStep : JoinStepAgrees) (hShareStep : ShareStepAgrees)
    (hCloseStep : CloseStepAgrees)
    (hBeginStep : AtomicBeginStepAgrees) (hEndStep : AtomicEndStepAgrees) (hHost : HostStepsAgree)
    (hInput : InputStepAgrees) (hEnd : EndExecutionStepAgrees) (hCallHost : HostCallStepAgrees)
    (hResume : HostResumeAgrees)
    (sStart : StartShares) (sOwed : OwedStepShares) (sGoto : GotoStepShares)
    (sExit : ScopeExitStepShares) (sCreate : CreateStepShares) (sCall : CallEntryShares)
    (sTail : TailStepShares) (sRet : ReturnShares) (sOther : OtherStepsShare) (sStartStep : StartStepShares)
    (sJoinStep : JoinStepShares) (sShareStep : ShareStepShares) (sCloseStep : CloseStepShares) (sBeginStep : AtomicBeginStepShares)
    (sEndStep : AtomicEndStepShares) (sHost : HostStepsShare)
    (sInput : InputStepShares) (sEnd : EndExecutionStepShares) (sCallHost : HostCallStepShares)
    (sResume : HostResumeShares) (hShift : ShiftsAgree) (sShift : ShiftsShare) (hStates : StepsKeepStates) : FramesAgree := by
  intro C P Ty _ _ R m hp
  exact (allAgree_of_reached hStart hOwed hGoto hExit hCreate hCall hTail hRet hOther hStartStep hJoinStep
    hShareStep hCloseStep hBeginStep hEndStep hHost hInput hEnd hCallHost hResume sStart sOwed sGoto sExit sCreate sCall sTail
    sRet sOther sStartStep
    sJoinStep sShareStep sCloseStep sBeginStep sEndStep sHost sInput sEnd sCallHost
    sResume hShift sShift hStates R m (SeqRun.reached_of_premises hp)).agree

end Kernel
