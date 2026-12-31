module

public import Whitefoot.CallReadStatements
public import Whitefoot.DescribeStatements.ClauseReads
public import Whitefoot.DescribeStatements.Headers

/-!
# The parts of `ClauseReadsAvailable` (part L8)

What a contract or an invariant reads is there where it is judged
(`ReadsThere`). `DescribeProof/ClauseReads/Entry.lean` proves it of an entry.
The return reads split by callee. The proof for source functions is in
`DescribeProof/ClauseReads/PassedTyped.lean`. The library and host cases
are open under #2176. `DescribeProof/Rows.lean` combines the parts, and
`research/investigations/spec-redesign/LEAN-L8/1911.md` says how each is to be
proved and at which machines it may use the answers of chapter 7's derivation.

- `InvariantRootsLive` (#2028): each binding an invariant reads holds a value where
  the invariant is read, and each reference it reads through is valid and
  refers to values. It is what chapter 7 judges of these reads
  (`clauseRejections`), carried to the arrival.
- `InvariantsReadThere` (#2029): so what the invariants read is there, in the states
  their batches are derived in. It speaks of symbolic states alone, and
  `DescribeProof/ClauseReads/Invariants.lean` proves it.
- `ReturnsReadThere` (`returnsReadThere`, #2030): what the clauses of the return of a call of a
  function of the source read is there, along the callee's run.
  `SuppliedReturnsReadThere` (`EntryReturnStatements.lean`, #2176) says it of a
  library and a host function.

None of them takes `ClauseReadsAvailable`, or a statement that takes it.
-/

@[expose] public section


namespace Kernel

/-! ## The roots the invariants read -/

/-- The root `x` of a state holds a value at an arrival [OWN-17], an owned one
where its type is no reference's [TYPE-12]; and, where a clause reads `through`
it, a valid reference [REF-2] to values of its type, no more of them than a
length counts. That the state covers the arrival does not say the second: a
type with neither a range nor variants is met by any reference
(`typedHeld`). -/
def RootLive (σ : StateSetting) (st : State σ) (a : ArrivalAt σ) (x : String) (through : Bool) : Prop :=
  ∃ p h, a.place x = some p ∧ a.store.get? p = some h ∧
    (∀ ver ty, st.rootVer x = some ver → st.tyOf ver = some ty → σ.referent ty = none → ∃ w, h = .owned w) ∧
    (through = true → σ.refValid a.history p.root = true ∧ h.counted ∧
      ∃ ver ty rty, st.rootVer x = some ver ∧ st.tyOf ver = some ty ∧ σ.referent ty = some rty ∧
        ReferentThere σ a.store rty h)

/-- Each root the clauses read is live (`RootLive`). A bound variable names
none, and `counter` is the name of the loop's counter, which stands for another
root in each batch (`baseBatchState`, `nextBatchState`). -/
def UsesLive (σ : StateSetting) (st : State σ) (a : ArrivalAt σ) (ss : List Stated) (counter : Option String) : Prop :=
  ∀ s ∈ ss, ∀ u ∈ s.readUses, (∀ b ∈ u.scope, b.var ≠ u.root) → counter ≠ some u.root →
    ∀ x, st.names.lookup u.root = some x → RootLive σ st a x u.selection.isSome

/-- The roots of a loop's endpoints hold values. -/
def EndpointsLive (σ : StateSetting) (st : State σ) (a : ArrivalAt σ) (h : HeaderInfo) : Prop :=
  ∀ y ∈ h.endpoints, ∀ x, st.names.lookup y = some x → RootLive σ st a x false

/-- The roots that the invariants read are live where `InvariantReads` speaks
of them, under its hypotheses.

- `enters`, `goesOn`: at a loop's header, for its invariants and its endpoints,
  in the state of the edge that comes there, and in a further iteration for the
  root that holds the counter's next value.
- `invariants`: at an invariant statement. One that ends a block is passed after
  the blocks within have ended and before its own does, so a reference to a
  binding of an inner block is not valid there. -/
structure InvariantRoots (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop where
  enters : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ q p acts h st (a a' : ArrivalAt (R.setting src)) inputs out,
    SymCode.into (R.symbolic src) q = .header p acts h → R.stateAt src p = some st →
    ActsTaken (R.setting src) st acts a a' inputs out →
    R.OnTheWay src m prior s f p a inputs q a' (FromHeader (st.applyAll acts) (st.applyAll acts) h a' out) →
    UsesLive (R.setting src) (st.applyAll acts) a' h.stated (h.counted.map (·.name)) ∧
      EndpointsLive (R.setting src) (st.applyAll acts) a' h
  goesOn : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ q p e acts eacts h st est (a a' : ArrivalAt (R.setting src)) inputs out,
    SymCode.into (R.symbolic src) q = .header e eacts h → (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q →
    R.stateAt src e = some est → R.stateAt src p = some st →
    ActsTaken (R.setting src) st acts a a' inputs out →
    R.OnTheWay src m prior s f p a inputs q a' (FromHeader (est.applyAll eacts) (st.applyAll acts) h a' out) →
    UsesLive (R.setting src) (st.applyAll acts) a' h.stated (h.counted.map (·.name)) ∧
      EndpointsLive (R.setting src) (st.applyAll acts) a' h ∧
      ∀ b ∈ h.counted, RootLive (R.setting src) (st.applyAll acts) a' b.next false
  invariants : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ q p acts (inv : LocalInvariant) site st (a a' : ArrivalAt (R.setting src)) inputs out,
    SymCode.into (R.symbolic src) q = .invariant p acts inv site → R.stateAt src p = some st →
    ActsTaken (R.setting src) st acts a a' inputs out →
    R.OnTheWay src m prior s f p a inputs q a' (FromInput (st.applyAll acts) a' out) →
    UsesLive (R.setting src) (st.applyAll acts) a' [.rel inv.rel] none

/-- Acceptance judged each read of an invariant at the node the body lists it
at (`clauseRejections`, `InvariantReadsListed`), and the judgment's answers are
true of the machine there (`OwnershipPremises.holds`). That what a reference
refers to is of the type the state gives it is `ReferentsTyped`'s: chapter 7
has types of its own for the bindings of a body. Of a read judged after a call,
that it stands when the callee has returned is `CallsKeepReads`. -/
def InvariantRootsLive : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → OthersAndAtomic → RowTakesActs →
    EveryDescribed KeepsWays → ReferencesSelect → ReferentsTyped → CallsKeepReads →
    EveryDescribed fun R src _ _ m prior => InvariantRoots R src m prior

/-! ## The reads of the invariants -/

/-- Where the roots an invariant reads are live, and each reference among them
has the one target it selects, what the invariant reads is there. A loop's
summaries give the targets of the references its body rebinds
(`JoinsAndHeaders`). -/
def InvariantsReadThere : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → OthersAndAtomic → RowTakesActs → JoinsAndHeaders →
    EveryDescribed KeepsWays → ReferencesSelect → ReferentsTyped → CallsKeepReads → InvariantRootsLive →
      EveryDescribed fun R src _ _ m prior => InvariantReads R src m prior

/-! ## The reads of a return -/

/-- What the clauses of the return of a function of the source read is there: a
callee ends none of the references
it was passed that a postcondition reads, since EFF-5 holds what the other
arguments write apart from it. -/
def ReturnsReadThere : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → OthersAndAtomic → RowTakesActs →
    EveryDescribed fun R src _ _ m prior => ReturnReadsOf R src (fun callee => R.declaration src callee = none) m prior

end Kernel
