import Whitefoot.DescribeStatements.References

/-!
`ClauseReadStatements.lean` divides the availability of reads at entries, returns, headers and invariants.
-/

namespace Kernel

variable {R : Reader}

/-- At an activation's entry what the clauses its entry state adds read is
available (`ReadUse.available`). -/
structure EntryReads (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop where
  entry : ∀ act p sig (a : ArrivalAt (R.setting src)), SymCode.into (R.symbolic src) p = .entry sig →
    R.AtMachine src (m :: prior) act a → sig.formed = true → a.entry = a.store →
    EntryMeets (R.setting src) sig a →
    ConstantsInStore (R.setting src).toRelSetting (entryFrame (R.setting src) sig a) →
    ∀ u ∈ entryUses (R.setting src) sig, u.available (R.setting src) (entryFrame (R.setting src) sig a)

/-- A clause that a call's continuation adds reads through the reference the
parameter named `x` holds, at the return or as it was at the call. -/
def CallInfo.readsThrough {σ : StateSetting} (info : CallInfo σ) (x : String) : Prop :=
  ∃ s tag, (s, tag) ∈ info.returnClauses ∧ ∃ u ∈ s.readUses, u.root = x ∧ u.selection.isSome = true

/-- At a call's return what the clauses its continuation adds read is
available, in the store of the machine in which the call ended (`CallEnds`) and
the history of the one it goes on from (`Control.goesOnFrom`): the same but at
a join, where no clause reads through a reference. At another machine the
reference a clause reads through may be no longer valid, or not yet made. The
two stores are compared only where a clause reads through a parameter's
reference (`CallInfo.readsThrough`): another reference can lead to the target
of an in-place update, which is empty until the return writes the result there
[OP-12]. The values the call was given are those the row gave it
(`ArgumentsGiven`), where the row evaluated them: a join of a started call
does not. It is of the calls whose callee `of` holds of: those of the source's
functions are #2030's, and those of library and host functions #2176's. -/
structure ReturnReadsOf (R : Reader) (src : SourceProgram) (of : String → Prop) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop where
  returns : ∀ s act made earlier g strand store events c,
    CallRow R src prior s act made earlier g strand store events c →
    ∀ q before after (info : CallInfo (R.setting src)) st (a1 a2 : ArrivalAt (R.setting src))
    inputs args params result v,
    SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after →
    R.stateAt src (SPt.of g.point) = some st →
    R.Traced src s act (m :: prior) (SPt.of g.point) (R.reading src made earlier s g) inputs →
    of info.callee →
    ActsTaken (R.setting src) st before (R.reading src made earlier s g) a1 inputs args →
    ((∀ dest next, c ≠ .joinOne dest next) →
      ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events c a1 args) →
    args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
    ReturnArgs (R.setting src) (st.applyAll before) info v params → ResultEntry (R.setting src) info result →
    ConstantsKept (R.setting src).toRelSetting a1.store a2.store →
    (∃ atEnd, CallEnds R src (m :: prior) s made earlier g store events params atEnd c ∧
      a2.history = R.history src (c.goesOnFrom made atEnd).trace ∧
      ∀ e ∈ params, info.readsThrough e.name → ∀ p ∈ heldPlaces e.held, a2.store.get? p = atEnd.store.get? p) →
    PostconditionsAtReturn (R.setting src) info
      (returnFrame (R.setting src) params result a1.store a2.store a2.history) →
    ∀ s tag, (s, tag) ∈ info.returnClauses → ∀ u ∈ s.readUses,
      u.available (R.setting src) (returnFrame (R.setting src) params result a1.store a2.store a2.history)

/-- `ReturnReadsOf` every call. -/
abbrev ReturnReads (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ReturnReadsOf R src (fun _ => True) m prior

/-- What the invariants read is there (`ReadsAvailable`, `ReadsHeld`).

- `enters`, `goesOn`: at a loop's header, on entering it and for a further
  iteration, for its endpoints and its invariants. Each reference the
  invariants read through also points where the state each batch is derived in
  records (`ReadSources`).
- `invariants`: at an invariant statement, for its relation. -/
structure InvariantReads (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop where
  enters : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ q p acts h st (a a' : ArrivalAt (R.setting src)) inputs out,
    SymCode.into (R.symbolic src) q = .header p acts h → R.stateAt src p = some st →
    ActsTaken (R.setting src) st acts a a' inputs out →
    R.OnTheWay src m prior s f p a inputs q a' (FromHeader (st.applyAll acts) (st.applyAll acts) h a' out) →
    ReadsAvailable (R.setting src) (headerValues (R.setting src) (R.derives src) (st.applyAll acts) h) a' h.stated
        (FromHeader (st.applyAll acts) (st.applyAll acts) h a' out) ∧
      ReadsHeld (R.setting src) (st.applyAll acts) a' ((st.applyAll acts).valueReads h.endpoints) ∧
      ReadsHeld (R.setting src) (baseBatchState (st.applyAll acts) h) a'
        ((baseBatchState (st.applyAll acts) h).readsFor h.stated) ∧
      ∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) a' v →
        ReadSources (R.setting src) (baseBatchState (st.applyAll acts) h) v a' (h.stated.flatMap Stated.readUses)
  goesOn : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ q p e acts eacts h st est (a a' : ArrivalAt (R.setting src)) inputs out,
    SymCode.into (R.symbolic src) q = .header e eacts h → (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q →
    R.stateAt src e = some est → R.stateAt src p = some st →
    ActsTaken (R.setting src) st acts a a' inputs out →
    R.OnTheWay src m prior s f p a inputs q a' (FromHeader (est.applyAll eacts) (st.applyAll acts) h a' out) →
    ReadsAvailable (R.setting src) (headerValues (R.setting src) (R.derives src) (est.applyAll eacts) h) a' h.stated
        (FromHeader (est.applyAll eacts) (st.applyAll acts) h a' out) ∧
      ReadsHeld (R.setting src) (nextBatchState (st.applyAll acts) h) a'
        ((nextBatchState (st.applyAll acts) h).readsFor h.stated ++
          (nextBatchState (st.applyAll acts) h).valueReads h.endpoints) ∧
      ∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) a' v →
        ReadSources (R.setting src) (nextBatchState (st.applyAll acts) h) v a' (h.stated.flatMap Stated.readUses)
  invariants : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ q p acts (inv : LocalInvariant) site st (a a' : ArrivalAt (R.setting src)) inputs out,
    SymCode.into (R.symbolic src) q = .invariant p acts inv site → R.stateAt src p = some st →
    ActsTaken (R.setting src) st acts a a' inputs out →
    R.OnTheWay src m prior s f p a inputs q a' (FromInput (st.applyAll acts) a' out) →
    ReadsAvailable (R.setting src) (st.applyAll acts) a' [.rel inv.rel] out ∧
      ReadsHeld (R.setting src) (st.applyAll acts) a' ((st.applyAll acts).readsFor [.rel inv.rel])

/-- What the clauses read is there where they are read: those of an entry, of
a return, and of the invariants at a loop's header and at an invariant
statement. `ClauseReadStatements.lean` divides it into parts. -/
structure ReadsThere (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop
    extends EntryReads R src m prior, ReturnReadsOf R src (fun _ => True) m prior, InvariantReads R src m prior

/-- Each clause is read where its state covers the arrival, and what bounds a
subscript in it is a fact of that state (#2001). -/
def ClauseReadsAvailable : Prop :=
  StepStaysCovered → AcceptedCodeFormed → EveryDescribed fun R src _ _ m prior => ReadsThere R src m prior

end Kernel
