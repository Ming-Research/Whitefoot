import Whitefoot.DescribeStatements

/-!
# The parts of `JoinsAndHeaders` (part L8)

What the joins and the loops' headers on a way take (`JoinsTake`) has two parts,
and the first takes a third statement.

- `HeadersLedAlike` (#2191): a path a header saves below a parameter's referent
  leads to one place in the header's version and in the store.
- `JoinsAndEntries` (#2020): what the machine's record keeps of the joins, what
  holds on entering a loop, and that the header's summaries describe what each
  rebound reference holds, on entering the loop and in a further iteration.
- `LoopsGoOn` (#2183): what a further iteration keeps of the one before it.

`DescribeProof/Headers/Whole.lean` proves that they give `JoinsAndHeaders`.
`LoopsGoOn` takes `HeaderPartsFollow` (#2128), which the first part has no use
for.
-/

namespace Kernel

/-- Below a parameter's referent, the path of each target a header's holder
selects at an arrival leads to one place in the header's version of the referent
and in the store (`leadsAlike`). Of a saved path that keeps no more than a prefix
nothing is asked: the holder's own value says where it leads (`RefTarget.given`).
`entering` is the state on entering the loop, `input` the one the arrival comes
from. -/
def HeaderLed (σ : StateSetting) (entering input : State σ) (h : HeaderInfo) (v : SValuation) (a : ArrivalAt σ) :
    Prop :=
  let w := h.atArrival entering input a v (h.indexValues input v)
  ∀ r ls, (r, ls) ∈ h.summaries → ∀ l ∈ ls, l.plain = true →
    (h.target (headerBases entering h) r l).selected w (evalAll σ w (headerSummaries entering h)) = true →
    leadsAlike σ (headerSummaries entering h) w a l.root (h.target (headerBases entering h) r l).path = true

/-- At each arrival at a loop's header, on entering it and for a further
iteration. The state's agreement with the store does not say it: it is of what
the contract names of a referent (`formalAgreement`), and a contract that bounds
a subscript only by a requirement can leave the length out. -/
structure HeadersLed (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop where
  enters : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ q p acts h st (a a' : ArrivalAt (R.setting src)) inputs out,
    SymCode.into (R.symbolic src) q = .header p acts h → R.stateAt src p = some st →
    ActsTaken (R.setting src) st acts a a' inputs out →
    R.OnTheWay src m prior s f p a inputs q a' (FromHeader (st.applyAll acts) (st.applyAll acts) h a' out) →
    ∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) a' v →
      HeaderLed (R.setting src) (st.applyAll acts) (st.applyAll acts) h v a'
  goesOn : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ q p e acts eacts h st est (a a' : ArrivalAt (R.setting src)) inputs out,
    SymCode.into (R.symbolic src) q = .header e eacts h → (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q →
    R.stateAt src e = some est → R.stateAt src p = some st →
    ActsTaken (R.setting src) st acts a a' inputs out →
    R.OnTheWay src m prior s f p a inputs q a' (FromHeader (est.applyAll eacts) (st.applyAll acts) h a' out) →
    ∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) a' v →
      HeaderLed (R.setting src) (est.applyAll eacts) (st.applyAll acts) h v a'

/-- #2191. A header makes the versions itself, so what is led alike in the state
an edge leads from does not give it. -/
def HeadersLedAlike : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays → ReferencesSelect →
    EveryDescribed fun R src _ m prior => HeadersLed R src m prior

/-- What the joins and the entered headers on a way take. `took`, `enters` and
`apart` are the fields of `JoinsTake`; `describes` is what its `goesOn` says of
the summaries, which the same facts give in a further iteration as on entering
the loop: a selected target of the incoming state leads to the place the
reference holds, and the header has a location for it. There the header's
versions follow the store by what `LoopsGoOn` says of the iteration before. -/
structure JoinsEnter (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop where
  took : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f → ∀ start, R.StartsFrom src prior s f start →
    ∀ a0 from0 last to_, R.Traced src s f.readAct (m :: prior) start a0 from0 →
    a0.took = R.tookBefore src prior s f.readAct →
    R.StepWay src (fun _ _ => True) start a0 from0 (SPt.of f.point) last to_ → R.Run src (SPt.of f.point) last to_ →
    Settles (R.symbolic src) (R.derives src) (SPt.of f.point) to_ last (R.reading src m prior s f) →
    (R.reading src m prior s f).took = last.took
  enters : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ q p acts h st (a a' : ArrivalAt (R.setting src)) inputs out,
    SymCode.into (R.symbolic src) q = .header p acts h → R.stateAt src p = some st →
    ActsTaken (R.setting src) st acts a a' inputs out →
    R.OnTheWay src m prior s f p a inputs q a' (FromHeader (st.applyAll acts) (st.applyAll acts) h a' out) →
    BinderHolds (R.setting src) h (st.applyAll acts) a' false ∧
      (∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) a' v →
        SummaryInputs (R.setting src) (st.applyAll acts) (st.applyAll acts) h v a') ∧
      (headerValues (R.setting src) (R.derives src) (st.applyAll acts) h).bindingsApart
        (h.stated.flatMap Stated.names).eraseDups = true
  describes : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ q p e acts eacts h st est (a a' : ArrivalAt (R.setting src)) inputs out,
    SymCode.into (R.symbolic src) q = .header e eacts h → (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q →
    R.stateAt src e = some est → R.stateAt src p = some st →
    ActsTaken (R.setting src) st acts a a' inputs out →
    R.OnTheWay src m prior s f p a inputs q a' (FromHeader (est.applyAll eacts) (st.applyAll acts) h a' out) →
    ∀ previous earlier, R.Run src q previous earlier →
    UnwrittenKept (R.setting src) (est.applyAll eacts) h previous a' →
    ∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) a' v →
      (∀ u, earlier u →
        CoversUnder (R.setting src) (header (R.setting src) (R.derives src) (est.applyAll eacts) h) previous u →
        KeepsInputs (est.applyAll eacts) u v) →
      SummaryInputs (R.setting src) (est.applyAll eacts) (st.applyAll acts) h v a'
  apart : ∀ q p acts (inv : LocalInvariant) site st,
    SymCode.into (R.symbolic src) q = .invariant p acts inv site → R.stateAt src p = some st →
    (st.applyAll acts).bindingsApart (Stated.rel inv.rel).names = true

/-- Joins and entered headers. That a reference's selected target leads to what
the reference holds is `ReferencesSelect`'s, which takes `KeepsWays` of the
runs (#2136). -/
def JoinsAndEntries : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → OthersAndAtomic → RowTakesActs →
    EveryDescribed KeepsWays → ReferencesSelect → HeadersLedAlike →
      EveryDescribed fun R src _ m prior => JoinsEnter R src m prior

/-- What a loop's further iteration keeps of an arrival at its header before
it: every part the loop does not change (`UnwrittenKept`), the counted binder's
sequence, the inputs the joins before the loop took, and the values of what is
outside the loop. -/
def IterationKeeps (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ q p e acts eacts h st est (a a' : ArrivalAt (R.setting src)) inputs out,
    SymCode.into (R.symbolic src) q = .header e eacts h → (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q →
    R.stateAt src e = some est → R.stateAt src p = some st →
    ActsTaken (R.setting src) st acts a a' inputs out →
    R.OnTheWay src m prior s f p a inputs q a' (FromHeader (est.applyAll eacts) (st.applyAll acts) h a' out) →
    ∃ previous earlier, R.Run src q previous earlier ∧
      UnwrittenKept (R.setting src) (est.applyAll eacts) h previous a' ∧
      BinderHolds (R.setting src) h (est.applyAll eacts) a' true ∧
      NextBinder (est.applyAll eacts) h previous a' ∧ TookKept (est.applyAll eacts) previous a' ∧
      ∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) a' v →
        ∀ u, earlier u →
          CoversUnder (R.setting src) (header (R.setting src) (R.derives src) (est.applyAll eacts) h) previous u →
          KeepsInputs (est.applyAll eacts) u v

/-- #2183. It is to be proved along the activation's own steps from the last
arrival at the header (`Runs.lean`): the rows of the loop's body take the acts
of their edges, whose writes the header lists (`HeaderInfo.writes`), so what it
does not list stays. `HeaderPartsFollow` gives this of a referent the loop
writes in part. -/
def LoopsGoOn : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → OthersAndAtomic → RowTakesActs → HeaderPartsFollow →
    EveryDescribed fun R src _ m prior => IterationKeeps R src m prior

end Kernel
