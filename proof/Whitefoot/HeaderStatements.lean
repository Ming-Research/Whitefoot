import Whitefoot.DescribeStatements

/-!
# The parts of `JoinsAndHeaders` (part L8)

What the joins and the loops' headers on a way take (`JoinsTake`) has two parts,
and the first takes two statements more.

- `HeadersLedAlike` (#2198): below a parameter's referent, a header's own
  target gives its holder the reference the holder has.
- `SavedPlacesNamed` (#2195): each place a header's reference holds, where the
  header knows it by the reference alone, is one its location names.
- `JoinsAndEntries` (#2020): what the machine's record keeps of the joins, what
  holds on entering a loop, and that the header's summaries describe what each
  rebound reference holds, on entering the loop and in a further iteration.
- `LoopsGoOn` (#2265): what a further iteration keeps of the one before it.

`DescribeProof/Headers/Whole.lean` proves that they give `JoinsAndHeaders`.
`LoopsGoOn` takes `HeaderPartsFollow` (#2128), which the first part has no use
for.
-/

namespace Kernel

/-- Below a parameter's referent, the target a header's holder selects at an
arrival gives the reference the holder has there (`RefTarget.given`): its path
leads to one place in the header's version of the referent and in the store
(`leadsAlike`), the version has a value there, and of a range parameter the
reference has the selectors of what the parameter captured. Of a saved path that
keeps no more than a prefix nothing is asked: the holder's own value says where
it leads. `entering` is the state on entering the loop, `input` the one the
arrival comes from. -/
def HeaderLed (σ : StateSetting) (entering input : State σ) (h : HeaderInfo) (v : SValuation) (a : ArrivalAt σ) :
    Prop :=
  let w := h.atArrival entering input a v (h.indexValues input v)
  let S := headerSummaries entering h
  let memo := evalAll σ w S
  ∀ r ls, (r, ls) ∈ h.summaries → ∀ l ∈ ls, l.plain = true → (S.formal? l.root).isSome = true →
    let t := h.target (headerBases entering h) r l
    t.selected w memo = true → ∀ g, (a.place r).bind a.store.get? = some g →
      t.given σ w memo S.tyOf (h.summaryName r) = some g

/-- Each place of the reference a header's holder has at an arrival, where the
location chosen keeps no more than the reference (`Capture.saved`), is one the
location names in the header's version of its root (`RefTarget.placed`). The
target the reference has in the incoming state does not say it: where the
reference was taken of a run, or of what another reference names, that target's
path ends there, and the steps below it are those of the references on the way. -/
def HeaderPlaced (σ : StateSetting) (entering input : State σ) (h : HeaderInfo) (v : SValuation)
    (a : ArrivalAt σ) : Prop :=
  let w := h.atArrival entering input a v (h.indexValues input v)
  let S := headerSummaries entering h
  let memo := evalAll σ w S
  ∀ r ls, (r, ls) ∈ h.summaries → ∀ l ∈ ls, l.plain = false →
    let t := h.target (headerBases entering h) r l
    t.selected w memo = true → ∀ g, (a.place r).bind a.store.get? = some g → ∀ q ∈ heldPlaces g,
      t.placed σ l (w.place t.root) (t.projection.bind (contentIn memo)) (S.tyOf t.ver) (contentValue memo t.ver)
        (match g with
          | .range .. => ((t.choice.bind S.tyOf).bind σ.referent).bind σ.element
          | _ => (t.choice.bind S.tyOf).bind σ.referent) q = true

/-- The judgment on entry and the judgment at each further
iteration. The latter can refer to the preceding visit to this header. -/
structure HeaderVisits (R : Reader) (src : SourceProgram)
    (P : State (R.setting src) → State (R.setting src) → HeaderInfo → SValuation → ArrivalAt (R.setting src) → Prop)
    (Q : SPt → State (R.setting src) → State (R.setting src) → HeaderInfo → SValuation → ArrivalAt (R.setting src) → Prop)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop where
  enters : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ q p acts h st (a a' : ArrivalAt (R.setting src)) inputs out,
    SymCode.into (R.symbolic src) q = .header p acts h → R.stateAt src p = some st →
    ActsTaken (R.setting src) st acts a a' inputs out →
    R.OnTheWay src m prior s f p a inputs q a' (FromHeader (st.applyAll acts) (st.applyAll acts) h a' out) →
    ∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) a' v →
      P (st.applyAll acts) (st.applyAll acts) h v a'
  goesOn : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ q p e acts eacts h st est (a a' : ArrivalAt (R.setting src)) inputs out,
    SymCode.into (R.symbolic src) q = .header e eacts h → (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q →
    R.stateAt src e = some est → R.stateAt src p = some st →
    ActsTaken (R.setting src) st acts a a' inputs out →
    R.OnTheWay src m prior s f p a inputs q a' (FromHeader (est.applyAll eacts) (st.applyAll acts) h a' out) →
    ∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) a' v →
      Q q (est.applyAll eacts) (st.applyAll acts) h v a'

/-- The same requirement on both edges. -/
abbrev AtHeaders (R : Reader) (src : SourceProgram)
    (P : State (R.setting src) → State (R.setting src) → HeaderInfo → SValuation → ArrivalAt (R.setting src) → Prop)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  HeaderVisits R src P (fun _ => P) m prior

/-- The counter is a root on entry but is outside the comparison of
listed writes. Use the preceding visit and the preservation conditions
of `JoinsEnter.describes` to compare with the entering version. -/
def FurtherPlaced (R : Reader) (src : SourceProgram) (q : SPt)
    (E I : State (R.setting src)) (h : HeaderInfo) (v : SValuation) (a : ArrivalAt (R.setting src)) : Prop :=
  ∀ previous earlier, R.Run src q previous earlier →
    UnwrittenKept (R.setting src) E h previous a →
    (∃ u, earlier u ∧ CoversUnder (R.setting src) (header (R.setting src) (R.derives src) E h) previous u ∧
      KeepsInputs E u v) →
    HeaderPlaced (R.setting src) E I h v a

/-- #2198. A header makes the versions itself, so what is led alike in the state
an edge leads from does not give it. The state's agreement with the store does
not either: it is of what the contract names of a referent (`formalAgreement`),
and a contract that bounds a subscript only by a requirement can leave the length
out. -/
def HeadersLedAlike : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays → ReferencesSelect →
    EveryDescribed fun R src _ _ m prior => AtHeaders R src (HeaderLed (R.setting src)) m prior

/-- #2195. A header's formation asks that its locations take in those of each incoming
reference (`HeaderInfo.describesInput`), which follow what it was taken of
(`State.allLocations`). The places must be named in the header version,
including below a parameter where that version may differ from the store.
`HeadersLedAlike` concerns only plain locations.
`DescribeProof/SavedPlaces/Whole.lean` proves it of a program with
`Reader.NoLengthReferences`, and #2268 is to take that premise away. -/
def SavedPlacesNamed : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays → ReferencesSelect →
    EveryDescribed fun R src _ _ m prior => HeaderVisits R src (HeaderPlaced (R.setting src)) (FurtherPlaced R src) m prior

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
      (∃ u, earlier u ∧
        CoversUnder (R.setting src) (header (R.setting src) (R.derives src) (est.applyAll eacts) h) previous u ∧
        KeepsInputs (est.applyAll eacts) u v) →
      SummaryInputs (R.setting src) (est.applyAll eacts) (st.applyAll acts) h v a'
  apart : ∀ q p acts (inv : LocalInvariant) site st,
    SymCode.into (R.symbolic src) q = .invariant p acts inv site → R.stateAt src p = some st →
    (st.applyAll acts).bindingsApart (Stated.rel inv.rel).names = true

/-- Joins and entered headers. That a reference's selected target leads to what
the reference holds is `ReferencesSelect`'s, which takes `KeepsWays` of the
runs (#2136), and that a value is there is `ReferentsTyped`'s. -/
def JoinsAndEntries : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → OthersAndAtomic → RowTakesActs →
    EveryDescribed KeepsWays → ReferencesSelect → ReferentsTyped → HeadersLedAlike → SavedPlacesNamed →
      EveryDescribed fun R src _ _ m prior => JoinsEnter R src m prior

/-- What a loop's further iteration keeps of the last arrival at its header
before it. There is a stretch of the run since such an arrival, and what is
kept holds of every one (`Reader.Since`): each part the loop does not change
(`UnwrittenKept`), the counted binder's sequence and the inputs the joins before
the loop took. Each valuation admitted now has, on what is outside the loop, the
values of some valuation admitted at that arrival. It need not have those of
every one: no value of the execution settles what an arm it did not take left
to the state (`Fixtures/IterationInputs.lean`). -/
def IterationKeeps (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ q p e acts eacts h st est (a a' : ArrivalAt (R.setting src)) inputs out,
    SymCode.into (R.symbolic src) q = .header e eacts h → (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q →
    R.stateAt src e = some est → R.stateAt src p = some st →
    ActsTaken (R.setting src) st acts a a' inputs out →
    R.OnTheWay src m prior s f p a inputs q a' (FromHeader (est.applyAll eacts) (st.applyAll acts) h a' out) →
    (∃ visited previous earlier, R.Since src s f.readAct (· ≠ q) q visited previous earlier (m :: prior) p a inputs) ∧
      ∀ visited previous earlier, R.Since src s f.readAct (· ≠ q) q visited previous earlier (m :: prior) p a inputs →
        UnwrittenKept (R.setting src) (est.applyAll eacts) h previous a' ∧
        BinderHolds (R.setting src) h (est.applyAll eacts) a' true ∧
        NextBinder (est.applyAll eacts) h previous a' ∧ TookKept (est.applyAll eacts) previous a' ∧
        ∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) a' v →
          ∃ u, earlier u ∧
            CoversUnder (R.setting src) (header (R.setting src) (R.derives src) (est.applyAll eacts) h) previous u ∧
            KeepsInputs (est.applyAll eacts) u v

/-- #2265. #2183 proved its parts along the stretch since the last arrival at the
header (`Reader.Since`), but for the contents in `UnwrittenKept` and for `NextBinder`
(`DescribeProof/Headers/Back.lean`, `Records.lean` and `Further.lean`). Of a root
the loop keeps in part, `HeaderPartsFollow` compares the versions, which gives the
contents where the store has a value at both arrivals. That it still has one is to
be carried along the stretch. -/
def LoopsGoOn : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → OthersAndAtomic → RowTakesActs → HeaderPartsFollow →
    EveryDescribed fun R src _ _ m prior => IterationKeeps R src m prior

end Kernel
