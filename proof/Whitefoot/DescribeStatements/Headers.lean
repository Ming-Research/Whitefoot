module

public import Whitefoot.DescribeStatements.Rows

@[expose] public section


namespace Kernel

variable {R : Reader}

/-! ## Piece 4: joins and headers (#2265, #2198 and #2195) -/

/-- What the joins and the loops' headers on a way take.

- `took`: the machine's record keeps the edge each join took, which the last
  arrival of the step's way gives, where the way starts at the activation's
  last point from what was recorded there and its last arrival is a run's. A
  transfer whose run admits no valuation leaves the next arrival's record free
  (`ActsTaken`); at a run's arrival one is admitted (`RunsCovered`), and
  so at each arrival of the way before it.
- `enters`: on entering a loop its binder holds the lower endpoint, and the
  summaries of the references the loop rebinds describe what each holds.
- `goesOn`: a further iteration comes from an arrival at the header before it,
  and keeps the place of each root, what holds a value (`UnwrittenKept`) and the
  binder's count. Each valuation it admits has, on what is outside the loop, the
  values of one admitted at the arrival before it. -/
structure JoinsTake (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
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
  goesOn : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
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
        SummaryInputs (R.setting src) (est.applyAll eacts) (st.applyAll acts) h v a' ∧
        ∃ u, earlier u ∧
          CoversUnder (R.setting src) (header (R.setting src) (R.derives src) (est.applyAll eacts) h) previous u ∧
          KeepsInputs (est.applyAll eacts) u v
  apart : ∀ q p acts (inv : LocalInvariant) site st,
    SymCode.into (R.symbolic src) q = .invariant p acts inv site → R.stateAt src p = some st →
    (st.applyAll acts).bindingsApart (Stated.rel inv.rel).names = true

/-- Joins and headers, where the code is formed, other sources keep what a
state reads and the rows of a loop's body take the acts of their edges. -/
def JoinsAndHeaders : Prop :=
  RunsCovered → AcceptedCodeFormed → SourceRootsTyped → OthersAndAtomic → RowTakesActs →
    EveryDescribed fun R src _ _ m prior => JoinsTake R src m prior

/-- Each edge on the way to an arrival of the newest machine, from a walk that
ends where it begins, reaches an arrival that the state there covers
(`Reader.Seen`). The transfers alone take the edge (the run that keeps
nothing). `EdgeFacts.seenOn` proves it from what the single edges give. -/
def EdgesSeen (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ (s : StrandId) (f : Frame SourcePt), Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ (p q : SPt) (a b : ArrivalAt (R.setting src)) (before after : SValuation → Prop),
      R.Walked src s f.readAct (m :: prior) p a before → SymStep (R.symbolic src) (R.derives src) p a before q b after →
      R.OnTheWay src m prior s f p a before q b after →
      SymRun (R.setting src) (R.symbolic src) (R.derives src) (fun _ _ _ => True) q b after → R.Seen src q b after

/-! ## What a loop leaves of a referent it writes in part (#2128) -/

/-- What a loop's header lists of the writes to a reference parameter's
referent is every place at which its next-header input's version of the
referent can differ from the version on entering the loop.

Where the loop writes a part of the referent of `r` and never all of it, the
header's version is the entering one with what the store holds at the listed
places (`headerOverlay`). At an arrival over a back edge whose input's versions
follow the store, the header's version of such a referent follows it too. At
the other places the entering version holds what the input's does, by
`backedge_differs` and the check of listed writes in `HeaderInfo.keptByNexts`
on the accepted symbolic code.

`T` is the header's state, `v` a valuation of the input and `w` one of the
header, as `FromHeader` relates them. -/
def HeaderPartsFollow : Prop :=
  AcceptedCodeFormed → ∀ (R : Reader) (src : SourceProgram), R.Accepts src → R.Reads src →
    StateLaws (R.setting src) →
    ∀ q e p eacts acts h est st T, SymCode.into (R.symbolic src) q = .header e eacts h →
      (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q →
      R.stateAt src e = some est → R.stateAt src p = some st → R.stateAt src q = some T →
    ∀ r d ver, (est.applyAll eacts).formal? r = some d → r ∈ h.overlayRoots →
      (∀ c ∈ h.writes, c.1 = r → c.2.whole = false) → (r, ver) ∈ T.roots →
    ∀ (a : ArrivalAt (R.setting src)) v w, CoversUnder (R.setting src) (st.applyAll acts) a v →
      versionsFollow (R.setting src) (st.applyAll acts) v a = true →
      KeepsInputs (est.applyAll eacts) v w → w.own (h.name ++ " " ++ r) = rootContent (est.applyAll eacts) a r →
      CoversUnder (R.setting src) T a w →
      let memo := evalAll (R.setting src) w T
      rootFollows (R.setting src) T a memo (capturesOf T memo) r ver = true

end Kernel
