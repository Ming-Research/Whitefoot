module

public import Whitefoot.DescribeProof.Expressions.Values
public import Whitefoot.DescribeProof.CallerRecords
public import Whitefoot.OwnProofs.ExitHistory
public import Whitefoot.OwnProofs.ExitHoldBase
public import Whitefoot.DescribeProof.Expressions.Borrows

/-!
# Applying the common expression proof to a statement (#2182)

The row and its edge can be at different stores when a binding is about
to end. Use the weak comparison of values there. A walk of the arrival
has just one end, so the target of a successful direct borrow need only
be supplied at that end.
-/

@[expose] public section


namespace Kernel.DescribeProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}

/-- The evidence used by all three walkers at a reading of a described point. -/
theorem at_reading (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (typed : SourceRootsTyped)
    (ways : EveryDescribed KeepsWays) (selects : ReferencesSelect) (refs : ReferentsTyped)
    (known : ReferentsKnown) (led : ReferentsLedAlike) (keys : EveryDescribed KeepsRootKeys)
    (others : OthersAndAtomic)
    (h : DescribePremises w permits src env start received) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    {Q : Type} {E : Prop} (K : Walking (R.setting src) Q f.readAct E) {fn : SourceFn}
    (fn_ : (R.source src).fn? f.point.fn = some fn)
    {tree : Tree} {rd : ActReads (R.setting src)} {fuel : Nat} {q : SPos} {written : Tree → Tree}
    (reads : (tree, rd, fuel, q, written) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (active : EvaluatingFrame m s f)
    (edge : ∀ {acts st a held}, K.Edge acts st a held → EdgeOf R src m prior s f acts st a held)
    (valid : ∀ {row acc st a}, K.Stands row acc st a → ∃ recorded, ValidWith m s f.readAct recorded st a)
    (sets : ¬ E → ∀ {acc st a}, ¬ K.Stands (.outside "the selecting key set is malformed") acc st a) :
    OperandPremises env start received m prior s f K fn rd q written where
  premises := ⟨w, permits, h.static⟩
  so := so
  covered := covered
  formed := formed
  typed := typed
  others := others
  ways := ways R w permits src env start received h free m prior so
  selects := selects covered formed ways R w permits src env start received h free m prior so
  referents := refs covered formed typed ways selects R w permits src env start received h free m prior so
  led := led covered formed typed ways selects refs known R w permits src env start received h free m prior so
  keys := keys R w permits src env start received h free m prior so
  fn_ := fn_
  reads := ⟨tree, fuel, reads⟩
  active := active
  inRow := by
    intro acts st a held row acc atEdge stands
    obtain ⟨recorded, ok⟩ := valid stands
    exact ⟨recorded, (edge atEdge).on, ok, (edge atEdge).placed⟩
  edge := fun atEdge => (edge atEdge).on
  sets := sets

/-- Only the expression that exchanges two places writes after its operands.
The two writes are a property of the actual row. -/
def RowExchanges (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f strand, Ready m s f → m.strand? s = some strand → strand.reach.redirect = [] →
    ∀ fn, (R.source src).fn? f.point.fn = some fn → ∀ tree rd fuel q written,
      (tree, rd, fuel, q, written) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point →
    ∀ e, (q, written e) ∈ typedExprs fn → ∀ ck, e.kids = [.node "call" ck] →
      resolveCall (R.params src) (R.source src) (.node "call" ck) = .exchange →
    ∀ name acts x,
      exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel name e = some (acts, x) →
    ∀ st a held acc, InRow R src m prior s f acc acts st a held → ∀ k,
      RowAt R src m s f strand False (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e k) acc st a →
      WritesTake R src env start m prior →
      ∃ fin, Walks (Q := SourcePt) strand.reach a.store
          (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e) fin ∧
        WalkTaken st acts a held (fun events a1 => ValidOn m s f.readAct acc events st a (st.applyAll acts) a1)
          (fun _ v h => StandsFor rd (st.applyAll acts) e x v h) [] fin

/-- The exchange case used by the expression induction, which already
has the origin of the expression in the executing row. -/
def RowExchangesAtOrigin (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f strand, Ready m s f → m.strand? s = some strand → strand.reach.redirect = [] →
    ∀ fn, (R.source src).fn? f.point.fn = some fn → ∀ tree rd fuel q written,
      (tree, rd, fuel, q, written) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point →
    ∀ e, (q, written e) ∈ typedExprs fn → RowOrigin R src f fn rd q written e → ∀ ck, e.kids = [.node "call" ck] →
      resolveCall (R.params src) (R.source src) (.node "call" ck) = .exchange →
    ∀ name acts x,
      exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel name e = some (acts, x) →
    ∀ st a held acc, InRow R src m prior s f acc acts st a held → ∀ k,
      RowAt R src m s f strand False (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e k) acc st a →
      WritesTake R src env start m prior →
      ∃ fin, Walks (Q := SourcePt) strand.reach a.store
          (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e) fin ∧
        WalkTaken st acts a held (fun events a1 => ValidOn m s f.readAct acc events st a (st.applyAll acts) a1)
          (fun _ v h => StandsFor rd (st.applyAll acts) e x v h) [] fin

theorem rowExchanges_at_origin (allRows : EveryDescribed RowExchanges) :
    EveryDescribed RowExchangesAtOrigin := by
  intro R w permits src env start received h free m prior so s f strand ready found plain fn lookup
    tree rd fuel q written reads e inside _
  exact allRows R w permits src env start received h free m prior so s f strand ready found plain fn lookup
    tree rd fuel q written reads e inside

theorem values_of_exchange (places : PlacesStep) (forms : ReferencesForm) (entries : EntriesForm)
    (selections : SelectionForm) (whole : SelectingSetsWhole)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (typed : SourceRootsTyped)
    (ways : EveryDescribed KeepsWays) (selects : ReferencesSelect) (refs : ReferentsTyped)
    (known : ReferentsKnown) (led : ReferentsLedAlike) (keys : EveryDescribed KeepsRootKeys)
    (writes : EveryDescribed WritesTake)
    (others : OthersAndAtomic) (exchange : EveryDescribed RowExchangesAtOrigin) : EveryDescribed ValuesTake := by
  intro R w permits src env start received h free m prior so s f strand ready found fn fn_ tree rd fuel q written
    reads e inside origin name acts x gives st a held acc row
  refine ⟨row.1.typed h.accepts h.reads h.laws fn_ reads inside gives, ?_⟩
  rintro ⟨k, u, prefix_, kept⟩ fin walk target
  have runs := h.runsAt free (newest_reached so.execution)
  obtain ⟨good, run⟩ := row_runs runs ready found
  have plain := Hold.reach_redirect_nil strand (exitStackOrigins _ _ _ _ _ _ _ good run.2.1 found).1
  have takes := writes R w permits src env start received h free m prior so
  let K := rowWalking runs (h.tries free) ready found plain takes False
  have given := at_reading (s := s) (f := f) covered formed typed ways selects refs known led keys others h free so
    K fn_ reads (.inl ready) (fun edge => edge) (fun stands => ⟨_, RowAt.valid stands⟩)
    (fun _ {_ _ _} stands => by
      obtain ⟨u, path, _⟩ := RowAt.stands stands
      exact whole R w permits src env start received h free m prior so s f strand ready found u _ path)
  have stands : RowAt R src m s f strand False
      (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e k) acc st a :=
    ⟨⟨u, prefix_, kept, False.elim⟩, row.2.1⟩
  have edge : EdgeOf R src m prior s f (acts ++ []) st a held := by
    rw [List.append_nil]
    exact ⟨row.1, row.2.2⟩
  have present : BorrowPresent K e (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e) a.store :=
    fun borrow t es p ks other => target borrow t es p ks (Walks.unique walk other)
  obtain ⟨_, actual, taken⟩ := expression_taken (k := k) (fuel := fuel) (later := []) given
    (fun n => (operands_taken places forms entries selections given n).2) inside origin gives edge (given.namesPlaced row) stands present
    (fun ck kids swaps => exchange R w permits src env start received h free m prior so s f strand ready found
      plain fn fn_ tree rd fuel q written reads e inside origin ck kids swaps name acts x gives st a held acc row k stands takes)
  rw [Walks.unique walk actual]
  exact taken

end Kernel.DescribeProof
