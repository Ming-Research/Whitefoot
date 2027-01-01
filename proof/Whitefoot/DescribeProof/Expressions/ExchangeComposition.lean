module

public import Whitefoot.DescribeProof.Expressions.ExchangePoints
public import Whitefoot.DescribeProof.Expressions.Composition
public import Whitefoot.DescribeProof.ReferentVersions.LoopEntries
public import Whitefoot.DescribeProof.ReferentVersions.CallRuns

/-! # The two reads and the two writes from facts at their prefixes [OP-11] -/

@[expose] public section

namespace Kernel.DescribeProof

open HeldReferences ReferentVersions

/-- Occupancy at all writes includes the start of a continuation reached by
a return. This also supplies the earlier visits used by the loop proof. -/
theorem written_of_tables
    (tables : EveryDescribed fun R src _ _ m prior => ActiveCallTables R src (m :: prior)) :
    WrittenReferentsThere := by
  intro covered formed _ ways _ _ R w permits src env start received h free m prior so
  exact filled_with_numbers covered formed ways h free so (tables R w permits src env start received h free m prior so)

theorem loops_of_written (filled : WrittenReferentsThere) : LoopsPassTheirEntry := by
  intro covered formed roots ways selects refs R w permits src env start received h free m prior so
    s id g hg body row
  exact loopsPassWithOccupancy covered formed roots ways selects refs h free so s id g hg body row
    (filled covered formed roots ways selects refs R w permits src env start received h free)

theorem exchange_reads_of_points (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (typed : SourceRootsTyped) (ways : EveryDescribed KeepsWays) (selects : ReferencesSelect)
    (refs : ReferentsTyped) (known : ReferentsKnown)
    (written : WrittenReferentsThere) (uses : ParameterUsesChecked) (points : EveryDescribed ReadPoints) :
    EveryDescribed PlacesRead := by
  intro R w permits src env start received h free m prior so s f ready q name act reading acc rest st a held
    row v hv cv p value found got
  obtain ⟨⟨A,live⟩,types⟩ := points R w permits src env start received h free m prior so
    s f ready q name act reading acc rest st a held row v hv cv
  have params := parametersValid covered typed ways selects refs (loops_of_written written)
    loopHeadersUnderCuts callWritesUnderCuts endedStayEnded written uses
    R w permits src env start received h free m prior so s f ready
  have versions := referentVersionsHeld covered typed ways selects refs (loops_of_written written)
    loopHeadersUnderCuts callWritesUnderCuts endedStayEnded written
    R w permits src env start received h free m prior so
  exact exchange_read_at covered formed typed known h params versions so.execution reading row hv cv live types found got

/-- Only the state before the right operand is needed from the prefix
induction. Its move and the validity after that move are conclusions. -/
def ExchangeBeforePoints (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ u : ExchangeSite R src m prior, u.l.through ≠ none →
    (∃ root ver, Act.write root [] .consumed ver ∈ u.bs) →
    ∀ v, u.mid v → CoversUnder (R.setting src) (u.st.applyAll u.as) u.b v →
      ∃ A, AliveNumbers (u.st.applyAll u.as) v u.b A

theorem exchange_inputs_of_points (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (points : EveryDescribed ExchangeBeforePoints) : EveryDescribed ExchangeInputs := by
  intro R w permits src env start received h free m prior so u indirect consumed
  exact u.cuts covered formed h free so (points R w permits src env start received h free m prior so u indirect consumed)

theorem exchanges_of_prefixes (places : PlacesStep)
    (forms : ReferencesForm) (entries : EntriesForm) (selections : SelectionForm) (whole : SelectingSetsWhole)
    (covered : RunsCovered) (formed : AcceptedCodeFormed) (typed : SourceRootsTyped)
    (ways : EveryDescribed KeepsWays) (selects : ReferencesSelect) (refs : ReferentsTyped)
    (known : ReferentsKnown) (led : ReferentsLedAlike) (keys : EveryDescribed KeepsRootKeys)
    (others : OthersAndAtomic) (written : WrittenPlacesLed)
    (tables : EveryDescribed fun R src _ _ m prior => ActiveCallTables R src (m :: prior))
    (uses : ParameterUsesChecked)
    (sources : ExchangeSourceFacts) : EveryDescribed RowExchanges :=
  by
    have points : EveryDescribed ReadPoints := fun R w permits src env start received h free m prior so =>
      readPoints_of covered formed ways R w permits src env start received h free m prior so
        (tables R w permits src env start received h free m prior so)
    have before : EveryDescribed ExchangeBeforePoints := by
      intro R w permits src env start received h free m prior so u _ _ v hv cv
      exact (u.before_points covered formed ways h free so
        (tables R w permits src env start received h free m prior so) hv cv).1
    exact exchanges_of_found places forms entries selections whole covered formed typed ways selects refs known led
      keys others written (exchange_reads_of_points covered formed typed ways selects refs known
        (written_of_tables tables) uses points) (exchange_inputs_of_points covered formed before)
      (exchange_second_of_sources sources)

theorem values_of_prefixes (places : PlacesStep)
    (forms : ReferencesForm) (entries : EntriesForm) (selections : SelectionForm) (whole : SelectingSetsWhole)
    (covered : RunsCovered) (formed : AcceptedCodeFormed) (typed : SourceRootsTyped)
    (ways : EveryDescribed KeepsWays) (selects : ReferencesSelect) (refs : ReferentsTyped)
    (known : ReferentsKnown) (led : ReferentsLedAlike) (keys : EveryDescribed KeepsRootKeys)
    (writes : EveryDescribed WritesTake) (others : OthersAndAtomic) (written : WrittenPlacesLed)
    (tables : EveryDescribed fun R src _ _ m prior => ActiveCallTables R src (m :: prior))
    (uses : ParameterUsesChecked)
    (sources : ExchangeSourceFacts) : EveryDescribed ValuesTake :=
  values_of_exchange places forms entries selections whole covered formed typed ways selects refs known led keys writes others
    (exchanges_of_prefixes places forms entries selections whole covered formed typed ways selects refs known led
      keys others written tables uses sources)

/-- Discharge the exchange argument of the common expression walk
inside the scope of its ordinary read and write premises. -/
theorem expressions_of_prefixes (places : PlacesStep)
    (forms : ReferencesForm) (entries : EntriesForm) (selections : SelectionForm) (whole : SelectingSetsWhole)
    (borrows : HostArgumentBorrowsPresent) (matchHost : HostReferencesMatch)
    (written : WrittenPlacesLed)
    (tables : EveryDescribed fun R src _ _ m prior => ActiveCallTables R src (m :: prior))
    (uses : ParameterUsesChecked)
    (sources : ExchangeSourceFacts) : ExpressionsTakeActs := by
  intro covered formed typed ways selects refs known led keys writes others
  have exchange := exchanges_of_prefixes places forms entries selections whole covered formed typed ways
    selects refs known led keys others written tables uses sources
  exact expressions_of_walks places forms entries selections whole borrows matchHost exchange
    covered formed typed ways selects refs known led keys writes others

#print axioms ExchangeSite.cuts
#print axioms exchanges_of_prefixes
#print axioms values_of_prefixes
#print axioms exchange_second_of_sources
#print axioms expressions_of_prefixes

end Kernel.DescribeProof
