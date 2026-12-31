module

public import Whitefoot.DescribeProof.Expressions.ExchangeBefore
public import Whitefoot.DescribeProof.Expressions.Composition
public import Whitefoot.DescribeProof.ReferentVersions.Remaining

/-! # The two reads and the two writes from facts at their prefixes [OP-11] -/

@[expose] public section

namespace Kernel.DescribeProof

open HeldReferences ReferentVersions

/-- The point information from the induction on transfers. The read
has not yet happened. Neither its value nor its destination is an input. -/
def ReadPoints (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → ∀ (q : PlaceAt) name act, q.reading name = some act →
    ∀ acc rest st a held, InRow R src m prior s f acc (act :: rest) st a held →
    ∀ v, held v → CoversUnder (R.setting src) st a v →
      (∃ A, Alive (R.setting src) st v a A) ∧ HeldReferences.TypedAt st v a

theorem exchange_reads_of_points (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (typed : SourceRootsTyped) (ways : EveryDescribed KeepsWays) (selects : ReferencesSelect)
    (refs : ReferentsTyped) (known : ReferentsKnown) (entries : LoopsPassTheirEntry)
    (headers : LoopHeadersUnderCuts) (calls : CallWritesUnderCuts) (ended : EndedStayEnded)
    (written : WrittenReferentsThere) (uses : ParameterUsesChecked) (points : EveryDescribed ReadPoints) :
    EveryDescribed PlacesRead := by
  intro R w permits src env start received h free m prior so s f ready q name act reading acc rest st a held
    row v hv cv p value found got
  obtain ⟨⟨A,live⟩,types⟩ := points R w permits src env start received h free m prior so
    s f ready q name act reading acc rest st a held row v hv cv
  have params := parametersValid covered typed ways selects refs entries headers calls ended written uses
    R w permits src env start received h free m prior so s f ready
  have versions := referentVersionsHeld covered typed ways selects refs entries headers calls ended written
    R w permits src env start received h free m prior so
  exact exchange_read_at covered formed typed known h params versions so.execution reading row hv cv live types found got

/-- Only the state before the right operand is needed from the prefix
induction. Its move and the validity after that move are conclusions. -/
def ExchangeBeforePoints (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ u : ExchangeSite R src m prior, u.l.through ≠ none →
    (∃ root ver, Act.write root [] .consumed ver ∈ u.bs) →
    ∀ v, u.mid v → CoversUnder (R.setting src) (u.st.applyAll u.as) u.b v →
      ∃ A, BeforeExchange u v A

theorem exchange_inputs_of_points (types : EveryDescribed ExchangeTypesAt)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (points : EveryDescribed ExchangeBeforePoints) : EveryDescribed ExchangeInputs := by
  intro R w permits src env start received h free m prior so u indirect consumed
  exact u.cuts (types R w permits src env start received h free m prior so) covered formed h so (points R w permits src env start received h free m prior so u indirect consumed)

theorem exchanges_of_prefixes (types : EveryDescribed ExchangeTypesAt)
    (descriptors : ExchangeDescriptorWalk) (places : PlacesStep)
    (forms : ReferencesForm) (entries : EntriesForm) (selections : SelectionForm) (whole : SelectingSetsWhole)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (typed : SourceRootsTyped)
    (ways : EveryDescribed KeepsWays) (selects : ReferencesSelect) (refs : ReferentsTyped)
    (known : ReferentsKnown) (led : ReferentsLedAlike) (keys : EveryDescribed KeepsRootKeys)
    (others : OthersAndAtomic) (written : WrittenPlacesLed)
    (loops : LoopsPassTheirEntry) (headers : LoopHeadersUnderCuts) (calls : CallWritesUnderCuts)
    (ended : EndedStayEnded) (there : WrittenReferentsThere) (uses : ParameterUsesChecked)
    (points : EveryDescribed ReadPoints) (before : EveryDescribed ExchangeBeforePoints)
    (sources : ExchangeSourceFacts) : EveryDescribed RowExchangesAtOrigin :=
  exchanges_of_found types (fun R w permits src env start received h free m prior so =>
    (sources covered formed typed ways selects refs known led keys written
      R w permits src env start received h free m prior so).1)
    descriptors places forms entries selections whole covered formed typed ways selects refs known led
    keys others written (exchange_reads_of_points covered formed typed ways selects refs known loops headers calls ended
      there uses points) (exchange_inputs_of_points types covered formed before) (exchange_second_of_sources sources)

theorem values_of_prefixes (types : EveryDescribed ExchangeTypesAt)
    (descriptors : ExchangeDescriptorWalk) (places : PlacesStep)
    (forms : ReferencesForm) (entries : EntriesForm) (selections : SelectionForm) (whole : SelectingSetsWhole)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (typed : SourceRootsTyped)
    (ways : EveryDescribed KeepsWays) (selects : ReferencesSelect) (refs : ReferentsTyped)
    (known : ReferentsKnown) (led : ReferentsLedAlike) (keys : EveryDescribed KeepsRootKeys)
    (writes : EveryDescribed WritesTake) (others : OthersAndAtomic) (written : WrittenPlacesLed)
    (loops : LoopsPassTheirEntry) (headers : LoopHeadersUnderCuts) (calls : CallWritesUnderCuts)
    (ended : EndedStayEnded) (there : WrittenReferentsThere) (uses : ParameterUsesChecked)
    (points : EveryDescribed ReadPoints) (before : EveryDescribed ExchangeBeforePoints)
    (sources : ExchangeSourceFacts) : EveryDescribed ValuesTake :=
  values_of_exchange places forms entries selections whole covered formed typed ways selects refs known led keys writes others
    (exchanges_of_prefixes types descriptors places forms entries selections whole covered formed typed ways selects refs known led
      keys others written loops headers calls ended there uses points before sources)

/-- Discharge the exchange argument of the common expression walk
inside the scope of its ordinary read and write premises. -/
theorem expressions_of_prefixes (types : EveryDescribed ExchangeTypesAt)
    (descriptors : ExchangeDescriptorWalk) (places : PlacesStep)
    (forms : ReferencesForm) (entries : EntriesForm) (selections : SelectionForm) (whole : SelectingSetsWhole)
    (borrows : HostArgumentBorrowsPresent) (matchHost : HostReferencesMatch)
    (written : WrittenPlacesLed)
    (loops : LoopsPassTheirEntry) (headers : LoopHeadersUnderCuts) (calls : CallWritesUnderCuts)
    (ended : EndedStayEnded) (there : WrittenReferentsThere) (uses : ParameterUsesChecked)
    (points : EveryDescribed ReadPoints) (before : EveryDescribed ExchangeBeforePoints)
    (sources : ExchangeSourceFacts) : ExpressionsTakeActs := by
  intro covered formed typed ways selects refs known led keys writes others
  have exchange := exchanges_of_prefixes types descriptors places forms entries selections whole covered formed typed ways
    selects refs known led keys others written loops headers calls ended there uses points before sources
  exact expressions_of_origin_walks places forms entries selections whole borrows matchHost exchange
    covered formed typed ways selects refs known led keys writes others

#print axioms ExchangeSite.cuts
#print axioms exchanges_of_prefixes
#print axioms values_of_prefixes
#print axioms exchange_second_of_sources
#print axioms expressions_of_prefixes

end Kernel.DescribeProof
