import Whitefoot.DescribeProof.Expressions.Calls
import Whitefoot.DescribeProof.Expressions.GuardPositions
import Whitefoot.DescribeProof.Expressions.WaitingHandles

/-!
# Expression walks at a described machine (#2154)

The place walk uses the same induction as the operands of a call. Its
consumer needs the place selected by the paths, while the induction also
tracks the keys of each projection.
-/

namespace Kernel.DescribeProof

/-- Compose the five walks given the place step, the formation of references
and of selections and their lengths (#2259), whole selecting sets (#2169), exchanges
(#2224), the targets of direct host borrows (#2231) and correspondence with
the final host event (#2136). #2259
starts from #2200's conditional place step and from `references_form_of`. -/
theorem expressions_of_walks (places : PlacesStep) (forms : ReferencesForm) (entries : EntriesForm)
    (selections : SelectionForm) (whole : SelectingSetsWhole)
    (borrows : HostArgumentBorrowsPresent) (matchHost : HostReferencesMatch) (exchange : EveryDescribed RowExchanges) : ExpressionsTakeActs := by
  intro covered formed typed ways selects refs known led keys writes others R w permits src env start received h free m prior so
  refine ⟨values_of_exchange places forms entries selections whole covered formed typed ways selects refs known led keys writes others exchange
      R w permits src env start received h free m prior so, ?_,
    guards_of_reads places forms entries selections covered formed typed ways selects refs known led keys others
      R w permits src env start received h free m prior so,
    handles_of_waiting places forms entries selections covered formed typed ways selects refs known led keys others
      R w permits src env start received h free m prior so,
    callsTake_of_places places forms entries selections whole borrows matchHost covered formed typed ways selects refs known led keys writes others
      R w permits src env start received h free m prior so⟩
  intro s f strand ordinary ready found fn fn_ tree rd fuel q written reads n le p isPlace walked origin name acts at_ gives
    later st a held acc row
  rintro ⟨k, u, prefix_, kept⟩ fin walk
  have runs := h.runsAt free (newest_reached so.execution)
  obtain ⟨good, run⟩ := row_runs runs ready found
  have plain := Hold.reach_redirect_nil strand (exitStackOrigins _ _ _ _ _ _ _ good run.2.1 found).1
  let K := rowWalking runs (h.tries free) ready found plain (writes R w permits src env start received h free m prior so) False
  have given := at_reading (s := s) (f := f) covered formed typed ways selects refs known led keys others h free so
    K fn_ reads (.inl ready) (fun edge => edge) (fun stands => ⟨_, RowAt.valid stands⟩)
    (fun _ {_ _ _} stands => by
      obtain ⟨u, path, _⟩ := RowAt.stands stands
      exact whole R w permits src env start received h free m prior so s f strand ready found u _ path)
  have result := (operands_taken places forms entries selections given fuel).1.places n le p isPlace walked origin n name acts at_ gives
    later st a held acc k ⟨row.1, row.2.2⟩ (given.namesPlaced row) ⟨⟨u, prefix_, kept, False.elim⟩, row.2.1, ordinary⟩
  obtain ⟨actual, ran, taken⟩ := result.taken
  rw [Walks.unique walk ran]
  cases actual with
  | stops why => exact taken
  | gives t es place =>
    obtain ⟨b, out, steps, same, left, says⟩ := taken
    exact ⟨b, out, steps, same, left, fun v hv cover => (says v hv cover).1⟩

#print axioms expressions_of_walks

end Kernel.DescribeProof
