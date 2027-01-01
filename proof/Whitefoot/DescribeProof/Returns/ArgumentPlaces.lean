module

public import Whitefoot.DescribeProof.Returns.Selection
public import Whitefoot.DescribeProof.Returns.TablePrefix
public import Whitefoot.DescribeProof.SavedPlaces.Whole
public import Whitefoot.DescribeProof.WaysKept.CallActs

/-!
# The locations of what a returned call was passed [STATE-5]

`ArgumentPlacesNamed` speaks of every program. It is proved here of a program
with `Reader.NoEntrySelections`, given the call table comparisons, as
`SavedPlacesNamed` is (`SavedPlaces/Whole.lean`). The names at the caller's point come
from the run to it, and `arguments_within` carries them through the arguments.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open HeldReferences SavedPlaces

theorem argumentPlaces_of (rowsPass : RowsPassArguments) (covered : StepStaysCovered)
    (formed : AcceptedCodeFormed) (typed : SourceRootsTyped) (others : OthersAndAtomic) (rows : RowTakesActs) :
    EveryDescribed fun R src _ _ m prior => Kernel.WaysKept.CallTables R src (m :: prior) →
      ActiveCallTables R src (m :: prior) → R.NoEntrySelections src →
      ∀ b : BodyReturn R src m prior, b.ArgumentsWithin := by
  intro R w permits src env start received h free m prior so tables waits plain b v hv cover
  have know := FormalsApart.runsKnown covered formed h.static
  obtain ⟨live, named⟩ :=
    runs_saved covered formed R w permits src env start received h free m prior so tables waits plain
  have passes := rowsPass covered formed typed others rows R w permits src env start received h free
    b.made b.earlier (soFar_before so b.row.before)
  obtain ⟨_, owed, gives, _⟩ := continuation_arguments h covered free so passes b.row b.at_ b.given
  have mem := EntryRows.owed_transfer h.reads owed b.at_.state
  obtain ⟨made, kept, unknown, init⟩ :=
    number_transfer know h.accepts mem
  have suffix : b.made :: b.earlier <:+ m :: prior := b.row.before.trans (List.suffix_cons m prior)
  obtain ⟨_, args, _⟩ := b.given.2.2.2.2.2 v hv cover
  refine arguments_within know.laws (point_entry know _ _ b.at_.state) gives b.at_.taken kept
    (Kernel.WaysKept.call_operands h.reads b.at_.into) (plain _ _ _ mem) ?_ hv cover
    (ClauseReads.continuation_formed (formed R src h.accepts h.reads) b.at_.into b.at_.state) args
  intro u hu cu
  have point := traced_keeps (live b.s b.g.readAct) b.at_.traced suffix b.st b.at_.state u hu cu
  have places := traced_keeps (named b.s b.g.readAct) b.at_.traced suffix b.st b.at_.state u hu cu
  have saved := saved_at know b.at_.state cu point.2 places
  obtain ⟨A, alive⟩ := saved.alive
  exact ⟨init u _ A alive, saved.start unknown⟩

end Kernel.DescribeProof.Returns
