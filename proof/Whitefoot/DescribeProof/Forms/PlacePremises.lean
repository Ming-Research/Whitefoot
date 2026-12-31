module

public import Whitefoot.DescribeProof.Forms.ReferenceMatched
public import Whitefoot.RowActsStatements.SecondRows

/-!
# What a statement does at a place it has found (part L8, #2122)

A match and a destructuring find a place and then read it whole, read its parts,
or form references to its parts. That these acts are taken, and what they name, is
the evaluation of places once more (`PlaceReads`, `PlaceForms`). The two
statements here say it at every machine an execution reaches, for every place its
row has found (`Found`), from what has run so far. The groups of `FormsReachEdges`
are proved from them, so they take none of it. Their proofs belong to #2259.
-/

@[expose] public section


namespace Kernel

/-- Reads at each place the row of a ready strand has found. -/
def ReadsAtFoundPlaces (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop :=
  R.Described src env start (m :: prior) →
    ∀ s f st0 inputs strand fn stmt rd fuel written,
      FormsProof.AtReads R src env start m prior s f st0 strand fn stmt rd fuel written →
      ∀ near ≤ fuel, FormsProof.PlaceReads R src m prior s f st0 inputs strand fn rd near written

/-- References formed to the parts of each place the row of a ready strand has
found. Each carries the keys the walk to the place carried
(`FormsProof.PlaceForms`). -/
def FormsAtFoundPlaces (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop :=
  R.Described src env start (m :: prior) →
    ∀ s f st0 inputs strand fn stmt rd fuel written,
      FormsProof.AtReads R src env start m prior s f st0 strand fn stmt rd fuel written →
      ∀ near ≤ fuel, FormsProof.PlaceForms R src m prior s f st0 inputs strand fn rd near written

/-- `ReadsAtFoundPlaces`, from what the groups of `FormsReachEdges` are proved
from. -/
def FoundPlacesRead : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays → ReferencesSelect →
    ReferentsTyped → ReferentsKnown → ReferentsLedAlike → EveryDescribed KeepsRootKeys → EveryDescribed WritesTake →
      ExpressionsTakeActs → OthersAndAtomic →
      EveryDescribed ReadsAtFoundPlaces

/-- `FormsAtFoundPlaces`, from the same. -/
def FoundPlacesForm : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays → ReferencesSelect →
    ReferentsTyped → ReferentsKnown → ReferentsLedAlike → EveryDescribed KeepsRootKeys → EveryDescribed WritesTake →
      ExpressionsTakeActs → OthersAndAtomic →
      EveryDescribed FormsAtFoundPlaces

end Kernel
