module

public import Whitefoot.SafetyPremises.Common
public import Whitefoot.ReaderTexts

@[expose] public section


namespace Kernel

variable {R : Reader} (w : Witness R) (src : SourceProgram) (env : Env) (start : EntryStart)
  (received : start.Formed)

/-! ## The other reasons a row gives -/

/-- At a referent with elements the table distinguishes a range from an
ordinary reference, and says of a range whether its elements are the
selected entries of a map (`entries`). A declaration retains the precise
range kind. No condition here classifies a type without elements. -/
def parameterRunMatches (elements entries : Bool) (mode : Option RangeMode) (recorded : Option Bool) : Bool :=
  !elements || recorded == (if mode.isSome then some entries else none)

/-- The two readings of the same source parameter at the same index.
Supplied entries get their modes from the resolved target instead. -/
def ParameterRunsRead : Prop :=
  ∀ g ∈ (R.source src).fns, ∀ (i : Nat) (b : Body R.BodyTy) (sig : EntrySig (R.setting src)),
    w.nodeOf (entryOf g) = some (i, 0) → g.name = w.views.name i →
    (R.bodies src)[i]? = some b → (R.stateParams src).entry g = some sig →
    ∀ (k : Nat) x t ty rty, b.params[k]? = some (x, t, BindMode.ref) →
      sig.params[k]? = some (x, ty, true) → (R.setting src).referent ty = some rty →
      parameterRunMatches ((R.setting src).element rty).isSome ((R.setting src).entryElement rty).isSome
        (sig.ranges.lookup x) (w.types.runs i x) = true

/-- What excludes the reasons that no statement about runs speaks of.

- `formed`: the source is one the grammar derives and chapter 4 places
  (`SourceFormed`, parts L2 and L13, #762). Together with
  `ContextPremises.sites` and `ContextPremises.permitted`, it gives
  `formedRowsEnd` the facts needed to exclude form stops.
- `typed`: typing accepts each row over the kinds chapter 7's view gives its
  accesses (`SourceTyped`; part L3, #762 of the source and #1225 of the
  rows' parameters).
- `references`: the typing's table of the reference variables that hold a run
  of elements, a map's selected entries among them, says of each formation,
  binding and reference argument of the program, and of each argument its
  entry starts with, what it forms (`referencesFormed`, a computable check;
  part L3 owes the table, #762). `referencesKinded` makes it a fact of every
  run, `eventReadsTyped` and the ownership premises then give each read a
  value of its place's kind (`readsTyped_of`), and `TypedRowsEnd` excludes
  chapter 6's reasons.
- `parameterRuns`: the typing table and the source entry agree at
  reference parameters with an element type (#2169).
- `modeled`: the program reaches no row the construct table's code leaves
  out (`StopOwner.unmodeled`). It is false of an accepted program that uses
  one of those forms, and goes away as each row is written; no part excludes
  such a reason. In `stopTable`, #762 covers missing reader data for places,
  moves, assignment, result copies and releases, atomic handles and states,
  names, arms, generic instances, numeric type arguments, `array_filled`
  and result lists. #2454 covers calls in atomic guards and #2452 covers `whyUnlinked`
  at supplied entries. A missing `RowParams.target` also gives the missing
  instance reason (#762).
  A separate machine gap in the #762 group of `stopTable` remains even when
  the reader supplies every handle's properties. In the module declaring
  a state type that settles once, [SHARE-2] permits a writable handle to
  that state beside the target. `atomicChoice` stops on such a handle
  even if the block never writes through it.
- `texts`: the operation table, name resolution and forwarding outcome the
  reader supplies give only reasons that have an owner, and none of chapter
  12's (#762); the entry it gives for a supplied definition is the first point
  of no function of the source and no member's at a site; and a host function
  it gives that waits takes a reference, as each one PRE-2 declares does, so no
  start calls one (#2169 owes these two). The machine's and the rows' own
  reasons all have an owner, so no strand is stuck for a reason of no part
  (`siteCode_stops`).
- `once`: the rows and the judgment of SHARE-2 read one answer to whether the
  state a handle names settles once (part L3, #1879). -/
structure RowPremises : Prop where
  formed : SourceFormed (R.code src).base.params (R.code src).base.source
  typed : SourceTyped w.types (R.code src) (R.cells src) (R.answers src) (R.bodies src) w.nodeOf
    (R.functions src) (R.layout src).site
  references : referencesFormed (R.bodies src) w.types.runs
    (Code.entryStart (P := SourcePt) (R.started src start received)).args = true
  parameterRuns : ParameterRunsRead w src
  modeled : StopsExcluded (R.started src start received) env .unmodeled
  texts : ReaderTexts (R.code src).base.params (R.code src).base.source
  once : (R.typing src).SettlesAsRows (R.code src).base.params (R.code src).base.source

end Kernel
