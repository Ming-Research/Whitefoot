import Whitefoot.SafetyPremises.Common

namespace Kernel

variable {R : Reader} (w : Witness R) (src : SourceProgram) (env : Env) (start : EntryStart)
  (received : start.Formed)

/-! ## The other reasons a row gives -/

/-- What excludes the reasons that no statement about runs speaks of.

- `formed`: the source is one the grammar derives and chapter 4 places
  (`SourceFormed`; parts L2 and L13, #762). `FormedRowsEnd` excludes the
  reasons of a row's form from it.
- `typed`: typing accepts each row over the kinds chapter 7's view gives its
  accesses (`SourceTyped`; part L3, #762 of the source and #1225 of the
  rows' parameters).
- `references`: a reference variable holds a run of elements exactly where it
  is declared to, and a map's selected entries exactly where it is declared to
  hold these (`ReferencesKinded`; part L4, #1925). `EventReadsTyped` and
  the ownership premises then give each read a value of such a kind
  (`readsTyped_of`), and `TypedRowsEnd` excludes chapter 6's reasons.
- `modeled`: the program reaches no row the construct table's code leaves
  out (`StopOwner.unmodeled`). It is false of an accepted program that uses
  one of those forms, and goes away as each row is written; no part excludes
  such a reason. `stopTable` lists them, each with the item that owes its
  row.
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
  references : RaceFreeRuns (R.started src start received) env →
    ReferencesKinded (w.realized src env start received) w.types.runs
  modeled : StopsExcluded (R.started src start received) env .unmodeled
  texts : ReaderTexts (R.code src).base.params (R.code src).base.source
  once : (R.typing src).SettlesAsRows (R.code src).base.params (R.code src).base.source

end Kernel
