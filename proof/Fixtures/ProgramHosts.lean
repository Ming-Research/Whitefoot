import Fixtures.ProgramHostsDefs

namespace ProgramReader
open Kernel Kernel.ReadProgram
open Kernel.Modules.Fixtures.Forms (inputOf mainFile libFile)

#guard clockCases.map hostRecords == [true,false]
#guard clockCases.map sample == [(true,[]),(false,[])]
#guard ((R (timeCall clockFace)).functions (timeCall clockFace)).any fun f =>
  f.host && ((R (timeCall clockFace)).declaration (timeCall clockFace) f.name).any fun (sig,_,types) =>
    sig.formed && sig.params.map (·.2.2) == [true] && types.length == 1
/- Readings of two clocks may overlap; two of one clock may not. In both,
each call's accesses are those of the interface's row. -/
#guard ["other","clock"].map (fun s => (readingOf (twoReadings s)).toOption.map callMembers) ==
  [some (1,[],[([0],2)],[(false,0),(false,0)]), some (1,[],[],[(false,0),(false,0)])]
#guard ["other","clock"].all fun s => functionChecks (R (twoReadings s)) (twoReadings s)
/- A source that loses the declaration has an unread call, no call without
accesses. -/
#guard
  let p := twoReadings "other"
  let b := builtOf (inputs p none 64) p
  let bare : Built := { b with source := { b.source with linked := [] } }
  (b.unlinked (outerOf b)).isEmpty && (bare.unlinked (outerOf b)).length == 2
/- Both identities of the clock's type: the interface's, and the one the
source declares it under. -/
#guard
  let p := twoReadings "other"
  (readingOf p).toOption.any fun r =>
    r.code.base.source.linked.all fun (n,d) =>
      (r.built.callable? n).any fun c =>
        d.params.map (·.2.2) != c.params.filterMap (referentOf ·.2) &&
        d.params.map (·.2.2) == (c.params.filterMap (referentOf ·.2)).map encodedTy

end ProgramReader
