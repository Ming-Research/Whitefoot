import Fixtures.ProgramFilesDefs

namespace ProgramReader
open Kernel Kernel.ReadProgram
local instance fileTyEq : DecidableEq Ty := Ty.decEq

def oneType {σ : StateSetting} (sig : EntrySig σ) (x : String) : Option σ.Ty :=
  (sig.params.find? (·.1 == x)).bind fun q => σ.referent q.2.1

def orderedTypes (p : SourceProgram) :=
  let a := R p
  (a.functions p).filterMap fun f =>
    (a.declaration p f.name).map fun (s,_,w) =>
      let writes := (a.setting p).rowWrites s.fn
      let one := fun (x : String) => (oneType s x).bind MT.ownedTy?
      let types := (writes.map Prod.fst).mapM one
      (writes.all fun e => e.2 == ({ path := [] } : RowRegion)) &&
        types.isSome && decide (types = w.mapM MT.ownedTy?)
#guard [readBytes,closeFile].all fun p => orderedTypes p == [true]
end ProgramReader
