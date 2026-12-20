import Whitefoot.Chapter6
import Whitefoot.Modules.Statements

/-! # Inputs of a single chapter 6 module check

The graph grants naming permissions. A bundle can name every registered
library module, but only the modules it selects supply interface records.
The larger closure view is used for comparing programs in MOD-8. -/

namespace Kernel.L3

open Modules (Program ModId FileId RecordView ScopeView withEntries)

/-- The identity on each interface survives even if its file has no record. -/
structure ModuleInput where
  program : Program
  interfaces : List ModId

namespace ModuleInput

/-- Look up the first value for each observed key. Erasure is applied to
that hit alone. In particular no traversal of foreign bodies is needed. -/
def hit (p : Program) (f : FileId) : Option RecordView :=
  (p.records.lookup f).map RecordView.untyped

def metadata (p : Program) : Program :=
  withEntries { p with records := [] } []

def ownView (base : Program) (m : ModId) (fetch : FileId → Option RecordView) : ScopeView :=
  { main := base.main, stdRoot := base.stdRoot, host := base.host, graphs := base.graphs,
    records := (base.recordsOf m).map fun f => (f, fetch f), interfaces := [] }

/-- Do not materialize a missing record as an empty record. File order
comes from the view, independently of the order of the backing store. -/
def ofView (v : ScopeView) : ModuleInput :=
  let own := v.records.filterMap fun (f, r) => r.map (f, ·)
  let foreign := v.interfaces.filterMap fun (n, r) => r.map (n.interfaceFile, ·)
  { program := { main := v.main, stdRoot := v.stdRoot, host := v.host, graphs := v.graphs,
                 records := own ++ foreign },
    interfaces := v.interfaces.map Prod.fst }

/-- Only metadata and the erased own hits enter selection. A direct query
starts at the queried module even if the build did not select it. -/
def requests (own : Program) (m : ModId) : List ModId :=
  let reachable := Modules.closureScope own m
  if own.isBundleModule m then
    let seeds := Modules.bundleSeeds own (own.recordsOf m)
    let selected := (Modules.stdClose own seeds).map fun c => (⟨own.stdRoot, c⟩ : ModId)
    selected.filter fun n => reachable.contains n
  else reachable.filter (· != m)

def readView (base : Program) (m : ModId) (fetch : FileId → Option RecordView) : ScopeView :=
  let v := ownView base m fetch
  let keys := requests (ofView v).program m
  { v with interfaces := keys.map fun n => (n, fetch n.interfaceFile) }

def read (p : Program) (m : ModId) : ModuleInput :=
  ofView (readView (metadata p) m (hit p))

def nominals (i : ModuleInput) (m : ModId) :=
  i.program.nominalsFrom (m :: i.interfaces) fun n =>
    if n == m then i.program.recordsOf m else [n.interfaceFile]

def inventory (pr : Modules.Params) (l3 : L3Params) (i : ModuleInput) (m : ModId) : Inventory :=
  Inventory.ofNominals pr l3 i.program (i.nominals m)

def checks (pr : Modules.Params) (l3 : L3Params) (i : ModuleInput) (m : ModId) : ModuleChecks :=
  moduleChecks pr l3 i.program m (i.inventory pr l3 m) [m]

def reports (pr : Modules.Params) (l3 : L3Params) (stage : Modules.Stage)
    (i : ModuleInput) (m : ModId) : List Modules.Rejection :=
  if stage == .inventory then type6Inventory pr l3 i.program m
  else ((i.checks pr l3 m).staged.filter (·.1 == stage)).map (·.2)

def judgment (pr : Modules.Params) (l3 : L3Params) (stage : Modules.Stage) : Modules.ModuleJudgment :=
  { stage, judge := fun p m => reports pr l3 stage (read p m) m }

def judgments (pr : Modules.Params) (l3 : L3Params) : List Modules.ModuleJudgment :=
  [judgment pr l3 .inventory, judgment pr l3 .resolution, judgment pr l3 .semantic]

end ModuleInput
end Kernel.L3
