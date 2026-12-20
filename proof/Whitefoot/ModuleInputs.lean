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
  target : ModId
  program : Program
  interfaces : List ModId

namespace ModuleInput

/-- Look up the first value for each observed key. Erasure is applied to
that hit alone. In particular no traversal of foreign bodies is needed. -/
def hit (p : Program) (f : FileId) : Option RecordView :=
  (p.records.lookup f).map RecordView.untyped

/-- The empty scope fetches just the ordered own files. Erase the
results before these records supply any standard library references. -/
def ownView (p : Program) (m : ModId) : ScopeView :=
  let v := ScopeView.of (fun _ _ => []) p m
  { v with records := v.records.map fun (f, r) => (f, r.map RecordView.untyped) }

/-- Do not materialize a missing record as an empty record. File order
comes from the view, independently of the order of the backing store. -/
def ofView (m : ModId) (v : ScopeView) : ModuleInput :=
  let own := v.records.filterMap fun (f, r) => r.map (f, ·)
  let foreign := v.interfaces.filterMap fun (n, r) => r.map (n.interfaceFile, ·)
  { target := m,
    program := { main := v.main, stdRoot := v.stdRoot, host := v.host, graphs := v.graphs,
                 records := own ++ foreign },
    interfaces := v.interfaces.map Prod.fst }

/-- Only metadata and the erased own hits enter selection. A direct query
starts at the queried module even if the build did not select it. -/
def requests (i : ModuleInput) : List ModId :=
  let own := i.program
  let m := i.target
  let reachable := Modules.closureScope own m
  if own.isBundleModule m then
    let seeds := Modules.bundleSeeds own (own.recordsOf m)
    let selected := (Modules.stdClose own seeds).map fun c => (⟨own.stdRoot, c⟩ : ModId)
    selected.filter fun n => n != m && reachable.contains n
  else reachable.filter (· != m)

def readView (m : ModId) (v : ScopeView) (fetch : FileId → Option RecordView) : ScopeView :=
  let keys := (ofView m v).requests
  { v with interfaces := keys.map fun n => (n, fetch n.interfaceFile) }

def read (p : Program) (m : ModId) : ModuleInput :=
  ofView m (readView m (ownView (withEntries p []) m) (hit p))

def nominals (i : ModuleInput) :=
  nominalsFrom (i.target :: i.interfaces) fun n =>
    if n == i.target then moduleDecls i.program n
    else (i.program.view n.interfaceFile).decls.map (n.interfaceFile, ·)

def inventory (pr : Modules.Params) (l3 : L3Params) (i : ModuleInput) : Inventory :=
  Inventory.ofNominals pr l3 i.program i.nominals

/-- The bound unit's order of the records the input reads. A module
program's unit reads no record. A bundle's selection reads the bundle's
records, which a library module's input lacks, so every library module
takes the place the library's row order gives it in any selection. -/
def order (i : ModuleInput) : FileId → Nat :=
  let p := i.program
  match p.main with
  | .bundle rs =>
    let stds := (Modules.stdClose p (Modules.registeredIn (p.graphAt p.stdRoot))).map
      fun c => (⟨p.stdRoot, c⟩ : ModId)
    fun f => Modules.indexOf f (rs ++ stds.flatMap p.recordsOf)
  | .graph _ => p.unitOrdinal

def checks (pr : Modules.Params) (l3 : L3Params) (i : ModuleInput) : ModuleChecks :=
  moduleChecks pr l3 i.program i.target (i.inventory pr l3) i.nominals i.order [i.target]

def reports (pr : Modules.Params) (l3 : L3Params) (stage : Modules.Stage)
    (i : ModuleInput) : List Modules.Rejection :=
  if stage == .inventory then type6Inventory pr l3 i.program i.target
  else ((i.checks pr l3).staged.filter (·.1 == stage)).map (·.2)

def judgment (pr : Modules.Params) (l3 : L3Params) (stage : Modules.Stage) : Modules.ModuleJudgment :=
  { stage, judge := fun p m => reports pr l3 stage (read p m) }

def judgments (pr : Modules.Params) (l3 : L3Params) : List Modules.ModuleJudgment :=
  [judgment pr l3 .inventory, judgment pr l3 .resolution, judgment pr l3 .semantic]

end ModuleInput
end Kernel.L3
