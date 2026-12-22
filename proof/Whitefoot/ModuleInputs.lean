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
  moduleChecks pr l3 i.program i.target (i.inventory pr l3) i.nominals i.order

def reports (pr : Modules.Params) (l3 : L3Params) (stage : Modules.Stage)
    (i : ModuleInput) : List Modules.Rejection :=
  if stage == .inventory then type6Inventory pr l3 i.program i.target
  else ((i.checks pr l3).staged.filter (·.1 == stage)).map (·.2)

def judgment (pr : Modules.Params) (l3 : L3Params) (stage : Modules.Stage) : Modules.ModuleJudgment :=
  { stage, judge := fun p m => reports pr l3 stage (read p m) }

end ModuleInput
end Kernel.L3

namespace Kernel

-- spec TYPE-2 f143dae5badee8e4
-- spec TYPE-7 f143dae5badee8e4
-- spec SET-1 f143dae5badee8e4
-- spec FN-2 f143dae5badee8e4
-- spec TYPE-5 4b86965c732814da
-- spec CONST-1 4b86965c732814da
-- spec FN-3 4b86965c732814da
-- spec FN-5 4122f013a2e4f148
-- spec TYPE-6 22c69af72deda699
-- spec TYPE-6 9510ed7f0645d39d
/-- Chapter 6's module judgments, each at its stage of DIAG-4: TYPE-6's
conditions 1 to 5 in the inventory stage; every failed lookup in the
resolution stage; every other condition in the semantic stage. Each reads
the module's own records as written and the interfaces it reaches
(`ModuleInput.read`), not the view fields typing fills in [MOD-8]. -/
def chapter6Judgments (pr : Modules.Params) (l3 : L3Params) : List Modules.ModuleJudgment :=
  [L3.ModuleInput.judgment pr l3 .inventory, L3.ModuleInput.judgment pr l3 .resolution,
   L3.ModuleInput.judgment pr l3 .semantic]

end Kernel
