module

public import Whitefoot.LayoutSearch
public import Whitefoot.Generics
public import Whitefoot.Judgments

/-! # TYPE-2 condition 4 at each declaration

The checking module supplies the starting instances. The first eligible
field of a returning path can be in another module's interface.

The nominal declarations `ds` are those the inventory was built from: the
whole program's (`Program.nominals`) for the original reader, and the
module's own with its interfaces' (`ModuleInput.nominals`) for a module's
input, whose bound unit need not form. `order` ranks their records as the
bound unit does: `Program.unitOrdinal` for the original reader and
`ModuleInput.order` for a module's input. -/

@[expose] public section


namespace Kernel

open Modules (Program ModId FileId DeclView FieldView Rejection)

/-- A record's ordinal in the program's bound unit, 0 for every record
when the unit does not form. -/
def Modules.Program.unitOrdinal (p : Program) : FileId → Nat :=
  match Modules.boundUnit p with
  | .ok u => u.ordinal
  | _ => fun _ => 0

/-- The generic instance of a declaration, its own parameters as arguments. -/
def ownInstance (id : DeclId) (decl : Decl) : Ty :=
  .named id ((List.range decl.tparams.length).map Ty.param) ((List.range decl.cparams).map CArg.param)
    ((List.range decl.fparams).map FnTy.param)

namespace L3.LayoutReports

def starts (inv : Inventory) (ds : List (ModId × FileId × DeclView)) (m : ModId) : List Ty :=
  ds.filterMap fun (n, _, d) =>
    if m == n then
      let id := DeclId.program n d.name
      (inv.find? id).map (ownInstance id)
    else none

def identities (steps : List LayoutStep) : List DeclId :=
  Modules.dedup <| steps.filterMap fun s => match s.owner with
    | .named id _ _ _ => some id
    | _ => none

abbrev Key := DeclId × Nat

def keys (steps : List LayoutStep) : List Key :=
  Modules.dedup <| steps.filterMap fun s => match s.owner with
    | .named (id@(.program ..)) _ _ _ => some (id, s.index)
    | _ => none

/-- Each occurrence of the key in the source contributes its own field.
Resolution uses the original tokens, before any actuals are substituted. -/
structure Candidate where
  owner : ModId
  file : FileId
  field : FieldView
  names : List DeclId

def resolved (sc : NameScope) (f : FieldView) : List DeclId :=
  f.ty.filterMap fun
    | .name q _ =>
      match lookup sc (typeNameUse q none f.site) with
      | .ok (.target (.decl r _) _) => some (DeclId.ofRef sc.p.stdRoot r)
      | .ok (.target (.prelude n _) _) => some (.prelude n)
      | _ => none
    | _ => none

def writtenFields (d : DeclView) : List FieldView :=
  d.fields.filter (!·.payload) ++ d.variants.flatMap fun v => d.fields.filter (·.variant == some v)

def fields (pr : Modules.Params) (l3 : L3Params) (p : Program)
    (ds : List (ModId × FileId × DeclView)) (key : Key) : List Candidate :=
  ds.filterMap fun (m, file, d) =>
    if key.1 == .program m d.name then
      (writtenFields d)[key.2]?.map fun f =>
        ⟨m, file, f, resolved (NameScope.of pr l3 p m file d) f⟩
    else none

structure Source where
  ordinal : FileId → Nat
  records : Key → List Candidate

def source (pr : Modules.Params) (l3 : L3Params) (p : Program)
    (ds : List (ModId × FileId × DeclView)) (order : FileId → Nat) : Source :=
  { ordinal := order, records := fields pr l3 p ds }

def eligible (src : Source) (steps : List LayoutStep) : List Candidate :=
  let ids := identities steps
  ((keys steps).flatMap src.records).filter fun f => f.names.any ids.contains

def earlier (src : Source) (a b : Candidate) : Bool :=
  let i := src.ordinal a.file
  let j := src.ordinal b.file
  decide (i < j ∨ (i = j ∧ a.field.site.start < b.field.site.start))

def first (src : Source) (steps : List LayoutStep) : Option Candidate :=
  (eligible src steps).foldl (fun best a => match best with
    | none => some a
    | some b => if earlier src a b then some a else best) none

def report (src : Source) (steps : List LayoutStep) : Option Rejection :=
  (first src steps).map fun a =>
    { condRej "TYPE-2" 4 a.field.site (cycleNames steps) with repair := some (reprStr Repair.given) }

def faults (src : Source) (inv : Inventory) (roots : List Ty) : List Rejection :=
  Modules.dedup <| roots.filterMap fun t =>
    match LayoutSearch.search inv .belowRoot t with
    | .found result => report src result.cycle
    | _ => none

end L3.LayoutReports

-- spec TYPE-2 1a29939a3aa59b9c
-- spec TYPE-2 ca1c95463fdad46d
/-- The module checking a start issues the report. Only the returning
segment contributes names and eligible fields. `inv` is the inventory of
`ds`, and `order` ranks their records. -/
def layoutCycleFaults (pr : Modules.Params) (l3 : L3Params) (p : Program)
    (inv : Inventory) (ds : List (ModId × FileId × DeclView)) (order : FileId → Nat)
    (m : ModId) : List Rejection :=
  L3.LayoutReports.faults (L3.LayoutReports.source pr l3 p ds order) inv
    (L3.LayoutReports.starts inv ds m)

end Kernel
