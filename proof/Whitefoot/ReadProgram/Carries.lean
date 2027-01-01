module

public import Whitefoot.CarriedLimit
public import Whitefoot.DeclaredInvariants
public import Whitefoot.ReadProgram.Applications

/-!
# The invariants the program's types carry (INV-1, INV-2, REL-3)

Each struct of the bound unit writes its invariants in its declaration, which
the source holds with its constants named as the program's table names them. A
type instance carries those of its owned parts. `Carrying.carries` gives them
for any type of the program, over the instances the type reaches.
-/

@[expose] public section


namespace Kernel.ReadProgram

open Modules (Site)
open ReadRecords (Unread)

/-! ## The declarations -/

/-- What a struct declares, or nothing where an invariant of it does not
read. -/
def declaredInvariantsOf (sc : NameScope) (d : Modules.DeclView) (n : Tree) : Option DeclaredInvariants := do
  let invariants ← writtenInvariants n
  let constParams ← (constBinders d.header.generics).mapM fun x =>
    match constParamTy sc x with
    | some (.int bits signed) => some (x, bits, signed)
    | _ => none
  return { typeParams := typeBinders d.header.generics, constParams, invariants }

/-- Each struct of the bound unit that the source holds, with what it
declares. -/
def Built.structInvariants (b : Built) : List (Site × DeclId × Option DeclaredInvariants) :=
  match Modules.boundUnit b.parts.raw with
  | .ok u => u.modules.flatMap fun m => (moduleDecls b.parts.raw m).filterMap fun (f, d) =>
      if d.kind != .struct then none else
        ((b.units.find? fun x => x.1.inst.isNone && x.1.site == d.site).bind (·.2)).map fun n =>
          (d.site, DeclId.ofRef b.parts.raw.stdRoot (.decl m d.name),
            declaredInvariantsOf (.of b.parts.given.modules b.parts.given.types b.parts.raw m f d) d n)
  | _ => []

/-! ## The carried set -/

/-- What the carried set of a type is computed from: the setting of the
relations, the inventory and the table of the declarations. -/
structure Carrying where
  input : ChapterInput
  table : InvariantTable

namespace Carrying

variable (c : Carrying)

def base : RelSetting := c.input.relSetting

/-- The invariants a type declares, its measures read. -/
def declared (t : Ty) : List TypeInvariant :=
  (c.table.at t).map (·.measures c.base (MT.owned t))

/-- Whether an instance leaves an invariant inactive: a comparison may lose
its integer operands there [REL-3], where it is formed at the symbolic
instance. One that is formed at neither is no inactive one, and stays. -/
def inactive (t : Ty) (i : TypeInvariant) : Bool :=
  match t with
  | .named id (_ :: _) cs fs =>
    let fails (σ : RelSetting) (u : σ.Ty) (items : List TypeInvariant) (item : TypeInvariant) : Bool :=
      (typeInvariantFailure σ { binder := some (item.binder, u)
                                consts := item.stated.names.filter fun x => (σ.constant x).isSome } items item).isSome
    if !fails c.base (MT.owned t) (c.declared t) i then false else
      let symbolic : RelSetting := { c.input.relSetting with isInteger := fun (u : MT) =>
        match u with
        | .owned (.param _) => true
        | u => c.input.relSetting.isInteger u }
      let n := ((c.input.inv.find? id).map (·.tparams.length)).getD 0
      let u : Ty := .named id ((List.range n).map Ty.param) cs fs
      (c.declared u).any fun j => j.name == i.name && !fails symbolic (MT.owned u) (c.declared u) j
  | _ => false

/-- The types some lead to by a step, each once. The instances of a program are
finite [FN-6], which its inventory was judged for. -/
def reached (next : Ty → List Ty) (seen pending : List Ty) : Option (List Ty) :=
  match pending.dropWhile seen.contains with
  | [] => some seen
  | t :: rest => reached next (t :: seen) (next t ++ rest)
partial_fixpoint

/-- The types of a type's owned parts, itself among them. -/
def parts (t : Ty) : List Ty :=
  (reached (fun u => (stepsOf c.input.inv u).map PartStep.ty) [] [t]).getD []

/-- INV-2's inputs over the parts of a type. -/
def inputs (t : Ty) : CarryInputs c.base :=
  let present (u : MT) (w : Owned) : List Int :=
    ((List.range ((c.input.measureNat u "len" w).getD 0)).filter fun (i : Nat) =>
      (c.input.slot u w (Int.ofNat i)).any fun k => (w.at? (c.base.slotPath u k)).isSome).map Int.ofNat
  let inp := CarryInputs.ofDeclared c.base (fun u : MT => u.ownedTy?.getD .unit) MT.owned c.input.inv c.table
    ((c.parts t).map MT.owned) present
  { inp with declares := fun u : MT => (inp.declares u).filter fun i => !(u.ownedTy?.any (c.inactive · i)) }

/-- The invariants a type carries, or the refusal of one over the carrying
limit. -/
def judged (t : MT) : Except (CarryLimit.Refusal MT) (List (Lifted MT)) :=
  match t.ownedTy? with
  | none => .ok []
  | some u =>
    if c.table.all (·.2.invariants.isEmpty) then .ok [] else
      let g := CarryLimit.carryGraph (c.inputs u) t
      match (CarryLimit.carryLimitC g).val with
      | some r => .error r
      | none => .ok (CarryLimit.carriedC g).val

def carries (t : MT) : List (Lifted MT) := (c.judged t).toOption.getD []

/-- Whether a type is within the carrying limit [INV-2]. -/
def within (t : MT) : Bool := (c.judged t).toOption.isSome

end Carrying

def Built.carrying (b : Built) : Carrying where
  input := b.relationInput
  table := b.structInvariants.filterMap fun (_, id, d) => d.map (id, ·)

/-- The structs with an invariant that does not read. -/
def Built.unreadInvariants (b : Built) : List Unread :=
  b.structInvariants.filterMap fun (site, _, d) => if d.isNone then some { site, form := .unreadClause } else none

end Kernel.ReadProgram
