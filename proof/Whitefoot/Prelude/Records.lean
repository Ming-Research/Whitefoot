import Whitefoot.Literal
import Whitefoot.Prelude.Read

/-! # The closed PRE-1 inventory

Materialize the grammar reader's output at elaboration. Clients see literal
declarations. The syntax check separately reads the current appendix. -/

namespace Kernel
deriving instance Lean.ToExpr for Tok
deriving instance Lean.ToExpr for Tree

namespace Modules
deriving instance Lean.ToExpr for Root
deriving instance Lean.ToExpr for Path
deriving instance Lean.ToExpr for STok
deriving instance Lean.ToExpr for Clause
deriving instance Lean.ToExpr for CTerm
deriving instance Lean.ToExpr for ConstW
deriving instance Lean.ToExpr for WTok
deriving instance Lean.ToExpr for Param
deriving instance Lean.ToExpr for FnSigW
deriving instance Lean.ToExpr for Site
deriving instance Lean.ToExpr for Generic
deriving instance Lean.ToExpr for Sig
end Modules

namespace Prelude
deriving instance Lean.ToExpr for Function

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def group0 := lit% (chunk 0 (some 4))
private def group1 := lit% (chunk 4 (some 4))
private def group2 := lit% (chunk 8 (some 4))
private def group3 := lit% (chunk 12 (some 4))
private def group4 := lit% (chunk 16 (some 4))
private def group5 := lit% (chunk 20 (some 4))
private def group6 := lit% (chunk 24 (some 4))
private def group7 := lit% (chunk 28 (some 4))
private def group8 := lit% (chunk 32 (some 4))
private def group9 := lit% (chunk 36 (some 4))
private def group10 := lit% (chunk 40 (some 4))
private def group11 := lit% (chunk 44)

private def parsed := [group0, group1, group2, group3, group4, group5, group6, group7, group8, group9, group10, group11].mapM id

/-- Failure of even one record stops the build. -/
theorem complete : parsed.isSome = true := by decide

def functions : List Function := (parsed.get complete).flatten

def function? (name : String) : Option Function := functions.find? (·.name == name)

def signature (name : String) : Option Modules.Sig := (function? name).map (·.header)

def nominals : List (String × Decl) :=
  decls.filterMap fun
    | (.prelude n, d) => some (n, d)
    | _ => none

/-- A constructor's declared owner and payload, and the tag machine values
use. Bool uses truth as its tag, independently of declaration order. -/
structure Constructor where
  owner : String
  decl : Decl
  ordinal : Nat
  variant : Variant
  tag : Nat

def constructors : List Constructor :=
  nominals.flatMap fun (owner, d) =>
    d.variants.zipIdx.map fun (v, i) =>
      { owner, decl := d, ordinal := i, variant := v, tag := if owner == "Bool" then (if v.name == "True" then 1 else 0) else i }

def constructor? (n : String) : Option Constructor :=
  constructors.find? (·.variant.name == n)

def bounds := ["Int", "Float", "Eq"]

/-- Each event in the diagnostic preorder. A field or parameter's path
contains its owner, even when another owner uses the same spelling. -/
def preorder : List (List String) :=
  (nominals.flatMap fun (n, d) =>
    [[n]] ++ (if d.isOpaque then [[n, n]] else []) ++
    d.fields.map (fun f => [n, f.name]) ++
    d.variants.flatMap fun v =>
      [n, v.name] :: v.fields.map fun f => [n, v.name, f.name]) ++
  (bounds ++ ["Run"]).map (fun n => [n]) ++
  functions.flatMap fun f =>
    [f.name] :: (Modules.genericBinders f.header.generics ++
      f.header.params.map (·.name) ++ f.rangeNames).map fun x => [f.name, x]

def moduleNames : List (String × Modules.Domain) :=
  (nominals.map fun (n, _) => (n, .typeName)) ++ [("Run", .typeName)] ++
  functions.map fun f => (f.name, .callable)

end Prelude

/-- All module judgments use the same declarations. -/
def Modules.Params.prel (_ : Modules.Params) := Prelude.moduleNames

end Kernel
