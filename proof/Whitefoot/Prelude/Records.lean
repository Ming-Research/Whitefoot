module

public meta import Whitefoot.Prelude.Read
public import Whitefoot.Literal
public import Whitefoot.Prelude.Read

/-! # The closed PRE-1 inventory

Materialize the grammar reader's output at elaboration. Clients see literal
declarations. The syntax check separately reads the current appendix. -/

@[expose] public section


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

-- spec PRE-1 f500030fc1c3400d
-- spec PRE-1 bf2ee4de82366895
-- spec PRE-1 d89438944cf12ced
-- spec PRE-1 d6236fa1eb4441f9
-- spec PRE-1 08e00507b57efa29
-- spec PRE-1 4660fe3dafaa1f03
-- spec PRE-1 ceed997c66845391
-- spec PRE-1 a4c1cd3a043badae
-- spec PRE-1 7458369240e3af7b
-- spec PRE-1 8ff6347e6832a772
def group0 := lit% (chunk 0 (some 4))
-- spec PRE-1 5d2c551282657a5f
-- spec PRE-1 47d4cb0b178e3afc
-- spec PRE-1 bd7d6489a9c55dd1
-- spec PRE-1 9d3dbfb571ce023c
-- spec PRE-1 ae1a56dd9857cd05
-- spec PRE-1 afe2944c10a51f3d
-- spec PRE-1 628ca96f7d1a4c28
-- spec PRE-1 c276fe3319d89036
-- spec PRE-1 9081c7f78bc95e93
-- spec PRE-1 f2e5a8a46a8b33e4
-- spec PRE-1 9e7f2070d052914c
-- spec PRE-1 bcd37635acf4153c
def group1 := lit% (chunk 4 (some 4))
-- spec PRE-1 65a709d9db85338e
-- spec PRE-1 8c970f1914398730
-- spec PRE-1 c590444a989c759a
-- spec PRE-1 63fd60fdf4929dc5
-- spec PRE-1 22c87563b64844ec
-- spec PRE-1 299bcc596ebcf7ff
-- spec PRE-1 a9f799514b06d7c0
def group2 := lit% (chunk 8 (some 4))
-- spec PRE-1 73c3a875aa056ed2
-- spec PRE-1 34041082705efc77
-- spec PRE-1 d491e9326f5ef908
-- spec PRE-1 180447965377730a
-- spec PRE-1 57068acb62ff0878
-- spec PRE-1 9225ae2fda66a4a8
-- spec PRE-1 46755f547cb253fb
-- spec PRE-1 1baf2fc58af106d3
-- spec PRE-1 1819e8addfb7123f
-- spec PRE-1 bdfe407bed9ba26b
-- spec PRE-1 a7adfd6f7b60eea4
-- spec PRE-1 787a21ed9afa88a1
def group3 := lit% (chunk 12 (some 4))
-- spec PRE-1 243db2ed3568dac2
-- spec PRE-1 5cd84be8853f8f49
-- spec PRE-1 7730e386c6219d74
-- spec PRE-1 f1cbb51e64f23447
-- spec PRE-1 70291ed4ba6f335e
-- spec PRE-1 552b11af521a3d03
-- spec PRE-1 74429d8e264eab65
-- spec PRE-1 5083a607a98eaab0
-- spec PRE-1 aff043001373d7b4
-- spec PRE-1 2ff670994a212272
-- spec PRE-1 dbccb051c6f10320
def group4 := lit% (chunk 16 (some 4))
-- spec PRE-1 6ed10d35cb76b277
-- spec PRE-1 5df84e6532b9bfc8
-- spec PRE-1 109805f5135c5176
-- spec PRE-1 8142d12ec83ac482
-- spec PRE-1 449618e015883ca4
-- spec PRE-1 4220484323a2ebae
-- spec PRE-1 a0c9b96950324126
-- spec PRE-1 6707c1b9c373b54d
def group5 := lit% (chunk 20 (some 4))
-- spec PRE-1 3caf7e886903eca5
-- spec PRE-1 e9f458994521e6dd
-- spec PRE-1 12bd3480e767aacc
-- spec PRE-1 36e7103d74168d3a
def group6 := lit% (chunk 24 (some 4))
-- spec PRE-1 dadae6009fb07b72
-- spec PRE-1 ca0c1a86995f78f8
-- spec PRE-1 f949e898e5510f3a
-- spec PRE-1 36ea3fd584d26bdf
def group7 := lit% (chunk 28 (some 4))
-- spec PRE-1 7180c9fcbc7bec2d
-- spec PRE-1 823f1edc5daa05db
-- spec PRE-1 dac4522e36e4f0cd
-- spec PRE-1 f34b35b905939933
-- spec PRE-1 7e0bcaa50fbb44ff
-- spec PRE-1 e3a9305e038fb0cc
-- spec PRE-1 b2beee5a8387d718
def group8 := lit% (chunk 32 (some 4))
-- spec PRE-1 e584eb47eb2fd948
-- spec PRE-1 b2589fa0ec621f01
-- spec PRE-1 3531d96c1a366ab8
-- spec PRE-1 69308477308271c1
-- spec PRE-1 a94dd2aaaf2de67d
-- spec PRE-1 44572995930eb6a9
-- spec PRE-1 d1c4c0cbe33d616b
-- spec PRE-1 865d279399d8ee03
-- spec PRE-1 a2d0a9ba5159cee7
def group9 := lit% (chunk 36 (some 4))
-- spec PRE-1 629f397f383e3610
-- spec PRE-1 4dacd7c600521683
-- spec PRE-1 04c7a82a0a586376
-- spec PRE-1 183484c0aa4ae52c
def group10 := lit% (chunk 40 (some 4))
-- spec PRE-1 66904a0816c9301e
-- spec PRE-1 67838dad6bd6417c
-- spec PRE-1 7b080d0cc2e73092
def group11 := lit% (chunk 44)

def parsed := [group0, group1, group2, group3, group4, group5, group6, group7, group8, group9, group10, group11].mapM id

-- spec PRE-1 ca8f153141957d29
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
    let byTag := d.variantsByTag (.prelude owner)
    d.variants.zipIdx.map fun (v, i) =>
      { owner, decl := d, ordinal := i, variant := v, tag := byTag.findIdx (·.name == v.name) }

def constructor? (n : String) : Option Constructor :=
  constructors.find? (·.variant.name == n)

/-- ERR-3 reads the same two discriminants that construction writes. -/
def okTag : Nat := ((constructor? "Ok").get (by decide +kernel)).tag
def errTag : Nat := ((constructor? "Err").get (by decide +kernel)).tag

def bounds := ["Int", "Float", "Eq"]

-- spec PRE-1 b67798d4f8835f3f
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

-- spec PRE-1 731706c22876c655
-- spec PRE-1 e0ea54e3c259ec89
def moduleNames : List (String × Modules.Domain) :=
  (nominals.map fun (n, _) => (n, .typeName)) ++ [("Run", .typeName)] ++
  functions.map fun f => (f.name, .callable)

end Prelude

/-- All module judgments use the same declarations. -/
def Modules.Params.prel (_ : Modules.Params) := Prelude.moduleNames

end Kernel
