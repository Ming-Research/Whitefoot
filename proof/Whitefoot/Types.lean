module

public import Whitefoot.Modules.View

/-!
# Types and declarations (part L3)

The types of chapter 6 of the specification and the declarations they name. A type is
a primitive, a nominal type named by its declaration with its type, const and
function arguments, a type parameter, or the referent of a reference kind, the run a
`&[T]` or a `&Run<T>` names. Every nominal type, a program's own, a prelude
opaque struct such as `Box` or a host module's opaque struct such as
`std::time::Clock`, is `Ty.named` of its declaration, so a rule reads its
modifier and fields alike.

A declaration is held as what chapter 6's rules read of it: its kind, its
modifier (`nocopy` or `nodrop`), whether it is opaque, its type parameters'
bounds, its fields and its variants. A program's own declarations are
elaborated from what its records write (`elaborate` in `Declarations.lean`,
TYPE-2, FN-2 and TYPE-6); the prelude's and the host modules' declarations
are fixed data here
(`Prelude.decls`, `Host.decls`): appendix A's fence (PRE-1, part L13) and
appendix B's records (PRE-2, part L6) state them, and those parts mark them.
`lake exe theorems` checks each one's modifier, type parameters' bounds and
number of const parameters against its declaration line in the appendices
(`Theorems.lean`).
-/

@[expose] public section


namespace Kernel

-- spec FN-2 5a5edd6e82be8691
-- spec FN-2 f8dc190fe9540f52
/-- A type parameter's bound, as a capability filter: what an argument must be
able to do and what the bound grants the body [FN-2]. No bound requires and
grants nothing, so its parameter is linear at the symbolic instance; `drop`
requires and grants drop; `copy` copy and drop; `int` and `float` admit only
the integer or the float types and parameters so bounded, and grant copy and
drop; `eq` admits only equality types and grants copy and drop. A type
parameter has the capabilities its bound grants (`boundOf` and the cells of
`PropertyTable.lean`). -/
inductive Bound where
  | none
  | drop
  | copy
  | int
  | eq
  | float
  deriving DecidableEq, Repr

namespace Bound

-- spec PRE-1 12ac40598d6944af
/-- Whether every argument the bound admits has copy: `copy` asks for it, and
`Int`, `Eq` and `Float` admit only copy types. -/
def grantsCopy : Bound → Bool
  | .copy | .int | .eq | .float => true
  | _ => false

/-- Whether every argument the bound admits has drop; copy implies drop. -/
def grantsDrop : Bound → Bool
  | .none => false
  | _ => true

/-- Whether every argument the bound admits is an equality type [OP-16]. -/
def grantsEq : Bound → Bool
  | .int | .eq => true
  | _ => false

end Bound

/-- A declaration's identity: one of the prelude, one of a host module, by its
full path, or one of the program's own, by its module and its name. The
three never compete, so a program's own declaration cannot stand in for a
prelude one, and two modules' declarations of one spelling are two
declarations. -/
inductive DeclId where
  | prelude (name : String)
  | host (path : String)
  | program (m : Modules.ModId) (name : String)
  deriving DecidableEq, Repr

-- spec CONST-1 afec5bc5d48c3685
/-- A const argument: a number, the enclosing declaration's `k`-th const
parameter, a named const the model holds by its name, or one operation over
two const arguments, its operator's spelling with any mode word [CONST-1].
Two symbolic ones are one argument exactly when their operation and ordered
terms are identical: no commutation, folding or reassociation. -/
inductive CArg where
  | lit (n : Nat)
  | param (k : Nat)
  | named (name : String)
  | op (o : String) (a b : CArg)
  deriving DecidableEq, Repr

mutual
/-- A type. `int bits signed` and `float bits` are the primitives of 8 to 64
bits; `named d targs cargs fargs` is a nominal type at its type, const and
function arguments [FN-2], a storage shape written without its const argument
being the form whose capacity its construction gives it; `param k` is the `k`-th type parameter of
the enclosing declaration; `run paged elem` is the run a `&[T]` (`paged =
false`) or a `&Run<T>` names, which no value has: it is only the referent of a
reference [TYPE-8].

The three lists keep the order of their own kind. The order between kinds is
the declaration's header, so it is no part of the type. -/
inductive Ty where
  | int (bits : Nat) (signed : Bool)
  | float (bits : Nat)
  | unit
  | named (d : DeclId) (targs : List Ty) (cargs : List CArg) (fargs : List FnTy)
  | param (k : Nat)
  | run (paged : Bool) (elem : Ty)
  deriving Repr, Inhabited

/-- A function argument inside a nominal type: the `k`-th function parameter
of the enclosing declaration, or a function with its own complete type, const
and function arguments [FN-3]. -/
inductive FnTy where
  | param (k : Nat)
  | fn (r : Modules.DeclRef) (targs : List Ty) (cargs : List CArg) (fargs : List FnTy)
  deriving Repr, Inhabited
end

mutual
/-- Whether two types are the same type, constructor by constructor. Lean's
`DecidableEq` deriving does not cover a nested inductive, so `==` on types is
this function. -/
def Ty.beq : Ty → Ty → Bool
  | .int b s, .int b' s' => b == b' && s == s'
  | .float b, .float b' => b == b'
  | .unit, .unit => true
  | .named d ts cs fs, .named d' ts' cs' fs' =>
    d == d' && Ty.beqList ts ts' && cs == cs' && FnTy.beqList fs fs'
  | .param k, .param k' => k == k'
  | .run p e, .run p' e' => p == p' && Ty.beq e e'
  | _, _ => false
termination_by structural t => t

/-- `Ty.beq` over two lists, pairwise. -/
def Ty.beqList : List Ty → List Ty → Bool
  | [], [] => true
  | t :: ts, u :: us => Ty.beq t u && Ty.beqList ts us
  | _, _ => false
termination_by structural ts => ts

/-- Whether two function arguments are the same function at the same
arguments, or the same parameter. -/
def FnTy.beq : FnTy → FnTy → Bool
  | .param k, .param k' => k == k'
  | .fn r ts cs fs, .fn r' ts' cs' fs' =>
    r == r' && Ty.beqList ts ts' && cs == cs' && FnTy.beqList fs fs'
  | _, _ => false
termination_by structural f => f

def FnTy.beqList : List FnTy → List FnTy → Bool
  | [], [] => true
  | f :: fs, g :: gs => FnTy.beq f g && FnTy.beqList fs gs
  | _, _ => false
termination_by structural fs => fs
end

instance : BEq Ty := ⟨Ty.beq⟩
instance : BEq FnTy := ⟨FnTy.beq⟩

/-- A field of a struct or a payload field of a variant. `reads` is whether
its declared type reads in full: where it does not, `ty` is a stand-in no use
of the field is compared with. -/
structure Field where
  name : String
  ty : Ty
  readonly : Bool := false
  reads : Bool := true
  deriving Repr

/-- A variant of an enum and its payload fields. -/
structure Variant where
  name : String
  fields : List Field := []
  deriving Repr

/-- Whether a declaration is a struct or an enum. -/
inductive DeclKind where
  | struct
  | enum
  deriving DecidableEq, Repr

/-- A declaration, as chapter 6's rules read it. `changes` and
`settles` are a host opaque struct's cells in its module's table of the
columns Changes by itself and Settles once (PRE-2); each is `false` for every
other declaration. -/
structure Decl where
  kind : DeclKind := .struct
  isOpaque : Bool := false
  modifier : Modifier := .none
  tparams : List Bound := []
  cparams : Nat := 0
  /-- The number of its function parameters after FN-3's expansion. -/
  fparams : Nat := 0
  fields : List Field := []
  variants : List Variant := []
  changes : Bool := false
  settles : Bool := false
  deriving Repr

/-- Every field of a declaration: a struct's fields, or every payload field of
every variant of an enum, in variant and field order. -/
def Decl.allFields (d : Decl) : List Field :=
  d.fields ++ d.variants.flatMap (·.fields)

/-- A tag indexes this order in machine values. PRE-1 declares True first,
while the truth value of False is zero. Diagnostics still use the written
order in `variants`. A source enum keeps its order regardless of its name. -/
def Decl.variantsByTag (d : Decl) : DeclId → List Variant
  | .prelude "Bool" => d.variants.reverse
  | _ => d.variants

theorem Decl.mem_variantsByTag {d : Decl} {id : DeclId} {v : Variant}
    (h : v ∈ d.variantsByTag id) : v ∈ d.variants := by
  unfold variantsByTag at h
  split at h
  · exact List.mem_reverse.mp h
  · exact h

namespace CArg

/-- An operation over two values, exactly over the integers: the five bare
arithmetic spellings, a zero divisor having none. -/
def evalOp (o : String) (a b : Nat) : Option Int :=
  match o with
  | "+" => some (a + b)
  | "-" => some ((a : Int) - b)
  | "*" => some (a * b)
  | "/" => if b == 0 then none else some (a / b)
  | "%" => if b == 0 then none else some (a % b)
  | _ => none

/-- CONST-1 checks each term before the result. Even a product of zero
can contain a literal outside the range of `u64`. -/
def foldOp (o : String) (a b : Nat) : Option Nat :=
  if a < 2 ^ 64 ∧ b < 2 ^ 64 then
    (evalOp o a b).bind fun v =>
      if 0 ≤ v ∧ v < 2 ^ 64 then some v.toNat else none
  else none

/-- Replace the enclosing declaration's const parameters by `ρ`. Keep
failed operations with their substituted operands for CONST-1 to report. -/
def subst (ρ : List CArg) : CArg → CArg
  | .lit n => .lit n
  | .param k => ρ.getD k (.param k)
  | .named s => .named s
  | .op o a b =>
    match subst ρ a, subst ρ b with
    | .lit x, .lit y =>
      match foldOp o x y with
      | some v => .lit v
      | none => .op o (.lit x) (.lit y)
    | a', b' => .op o a' b'

/-- A const argument's spelling. -/
def text : CArg → String
  | .lit n => toString n
  | .param k => s!"N{k}"
  | .named s => s
  | .op o a b => s!"{text a} {o} {text b}"

end CArg

mutual
/-- A type with the enclosing declaration's type parameters replaced by `σ`,
its const parameters by `ρ` and its function parameters by `φ`: a type read
at a form's arguments. -/
def Ty.subst (σ : List Ty) (ρ : List CArg) (φ : List FnTy) : Ty → Ty
  | .param k => σ.getD k (.param k)
  | .named d ts cs fs =>
    .named d (Ty.substList σ ρ φ ts) (cs.map (CArg.subst ρ)) (FnTy.substList σ ρ φ fs)
  | .run p e => .run p (Ty.subst σ ρ φ e)
  | .int b s => .int b s
  | .float b => .float b
  | .unit => .unit

/-- `Ty.subst` over a list. -/
def Ty.substList (σ : List Ty) (ρ : List CArg) (φ : List FnTy) : List Ty → List Ty
  | [] => []
  | t :: ts => Ty.subst σ ρ φ t :: Ty.substList σ ρ φ ts

/-- The same substitution inside a function argument. -/
def FnTy.subst (σ : List Ty) (ρ : List CArg) (φ : List FnTy) : FnTy → FnTy
  | .param k => φ.getD k (.param k)
  | .fn r ts cs fs =>
    .fn r (Ty.substList σ ρ φ ts) (cs.map (CArg.subst ρ)) (FnTy.substList σ ρ φ fs)

/-- `FnTy.subst` over a list. -/
def FnTy.substList (σ : List Ty) (ρ : List CArg) (φ : List FnTy) : List FnTy → List FnTy
  | [] => []
  | f :: fs => FnTy.subst σ ρ φ f :: FnTy.substList σ ρ φ fs
end

mutual
/-- The nesting depth of a type's own type arguments. A function argument
has no part a value of the type holds, so it adds no depth. -/
def Ty.depth : Ty → Nat
  | .named _ ts _ _ => Ty.depthList ts + 1
  | .run _ e => Ty.depth e + 1
  | _ => 1

/-- The greatest depth of a list of types. -/
def Ty.depthList : List Ty → Nat
  | [] => 0
  | t :: ts => max (Ty.depth t) (Ty.depthList ts)
end

mutual
/-- Each nominal type a type names, at any depth of its type arguments, with
its numbers of type and const arguments. A nominal written inside a function
argument is judged at its own written use. -/
def Ty.namedIn : Ty → List (DeclId × Nat × Nat)
  | .named d ts cs _ => (d, ts.length, cs.length) :: Ty.namedInList ts
  | .run _ e => Ty.namedIn e
  | _ => []

/-- `Ty.namedIn` over a list. -/
def Ty.namedInList : List Ty → List (DeclId × Nat × Nat)
  | [] => []
  | t :: ts => Ty.namedIn t ++ Ty.namedInList ts
end

mutual
/-- The type parameters a type names, at any depth of its type arguments. -/
def Ty.paramsIn : Ty → List Nat
  | .param k => [k]
  | .named _ ts _ _ => Ty.paramsInList ts
  | .run _ e => Ty.paramsIn e
  | _ => []

/-- `Ty.paramsIn` over a list. -/
def Ty.paramsInList : List Ty → List Nat
  | [] => []
  | t :: ts => Ty.paramsIn t ++ Ty.paramsInList ts
end

/-- The declarations a program's types may name: the prelude's, the host
modules' and the program's own. -/
structure Inventory where
  decls : List (DeclId × Decl)

namespace Inventory

/-- The declaration of an identity. -/
def find? (inv : Inventory) (d : DeclId) : Option Decl :=
  (inv.decls.find? (·.1 == d)).map (·.2)

/-- The declaration a nominal type names. -/
def declOf (inv : Inventory) : Ty → Option Decl
  | .named d _ _ _ => inv.find? d
  | _ => none

/-- The variant names a relation compares with the tag of a value. -/
def variantNames (inv : Inventory) : Ty → Option (List String)
  | .named id _ _ _ => (inv.find? id).map fun d => (d.variantsByTag id).map (·.name)
  | _ => none

/-- The modifier of the declaration a type names; `none` for a type that names
no declaration. -/
def modifierOf (inv : Inventory) (t : Ty) : Modifier :=
  ((inv.declOf t).map (·.modifier)).getD .none

-- spec FN-2 ed2e6a6162ada269
/-- Every nominal type a type names is declared and applied to as many type
arguments as its declaration has type parameters, and to no const argument or
as many as it has const parameters: what FN-2's condition 1 gives every type
a program writes, a form written without its const argument being the one
whose capacity its construction gives it (TYPE-12). -/
def Applies (inv : Inventory) (t : Ty) : Prop :=
  ∀ x ∈ t.namedIn, ∃ decl, inv.find? x.1 = some decl ∧ decl.tparams.length = x.2.1 ∧
    (x.2.2 = 0 ∨ x.2.2 = decl.cparams)

/-- A well-formed inventory: no identity is declared twice, and every type a
field writes is applied as its declarations ask (`Applies`) and names only
the declaration's own type parameters. -/
def WellFormed (inv : Inventory) : Prop :=
  (inv.decls.map (·.1)).Pairwise (· ≠ ·) ∧
    ∀ d decl, (d, decl) ∈ inv.decls → ∀ f ∈ decl.allFields,
      inv.Applies f.ty ∧ ∀ k ∈ f.ty.paramsIn, k < decl.tparams.length

/-- The greatest depth of a field's type among the declarations. -/
def fieldDepth (inv : Inventory) : Nat :=
  inv.decls.foldl (fun m (_, decl) => decl.allFields.foldl (fun m f => max m f.ty.depth) m) 0

end Inventory

/-- `u64`. -/
def Ty.u64 : Ty := .int 64 false

/-- `u8`. -/
def Ty.u8 : Ty := .int 8 false

/-- A prelude type at its type arguments, written without const arguments. No
prelude nominal has a function parameter [PRE-1]. -/
def Ty.prelude (name : String) (targs : List Ty := []) (cargs : List CArg := []) : Ty :=
  .named (.prelude name) targs cargs []

/-- The prelude's `Bool`. -/
def Ty.bool : Ty := Ty.prelude "Bool"

/-- The prelude's `Option<T>`. -/
def Ty.option (t : Ty) : Ty := Ty.prelude "Option" [t]

/-- The prelude's `Entries<V>`, the entries a key set selects in a map. -/
def Ty.entries (t : Ty) : Ty := Ty.prelude "Entries" [t]

/-- A readonly measure field of type `u64`. -/
def measureField (name : String) : Field := { name, ty := Ty.u64, readonly := true }

namespace Prelude

-- spec PRE-1 c1a962489c0554c3
-- spec PRE-1 286039ff24f683c5
-- spec PRE-1 07d08d2f3fa3f3f8
-- spec PRE-1 af63f04c86020e88
-- spec PRE-1 446c10ec41bf671b
-- spec PRE-1 931228e866a5848f
-- spec PRE-1 3c7bd702d4610ab0
-- spec PRE-1 a894813677707237
-- spec PRE-1 ad7ab2b1180fc6d0
-- spec PRE-1 34a65ed88c92747b
-- spec PRE-1 5d49bfab20f3758b
-- spec PRE-1 76cf477a22294c50
-- spec PRE-1 e987c31356bd73cd
-- spec PRE-1 2941dbb8b7399898
-- spec PRE-1 fb1677161fffcdd1
-- spec PRE-1 6156a3eb5fa2a790
-- spec PRE-1 5002ad7e4e8378f8
-- spec PRE-1 a5826701026dfe07
-- spec PRE-1 212b18f502ab88e0
-- spec PRE-1 cd8d07611bd06bcf
-- spec PRE-1 7b0f59224ee020a0
-- spec PRE-1 59a6eddca2a5399b
-- spec PRE-1 c9721244d28eaf01
-- spec PRE-1 ba4bd305c2e8cebb
-- spec PRE-1 beb2fa4d7e65f5c8
-- spec PRE-1 e121aeba74da3314
-- spec PRE-1 50773538a20fe239
-- spec PRE-1 4b635a9f025cbb36
-- spec PRE-1 724be22c7cfa628f
-- spec PRE-1 522b42f09b549c14
-- spec PRE-1 ee54b0f4d0dab7d3
-- spec PRE-1 0b702c14fb86810b
-- spec PRE-1 2f0e59cce085ce69
-- spec PRE-1 86635385b7d725f6
-- spec PRE-1 dc4b61a09b58b7d9
-- spec PRE-1 6f3d74e8afc0d856
-- spec PRE-1 8714a123efc1393a
-- spec PRE-1 c2468b9cfa5b6504
-- spec PRE-1 a3de3e2191f35806
-- spec PRE-1 69ee07fc842d7270
-- spec PRE-1 0dec7d5d5a3c4a2c
-- spec PRE-1 40e5c97a93b8ef7e
-- spec PRE-1 c5b24b5e26c98817
-- spec PRE-1 cc75bcdcf63fde80
-- spec PRE-1 923add7a0d7d36c0
/-- The prelude's opaque structs and enums as appendix A declares them. -/
def decls : List (DeclId × Decl) :=
  let t0 := Ty.param 0
  let t1 := Ty.param 1
  [ (.prelude "Array",
      { isOpaque := true, tparams := [.none], cparams := 1,
        fields := [measureField "len"] }),
    (.prelude "Slots",
      { isOpaque := true, modifier := .nocopy, tparams := [.none], cparams := 1,
        fields := [measureField "len", measureField "cap"] }),
    (.prelude "Ring",
      { isOpaque := true, modifier := .nocopy, tparams := [.none], cparams := 1,
        fields := [measureField "len", measureField "cap", measureField "head"] }),
    (.prelude "Segments",
      { isOpaque := true, modifier := .nocopy, tparams := [.none],
        fields := [measureField "len"] }),
    (.prelude "Paged",
      { isOpaque := true, modifier := .nocopy, tparams := [.none],
        fields := [measureField "len", measureField "cap"] }),
    (.prelude "Box",
      { isOpaque := true, modifier := .nocopy, tparams := [.none],
        fields := [{ name := "inner", ty := t0 }] }),
    (.prelude "Shared", { isOpaque := true, modifier := .nocopy, tparams := [.none] }),
    (.prelude "SharedRead", { isOpaque := true, modifier := .nocopy, tparams := [.drop] }),
    (.prelude "Frozen",
      { isOpaque := true, modifier := .nocopy, tparams := [.drop],
        fields := [{ name := "inner", ty := t0, readonly := true }] }),
    (.prelude "ConcurrentHashMap", { isOpaque := true, modifier := .nocopy, tparams := [.drop] }),
    (.prelude "KeySet",
      { isOpaque := true, modifier := .nocopy,
        fields := [measureField "len", measureField "bytes"] }),
    (.prelude "Entries",
      { isOpaque := true, modifier := .nocopy, tparams := [.drop],
        fields := [measureField "len"] }),
    (.prelude "DecisionCell", { isOpaque := true, modifier := .nocopy }),
    (.prelude "Bool", { kind := .enum, variants := [{ name := "True" }, { name := "False" }] }),
    (.prelude "Option",
      { kind := .enum, tparams := [.none],
        variants := [{ name := "None" }, { name := "Some", fields := [{ name := "value", ty := t0 }] }] }),
    (.prelude "Result",
      { kind := .enum, tparams := [.none, .none],
        variants := [{ name := "Ok", fields := [{ name := "value", ty := t0 }] },
          { name := "Err", fields := [{ name := "error", ty := t1 }] }] }),
    (.prelude "Overflow", { kind := .enum, variants := [{ name := "Overflow" }] }),
    (.prelude "DivError",
      { kind := .enum,
        variants := [{ name := "DivideByZero" }, { name := "DivOverflow" }] }),
    (.prelude "NarrowError", { kind := .enum, variants := [{ name := "NarrowError" }] }),
    (.prelude "ScanStep",
      { kind := .enum,
        variants := [{ name := "Next", fields := [{ name := "next", ty := Ty.u64 }] },
          { name := "Needs", fields := [{ name := "bytes", ty := Ty.u64 }] }] }),
    (.prelude "DecisionState",
      { kind := .enum,
        variants := [{ name := "Open" }, { name := "Written" }, { name := "Killed" }] }) ]

/-- The names of the prelude's opaque structs, which the type property table
names row by row. -/
def opaqueNames : List String :=
  ["Array", "Slots", "Ring", "Segments", "Paged", "Box", "Shared", "SharedRead", "Frozen",
    "ConcurrentHashMap", "KeySet", "Entries", "DecisionCell"]

end Prelude

namespace Host

/-- A fieldless host opaque struct with its modifier and its cell of the
column Changes by itself. -/
def handle (modifier : Modifier) (changes : Bool := false) : Decl :=
  { isOpaque := true, modifier, changes }

/-- The host modules' opaque structs as appendix B's records declare them,
with each one's cells in its module's table of Changes by itself and Settles
once. -/
def decls : List (DeclId × Decl) :=
  [ (.host "std::time::Clock", handle .nocopy true),
    (.host "std::time::WallClock", handle .nocopy true),
    (.host "std::time::Instant", { isOpaque := true, fields := [{ name := "ticks", ty := Ty.u64 }] }),
    (.host "std::time::CancelSource",
      { isOpaque := true,
        fields := [{ name := "state", ty := Ty.prelude "Shared" [.named (.host "std::time::CancelState") [] [] []] }] }),
    (.host "std::time::CancelWatch",
      { isOpaque := true,
        fields := [{ name := "state", ty := Ty.prelude "SharedRead" [.named (.host "std::time::CancelState") [] [] []] }] }),
    (.host "std::time::CancelState",
      { isOpaque := true, modifier := .nocopy, settles := true, fields := [{ name := "fired", ty := Ty.bool }] }),
    (.host "std::io::HandleFactory", handle .nocopy true),
    (.host "std::io::OutputStream", handle .nocopy),
    (.host "std::io::InputStream", handle .nocopy),
    (.host "std::text::Args", handle .nocopy),
    (.host "std::text::HostString", handle .nocopy),
    (.host "std::fs::RelativePath", handle .nocopy),
    (.host "std::fs::DirectoryRead", handle .nodrop),
    (.host "std::fs::DirectoryWrite", handle .nodrop),
    (.host "std::fs::ReadFile", handle .nodrop),
    (.host "std::fs::WriteFile", handle .nodrop),
    (.host "std::fs::DirectorySource", handle .nodrop),
    (.host "std::fs::HostPaths", handle .nocopy),
    (.host "std::net::SocketAddress", handle .nocopy),
    (.host "std::net::TcpListener", handle .nodrop),
    (.host "std::net::TcpReceive", handle .nodrop),
    (.host "std::net::TcpSend", handle .nodrop),
    (.host "std::process::ExitStatus", handle .nocopy),
    (.host "std::process::StopSignals", handle .nocopy),
    (.host "std::process::StopListener", handle .nodrop),
    (.host "std::process::MemoryMeter", handle .nocopy true),
    (.host "std::process::ProcessExit", handle .nocopy) ]

end Host

/-- The module of a source bundle [PROG-2]. -/
def bundleModule : Modules.ModId := ⟨[], []⟩

/-- The inventory of a source bundle whose own declarations are `own`: the
prelude's, the host modules' and the bundle module's. -/
def Inventory.of (own : List (String × Decl)) : Inventory :=
  ⟨Prelude.decls ++ Host.decls ++ own.map fun (n, d) => (DeclId.program bundleModule n, d)⟩

end Kernel
