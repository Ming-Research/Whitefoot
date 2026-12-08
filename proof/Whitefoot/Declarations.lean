import Whitefoot.Names
import Whitefoot.Layout

/-!
# Declarations and written types (part L3)

TYPE-1's primitive types, the identity of a declaration a lookup finds, the
elaboration of a written type (`TyW`) to a type (`Ty`) through TYPE-6's
lookup, the elaboration of a written struct or enum declaration to the
`Decl` the type property table reads, TYPE-2's layout cycle, TYPE-3's and
TYPE-4's statements, and TYPE-8's reference kinds. A program's inventory of
declarations (`Inventory.ofProgram`) is the prelude's and the host modules'
fixed data and the elaboration of every struct and enum its modules write,
each by its module and its name, so two modules' declarations of one
spelling are two types.
-/

namespace Kernel

open Modules (genericBinders Program ModId FileId DeclView Site Rejection StmtW StmtKind Generic Param TyW WTok ConstW CTerm
  Target DeclRef FieldView TyRef TyTok)

/-! ## TYPE-1 -/

-- spec TYPE-1 896476eec6bfbe9b
-- spec TYPE-1 f328fd31def7aad0
-- spec TYPE-1 6bf4f74ddd3317ce
-- spec TYPE-1 0f6cb1b6aa92c19a
-- spec TYPE-1 8066fe1de94260ec
-- spec TYPE-1 8b523b90800dee63
-- spec TYPE-1 ae52d8c2116535bf
-- spec TYPE-1 f6233abc1ba78dd7
-- spec TYPE-1 950c3a74eedc1321
-- spec TYPE-1 c0fa9bf30f18d98d
-- spec TYPE-1 5f4b06be14183a91
-- spec TYPE-1 ceb44e9d0d60363b
/-- The primitive types: each production keyword with its class and its
width in bits. `lake exe theorems` checks each cell against TYPE-1's table. -/
def primitiveTable : List (String × String × Option Nat) :=
  [("i8", "signed integer", some 8), ("i16", "signed integer", some 16), ("i32", "signed integer", some 32),
   ("i64", "signed integer", some 64), ("u8", "unsigned integer", some 8), ("u16", "unsigned integer", some 16),
   ("u32", "unsigned integer", some 32), ("u64", "unsigned integer", some 64), ("f32", "float", some 32),
   ("f64", "float", some 64), ("unit", "unit", none)]

-- spec TYPE-1 eddc7b9ad77ffe7e
-- spec TYPE-1 71283825094c44e8
/-- The type a primitive keyword names, by its row of the table. The
truth-value type and the prelude's other enums are prelude declarations,
named as nominal types, and no keyword names them. -/
def primTy (kw : String) : Option Ty :=
  (primitiveTable.find? (·.1 == kw)).bind fun x =>
    match x.2.1, x.2.2 with
    | "signed integer", some b => some (.int b true)
    | "unsigned integer", some b => some (.int b false)
    | "float", some b => some (.float b)
    | "unit", none => some .unit
    | _, _ => none

-- spec TYPE-1 22693ddc23de99c1
/-- An integer type is a primitive type of a signed or an unsigned integer
class, and a float type one of the float class; their ranges and formats are
their rows of the operation table (OP-17, part L5). -/
def Ty.isInteger : Ty → Bool
  | .int _ _ => true
  | _ => false

def Ty.isFloat : Ty → Bool
  | .float _ => true
  | _ => false

/-! ## Identities and spellings -/

/-- A declaration identity's text: a prelude declaration's name, a host
declaration's path, or a program declaration's module and name. -/
def DeclId.text : DeclId → String
  | .prelude n => n
  | .host p => p
  | .program m n => (DeclRef.decl m n).text

-- spec TYPE-3 e15406e1f140a293
-- spec TYPE-3 d9998b392c72fcdb
mutual
/-- A type's one canonical spelling. A capability modifier or bound is no
part of it: two instances of one nominal have one name whatever their
declaration's modifier, and a capability is read from the type's row
(TYPE-12). -/
def Ty.text : Ty → String
  | .int b true => s!"i{b}"
  | .int b false => s!"u{b}"
  | .float b => s!"f{b}"
  | .unit => "unit"
  | .param k => s!"T{k}"
  | .run false e => s!"[{Ty.text e}]"
  | .run true e => s!"Run<{Ty.text e}>"
  | .named d [] [] => d.text
  | .named d ts cs => s!"{d.text}<{", ".intercalate (Ty.textList ts ++ cs.map CArg.text)}>"

def Ty.textList : List Ty → List String
  | [] => []
  | t :: ts => Ty.text t :: Ty.textList ts
end

/-- The identity a lookup's target names: a prelude declaration, a host
module's declaration by its path, or a program's own declaration by its
module and name. -/
def DeclId.ofRef (r : DeclRef) : DeclId :=
  match r with
  | .prel n => .prelude n
  | .decl m n =>
    let path := "std::" ++ "::".intercalate (m.path ++ [n])
    if (Host.decls.map (·.1)).contains (.host path) then .host path else .program bundleModule n

/-! ## Elaboration of written types -/

/-- An argument of a nominal type: a type or a const argument. -/
inductive TArg where
  | ty (t : Ty)
  | c (a : CArg)
  deriving Repr

/-- The index of a declaration's type parameter of a spelling among its type
parameters, and of a const parameter among its const parameters: a type
parameter is `Ty.param k`, a const parameter `CArg.param k`, each counted
in its own sequence. -/
def typeParamIndex (d : DeclView) (name : String) : Nat :=
  (genericBinders (d.header.generics.filter fun g => g.kind == "" || g.kind == "interface")).findIdx (· == name)

def constParamIndex (d : DeclView) (name : String) : Nat :=
  ((d.header.generics.filter (·.kind == "const")).map (·.name)).findIdx (· == name)

/-- The value of a named const whose written value is one integer literal,
as a const argument reads it. -/
def namedConstValue (d : DeclView) : Option Nat :=
  match d.cvalue with
  | [.num n _] => if n ≥ 0 then some n.toNat else none
  | _ => none

-- spec CONST-1 c478af8d18eadde7
-- spec CONST-1 490d9cbe41a825ae
/-- A const argument's name: its lookup admits an in-scope const generic, an
interface's const binder or a top-level named const, and is CONST-1's. -/
def constNameUse (name : String) (pt : Point) (site : Site) : NameUse :=
  { path := ⟨.here, [name]⟩, domain := .lexical, admits := [.namedConst, .constGeneric], role := "const argument",
    rule := "CONST-1", cond := 1, point := pt, site }

-- spec TYPE-5 027c48c7588ecd40
-- spec TYPE-5 a90ae726165d1907
/-- A type name's use: it admits a primitive type, which the grammar writes
as a keyword, or an ordinary type of the nominal-type domain, and its
lookup is TYPE-5's. -/
def typeNameUse (q : Modules.Path) (pt : Point) (site : Site) : NameUse :=
  { path := q, domain := .nominal, admits := [.genericType, .nominalType], role := "type name",
    rule := "TYPE-5", cond := 1, point := pt, site }

-- spec CONST-1 c478af8d18eadde7
/-- A const argument's term: a bare decimal literal read as a `u64`, or a
name: a const generic's parameter, or a named const's value. -/
def elabCTerm (sc : Scope) (pt : Point) (site : Site) : CTerm → Except (Option Rejection) CArg
  | .num n => .ok (.lit n)
  | .name s =>
    match lookup sc (constNameUse s pt site) with
    | .error miss => .error (missRejection (constNameUse s pt site) miss)
    | .ok (.local _) => .ok (.param (constParamIndex sc.d s))
    | .ok (.target (.decl _ d) _) => .ok ((namedConstValue d).elim (CArg.named s) CArg.lit)
    | .ok _ => .ok (.named s)

/-- A const argument as written: a term, or one operation over two terms. -/
def elabConst (sc : Scope) (pt : Point) (site : Site) (c : ConstW) : Except (Option Rejection) CArg := do
  let a ← elabCTerm sc pt site c.left
  match c.op with
  | none => pure a
  | some (o, mode, r) =>
    let b ← elabCTerm sc pt site r
    pure (.op (o ++ mode) a b)

/-- The type a type name's target and arguments make: a type parameter, a
prelude or host nominal, or a program's nominal by its module and name;
the prelude name of the paged run is the referent `Run<T>`. -/
def namedTy (f : Found) (args : List TArg) (sc : Scope) : Ty :=
  let ts := args.filterMap fun | .ty t => some t | _ => none
  let cs := args.filterMap fun | .c a => some a | _ => none
  match f with
  | .local l => .param (typeParamIndex sc.d l.name)
  | .target (.decl r _) _ => .named (DeclId.ofRef r) ts cs
  | .target (.prelude "Run" _) _ => .run true (ts.headD .unit)
  | .target (.prelude n _) _ => .named (.prelude n) ts cs
  | .target _ _ => .unit

/-- Elaborate `n` arguments in prefix order, with the tokens left after
them: each a const argument, a primitive, a contiguous run, or a type name
with its own arguments. A function argument where a type is written
elaborates to nothing here; FN-2 and FN-3 judge it. -/
def elabArgs (sc : Scope) (pt : Point) (site : Site) : Nat → Nat → TyW → Except (Option Rejection) (List TArg × TyW)
  | _, 0, ts => .ok ([], ts)
  | 0, _ + 1, _ => .error none
  | _ + 1, _ + 1, [] => .error none
  | fuel + 1, n + 1, tok :: rest =>
    match tok with
    | .const c => do
      let a ← elabConst sc pt site c
      let (more, r) ← elabArgs sc pt site fuel n rest
      pure (.c a :: more, r)
    | .prim kw =>
      (match primTy kw with
       | some t => do
         let (more, r) ← elabArgs sc pt site fuel n rest
         pure (.ty t :: more, r)
       | none => .error none)
    | .run => do
      let (es, r) ← elabArgs sc pt site fuel 1 rest
      let (more, r') ← elabArgs sc pt site fuel n r
      (match es with
       | [.ty e] => pure (.ty (.run false e) :: more, r')
       | _ => .error none)
    | .name q k =>
      (match lookup sc (typeNameUse q pt site) with
       | .error miss => .error (missRejection (typeNameUse q pt site) miss)
       | .ok found => do
         let (as, r) ← elabArgs sc pt site fuel k rest
         let (more, r') ← elabArgs sc pt site fuel n r
         pure (.ty (namedTy found as sc) :: more, r'))
    | .fnArg _ _ => .error none

/-- A written type's elaboration at a point of its declaration. -/
def elabTy (sc : Scope) (pt : Point) (site : Site) (t : TyW) : Except (Option Rejection) Ty :=
  match elabArgs sc pt site (t.length + 1) 1 t with
  | .ok ([.ty ty], []) => .ok ty
  | .ok _ => .error none
  | .error e => .error e

/-- A written type's elaboration where its lookups have already been judged:
the unit type when it does not elaborate. -/
def elabTy! (sc : Scope) (pt : Point) (t : TyW) : Ty :=
  match elabTy sc pt default t with
  | .ok ty => ty
  | .error _ => .unit

/-! ## Declarations -/

-- spec FN-2 6830569b03d6a008
/-- A type parameter's bound as written: none, a capability bound `copy` or
`drop`, or a built-in bound `Int`, `Float` or `Eq` [PRE-1]. A group is no
bound and takes a position of its own [FN-3]. -/
def Bound.ofWritten : Option String → Bound
  | some "copy" => .copy
  | some "drop" => .drop
  | some "Int" => .int
  | some "Float" => .float
  | some "Eq" => .eq
  | _ => .none

/-- The bounds of a declaration's type parameters, in order, a group
introduction's binders taking its interface's bounds. -/
def boundsOf (sc : Scope) (d : DeclView) : List Bound :=
  d.header.generics.flatMap fun g =>
    if g.kind == "" then [Bound.ofWritten g.bound]
    else if g.kind == "interface" then
      match groupInterface sc.pr sc.p sc.m sc.f g with
      | some i => (i.header.generics.filter (·.kind == "")).map (Bound.ofWritten ·.bound)
      | none => []
    else []

-- spec TYPE-2 1913cf19226c03dc
-- spec TYPE-2 36737be635bb5b9a
-- spec TYPE-2 82a11cabdc2891b6
-- spec TYPE-2 3f5120d2fb252669
-- spec TYPE-2 295ad915c2692abb
/-- The nominal type a struct or enum declaration declares, as the type
property table reads it: a struct's fields in declaration order, an enum's
variants each with its payload fields, the capability modifier the
declaration carries, whether a struct is `opaque`, which fields are
`readonly`, its type parameters' bounds and its number of const
parameters. The Copy and Drop cells read the modifier (TYPE-12). -/
def elaborate (sc : Scope) (d : DeclView) : Decl :=
  let fld (x : FieldView) : Field := { name := x.name, ty := elabTy! sc none x.ty, readonly := x.readonly }
  { kind := if d.kind == .enum then .enum else .struct,
    isOpaque := d.isOpaque,
    modifier := d.modifier,
    tparams := boundsOf sc d,
    cparams := (d.header.generics.filter (·.kind == "const")).length,
    fields := (d.fields.filter (!·.payload)).map fld,
    variants := d.variants.map fun v => { name := v, fields := (d.fields.filter (·.variant == some v)).map fld } }

/-- The modules of a program's bound unit, in its module order. -/
def Modules.Program.unitModules (p : Program) : List ModId :=
  match Modules.boundUnit p with
  | .ok u => u.modules
  | _ => []

/-- Every struct and enum a program's modules write, each with the module and
record that declare it. -/
def Modules.Program.nominals (p : Program) : List (ModId × FileId × DeclView) :=
  p.unitModules.flatMap fun m => (p.recordsOf m).flatMap fun f =>
    ((p.view f).decls.filter fun d => d.kind == .struct || d.kind == .enum).map fun d => (m, f, d)

/-- A program's inventory: the prelude's and the host modules' declarations,
and each struct and enum its modules write that is not a host module's,
by its module and its name. -/
def Inventory.ofProgram (pr : Modules.Params) (l3 : L3Params) (p : Program) : Inventory :=
  ⟨Prelude.decls ++ Host.decls ++ (p.nominals.filterMap fun (m, f, d) =>
    match DeclId.ofRef (.decl m d.name) with
    | .program m' n => some (DeclId.program m' n, elaborate (Scope.of pr l3 p m f d) d)
    | _ => none)⟩

/-! ## TYPE-2 condition 4: a layout cycle -/

/-- The parts whose layout a type's Layout ceiling cell reads, with the
field each is reached through: the owned parts a cell of `fields in
sequence` or `tag then payloads` expands, each with its field's name; a
part below a cell that is a pair is not expanded. -/
def layoutFieldSteps (inv : Inventory) (t : Ty) : List (Ty × Option String) :=
  match (rowOf inv t).layout, t with
  | .fieldsInSequence, .named _ ts cs | .tagThenPayloads, .named _ ts cs =>
    match inv.declOf t with
    | some decl => decl.allFields.map fun f => (f.ty.subst ts cs, some f.name)
    | none => []
  | _, _ => (layoutStepTys inv t).map fun u => (u, none)

/-- The cycles from a nominal type back to itself through the parts its
layout reads, each the chain of types and fields after the start, within
`fuel` steps; a path never revisits a type, so each walk ends. -/
def layoutCycles (inv : Inventory) (start : Ty) : Nat → List (Ty × Option String) → Ty → List (List (Ty × Option String))
  | 0, _, _ => []
  | fuel + 1, path, t =>
    (layoutFieldSteps inv t).flatMap fun (u, fld) =>
      if u == start then [path ++ [(u, fld)]]
      else if path.any (·.1 == u) then []
      else layoutCycles inv start fuel (path ++ [(u, fld)]) u

-- spec TYPE-2 0c5789e6dd003e34
-- spec TYPE-2 bdd44ce1055b7017
-- spec TYPE-2 c94bd5c7277d39cf
-- spec TYPE-2 1a29939a3aa59b9c
/-- Whether a nominal type is among its own proper owned parts other than
below a part whose Layout ceiling cell is a pair: a chain of fields and
payload fields that reaches it from itself. It is judged at each instance:
the walk starts at the instance and substitutes its arguments, so
`struct S { p: P<S>; }` with `struct P<T> { x: T; }` reaches `S` through `p`
and `x`. -/
def LayoutCycle (inv : Inventory) (t : Ty) : Prop :=
  ∃ n, layoutCycles inv t n [] t ≠ []

/-- A layout cycle found within the walk's bound: the number of distinct
nominal keys of the inventory, each at most once on a path, times the
greatest nesting depth. -/
def decideLayoutCycle (inv : Inventory) (t : Ty) : Option (List (Ty × Option String)) :=
  (layoutCycles inv t (((keys inv).length + 1) * (max t.depth (max inv.fieldDepth 2) + 2)) [] t).head?

/-! ## TYPE-4 and TYPE-8 -/

-- spec TYPE-4 e8de327fa5b8af3f
/-- No value converts implicitly: two types agree exactly when they are one
type, and a numeric value becomes another type's only through a call of a
conversion row (OP-17, part L5), which typing reads as any other call. -/
def Ty.agrees (expected actual : Ty) : Bool := expected == actual

-- spec TYPE-8 88e1aa3a427a46e1
-- spec TYPE-8 b4737a42520838e3
-- spec TYPE-8 4d25fbeac28b3a0c
/-- A reference kind: to one referent of a type, to a contiguous run of
elements (`[T]`), or to a run that may cross page boundaries (`Run<T>`,
the prelude name of the nominal-type domain that denotes no type and
declares no constructor, written with one type argument). Two references
agree in kind exactly when they are of one kind with one referent or
element type. A reference kind is no type: `Ty.run` is only a referent. -/
inductive RefKind where
  | one (t : Ty)
  | run (paged : Bool) (elem : Ty)

def RefKind.agrees : RefKind → RefKind → Bool
  | .one a, .one b => a == b
  | .run p a, .run q b => p == q && a == b
  | _, _ => false

/-- The reference kind a reference parameter's written referent gives. -/
def RefKind.ofReferent : Ty → RefKind
  | .run p e => .run p e
  | t => .one t

-- spec TYPE-8 acc21b2701511f6b
-- spec TYPE-8 8e8413b8fb6cc6cc
-- spec TYPE-8 7a5b27870c590870
mutual
/-- The forms whose Placement cell is `none` that a type writes, at any
depth: such a form is written only as the referent of a reference
parameter's kind, and nowhere else: not as a field's, a payload field's, a
result's, a value parameter's or a type argument's type, so no aggregate
holds a reference and none hides in a generic part. -/
def noPlaceForms (inv : Inventory) : Ty → List Ty
  | .named d ts cs =>
    (if (rowOf inv (.named d ts cs)).placement == .noPlace then [Ty.named d ts cs] else []) ++
      noPlaceFormsList inv ts
  | .run p e => .run p e :: noPlaceForms inv e
  | _ => []

def noPlaceFormsList (inv : Inventory) : List Ty → List Ty
  | [] => []
  | t :: ts => noPlaceForms inv t ++ noPlaceFormsList inv ts
end

end Kernel
