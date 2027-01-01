module

public import Whitefoot.Names
public import Whitefoot.Layout
public import Whitefoot.Constants
public import Whitefoot.TypeArguments

/-!
# Written names, type shapes and function targets (part L3)

TYPE-1's primitive types, the identity of a declaration a lookup finds, and
what the complete reader of an argument list (`ArgumentReader.lean`) needs
before any type is read in full: the shape of a written type (`shapeTy`), its
type and const arguments without its function arguments, the positions of a
generic list (`paramHeads`) and the function a function argument names
(`fnArgTarget`).
-/

@[expose] public section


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
  | .named d [] [] [] => d.text
  | .named d ts cs fs =>
    s!"{d.text}<{", ".intercalate (Ty.textList ts ++ cs.map CArg.text ++ FnTy.textList fs)}>"

def Ty.textList : List Ty → List String
  | [] => []
  | t :: ts => Ty.text t :: Ty.textList ts

/-- A function argument's spelling inside a type. -/
def FnTy.text : FnTy → String
  | .param k => s!"fn F{k}"
  | .fn r [] [] [] => s!"fn {r.text}"
  | .fn r ts cs fs =>
    s!"fn {r.text}::<{", ".intercalate (Ty.textList ts ++ cs.map CArg.text ++ FnTy.textList fs)}>"

def FnTy.textList : List FnTy → List String
  | [] => []
  | f :: fs => FnTy.text f :: FnTy.textList fs
end

/-- Split at nonoverlapping double colons from the left, retaining empty
components. Structural recursion lets the kernel compute host identities. -/
def pathComponents : List Char → List Char → List String
  | [], acc => [String.ofList acc.reverse]
  | ':' :: ':' :: rest, acc => String.ofList acc.reverse :: pathComponents rest []
  | c :: rest, acc => pathComponents rest (c :: acc)

/-- The declaration a nominal type's identity names, as part L13 names it: a
host module's declaration in its standard library module. -/
def DeclId.toRef (stdRoot : Modules.DirId) : DeclId → DeclRef
  | .program m n => .decl m n
  | .prelude n => .prel n
  | .host path =>
    let cs := (pathComponents path.toList []).drop 1
    .decl ⟨stdRoot, cs.dropLast⟩ (cs.getLast?.getD "")

/-- The identity a lookup's target names: a prelude declaration, a host
module's declaration by its path, or a program's own declaration by its
module and name. -/
def DeclId.ofRef (stdRoot : Modules.DirId) (r : DeclRef) : DeclId :=
  match r with
  | .prel n => .prelude n
  | .decl m n =>
    let path := "std::" ++ "::".intercalate (m.path ++ [n])
    if (Host.decls.map (·.1)).contains (.host path) &&
        decide ((DeclId.host path).toRef stdRoot = .decl m n) then .host path else .program m n

theorem DeclId.toRef_ofRef (root : Modules.DirId) (r : DeclRef) :
    (DeclId.ofRef root r).toRef root = r := by
  cases r with
  | prel => rfl
  | decl m n =>
    simp only [DeclId.ofRef]
    split
    · rename_i h
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
    · rfl

/-! ## Elaboration of written types -/

/-- An argument of a nominal type: a type or a const argument. -/
inductive TArg where
  | ty (t : Ty)
  | c (a : CArg)
  deriving Repr

/-- The type parameters of a generic list after FN-3's expansion, in written
order: each type parameter, and each type binder of a group introduction.
An introduction writes a type binder for each type parameter of its
interface's header and a const binder for each const parameter [FN-3]; a
type parameter is a TYPEID and a const parameter an IDENT [GRAM-2], so a
binder's spelling gives which (`Modules.groupBinder`), and FN-3's condition
3 holds each binder to its header parameter's kind. -/
def typeBinders (gs : List Generic) : List String :=
  gs.flatMap fun g =>
    if g.kind == "interface" then g.binders.filter Modules.isTypeId
    else if g.kind == "" then [g.name] else []

/-- The const parameters of a generic list after FN-3's expansion, in
written order: each const parameter, and each const binder of a group
introduction. -/
def constBinders (gs : List Generic) : List String :=
  gs.flatMap fun g =>
    if g.kind == "interface" then g.binders.filter (!Modules.isTypeId ·)
    else if g.kind == "const" then [g.name] else []

/-- The index of a declaration's type parameter of a spelling among its type
parameters, and of a const parameter among its const parameters, both after
FN-3's expansion: a type parameter is `Ty.param k`, a const parameter
`CArg.param k`, each counted in its own sequence. -/
def typeParamIndex (d : DeclView) (name : String) : Nat :=
  (typeBinders d.header.generics).findIdx (· == name)

def constParamIndex (d : DeclView) (name : String) : Nat :=
  (constBinders d.header.generics).findIdx (· == name)

/-- The module and record that declare a declaration a lookup finds: the
record of its module that writes it. -/
def declSource (p : Program) (r : DeclRef) (decl : DeclView) : Option (ModId × FileId) :=
  match r with
  | .decl n name =>
    ((p.recordsOf n).find? fun f => ((p.view f).decls.any fun d => d.name == name && decide (d = decl))).map fun f => (n, f)
  | .prel _ => none

/-- A group use's lookup: an interface or binding group [FN-3]. -/
def groupUse (q : Modules.Path) (pt : Point) (site : Site) : NameUse :=
  { path := q, domain := .nominal, admits := [.interface, .binding], role := "group use", rule := "FN-3", cond := 1,
    point := pt, site }

/-- A function argument's and a binding entry's function: an ordinary
function or a function parameter [FN-3]. -/
def fnArgUse (q : Modules.Path) (pt : Point) (site : Site) : NameUse :=
  { path := q, domain := .lexical, admits := [.function, .fnParam], role := "function argument", rule := "FN-3",
    cond := 1, point := pt, site }

/-- Member names are selected from their group's table. Resolve the group
in the nominal domain and ordinary functions in the callable domain. -/
def fnArgNameUse (q : Modules.Path) (pt : Point) (site : Site) : NameUse :=
  match q.memberQualifier? with
  | some group => groupUse group pt site
  | none => fnArgUse q pt site

/-- What a name written in an argument list names when it names a group: a
binding, or an interface whose application forwards an introduction. -/
inductive GroupTarget where
  | binding (r : DeclRef) (b : DeclView)
  | iface (r : DeclRef) (i : DeclView)

/-- The group a name written in an argument list names, if it names one. -/
def groupTarget (sc : NameScope) (pt : Point) (site : Site) (q : Modules.Path) : Option GroupTarget :=
  match lookup sc (groupUse q pt site) with
  | .ok (.target (.decl r d) _) =>
    if d.kind == .binding then some (.binding r d)
    else if d.kind == .interface then some (.iface r d)
    else none
  | _ => none

/-- A declaration a lookup finds, with the scope it is read in. -/
def scopeOf (sc : NameScope) (r : DeclRef) (d : DeclView) : Option NameScope :=
  (declSource sc.p r d).map fun (m, f) => NameScope.of sc.pr sc.l3 sc.p m f d

/-- Resolve in the declaration's domain. A published function contributes
its interface even when that module has no definition for it yet. -/
def L3.inventoryScope (pr : Modules.Params) (l3 : L3Params) (p : Program)
    (m : ModId) (n : String) (accept : Modules.DeclKind → Bool) : Option NameScope := do
  let (file, d) ← (Modules.inventory p m).find? fun (_, d) => d.name == n && accept d.kind
  return NameScope.of pr l3 p m file d

/-- An alias names the constant, while the type written on the constant
sees the aliases and declarations of its own record [MOD-3, MOD-4]. -/
def constantScope (sc : NameScope) (m : ModId) (n : String) : Option NameScope :=
  L3.inventoryScope sc.pr sc.l3 sc.p m n (· == .constDecl)

/-- A prelude signature sees the prelude and its own binders. It has no
source record whose declarations or aliases participate in lookup, and
PRE-1 is read the same way whatever program calls it. -/
def preludeScope (n : String) (sig : Modules.Sig) : NameScope :=
  NameScope.of { ownStorageOnHeap := fun _ => false, partStep := fun _ => [] } { opNames := [] }
    default bundleModule default { kind := .func, name := n, header := sig, site := default }

/-- The interface a group introduction names, with the scope it is read in. -/
def groupScope (sc : NameScope) (g : Generic) : Option (DeclRef × NameScope) :=
  match g.group with
  | some q =>
    match Modules.resolvePath sc.pr sc.p sc.m sc.f .typeName q with
    | some (.decl r d) => if d.kind == .interface then (scopeOf sc r d).map (r, ·) else none
    | _ => none
  | none => none

/-- The introductions of the interface `r` in a declaration's generic list,
each with its position in the list. -/
def introductions (sc : NameScope) (r : DeclRef) : List (Nat × Generic) :=
  (Modules.indexed sc.d.header.generics).filter fun (_, g) =>
    g.kind == "interface" && ((groupScope sc g).map (·.1 == r)).getD false

/-- The name a written item is, when it is one name written alone: a type
name with no arguments, or a const argument that is one name. -/
def itemName : TyW → Option String
  | [.name q 0] => q.single?
  | [.const ⟨.name s, none⟩] => some s
  | _ => none

/-- The introduction an interface application names: the one in-scope
introduction of that interface whose binders are the application's written
names, in order [FN-3]. -/
def introductionOf (sc : NameScope) (r : DeclRef) (items : List TyW) : Option (Nat × Generic) :=
  (introductions sc r).find? fun (_, g) => g.binders.map some == items.map itemName

/-- The tokens of `n` written items at the front of a token list in prefix
order, each a type, a const argument or a function argument with its own
arguments, and the tokens after them. -/
def takeItems : Nat → Nat → TyW → Option (List TyW × TyW)
  | _, 0, ts => some ([], ts)
  | 0, _ + 1, _ => none
  | _ + 1, _ + 1, [] => none
  | fuel + 1, n + 1, tok :: rest =>
    let inner : Nat := match tok with
      | .name _ k => k
      | .fnArg _ k a => a + k
      | .run => 1
      | _ => 0
    match takeItems fuel inner rest with
    | none => none
    | some (subs, r) =>
      match takeItems fuel n r with
      | none => none
      | some (more, r') => some ((tok :: subs.flatten) :: more, r')

/-- The qualifier's application precedes the function's trailing arguments
in the written stream. -/
def fnArgumentItems (k a : Nat) (rest : TyW) : Option (List TyW × List TyW × TyW) := do
  let (items, tail) ← takeItems (rest.length + 1) (a + k) rest
  return (items.take a, items.drop a, tail)

/-- A `cvalue`'s numeric literal, with the type its suffix names. -/
def cvalueNum (n : Int) (suffix : String) : CValue := .num n ((primTy suffix).getD Ty.u64)

/-- An IDENT of a `cvalue`: its lookup, in the record that declares the
const, admits a named const and is CONST-2's. -/
def cvalueIdentUse (x : String) (site : Site) : NameUse :=
  { path := ⟨.here, [x]⟩, domain := .lexical, admits := [.namedConst], role := "value",
    rule := "CONST-2", point := none, site }

/-- An integer type written as its keyword, the one way a program writes
one [TYPE-1]. -/
def writtenIntTy : TyW → Option Ty
  | [.prim kw] => (primTy kw).bind fun t => if t matches .int _ _ then some t else none
  | _ => none

/-- A file can supply declarations to the bundle and to any module whose
package and module paths concatenate to its directory. Count every split
so that the bound also covers scopes before graph validation. -/
def L3.FullArguments.bound (p : Program) : Nat :=
  (p.records.map fun (f, v) => (f.1.length + 2) * v.decls.length).sum

-- spec CONST-1 c478af8d18eadde7
-- spec CONST-2 212e570bb7972bef
/-- The value CONST-2 gives the named const `d`, which `r` names, where its
type is an integer type: its `cvalue` is a literal, or an IDENT read as the
const its lookup in `d`'s declaring record finds, and CONST-2's own step
(`evalCV`) evaluates it along that chain of consts. A const argument's names
have P's integer type [CONST-1], whose Parts cell is `none`, so these are
the only `cvalue`s that define their values, and evaluating them reads no
inventory: the value is known before any type is elaborated. Each step is
fixed by its reference and declaration, so a chain that repeats one is a
cycle, which CONST-2 refuses, and gives none at every fuel. -/
def namedConstValue (sc : NameScope) : Nat → DeclRef → DeclView → Option Owned
  | 0, _, _ => none
  | fuel + 1, r, d =>
    match d.kind == .constDecl, writtenIntTy d.constTy, scopeOf sc r d with
    | true, some t, some dsc =>
      match d.cvalue with
      | [.num n suffix] => (evalCV ⟨[]⟩ [] (cvalueNum n suffix) t).toOption
      | [.ident x] =>
        match lookup dsc (cvalueIdentUse x d.site) with
        | .ok (.target (.decl r' d') _) =>
          (writtenIntTy d'.constTy).bind fun t' => (namedConstValue sc fuel r' d').bind fun v =>
            (evalCV ⟨[]⟩ [(x, t', v)] (.ident x) t).toOption
        | _ => none
      | _ => none
    | _, _, _ => none

/-- The integer value CONST-2 gives the named const a lookup found. A
file can belong to several modules, each giving its declarations a scope
of its own, so a chain of distinct steps can be longer than the program's
declarations; `FullArguments.bound` counts every such scope. -/
def namedConstInt (sc : NameScope) (r : DeclRef) (d : DeclView) : Option Int :=
  match namedConstValue sc (L3.FullArguments.bound sc.p + 1) r d with
  | some (.int _ _ n) => some n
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
name: a const generic's parameter, or the value CONST-2 gives a named const
(`namedConstInt`). A named const that CONST-2 gives no value, or a value
below zero, which no literal argument holds, stays its name. CONST-2 refuses
the first and CONST-1 the second where it is written, so no type of a module
that passes holds such a name (`L3.written_noName`). -/
def elabCTerm (sc : NameScope) (pt : Point) (site : Site) : CTerm → Except (Option Rejection) CArg
  | .num n => .ok (.lit n)
  | .name s =>
    match lookup sc (constNameUse s pt site) with
    | .error miss => .error (missRejection (constNameUse s pt site) miss)
    | .ok (.local _) => .ok (.param (constParamIndex sc.d s))
    | .ok (.target (.decl r d) _) =>
      .ok (match namedConstInt sc r d with
        | some n => if n ≥ 0 then .lit n.toNat else .named s
        | none => .named s)
    | .ok _ => .ok (.named s)

/-- The integer value CONST-2 gives the named const a const argument's name
finds, if it finds one that has one. -/
def constNameInt (sc : NameScope) (pt : Point) (site : Site) (s : String) : Option Int :=
  match lookup sc (constNameUse s pt site) with
  | .ok (.target (.decl r d) _) => namedConstInt sc r d
  | _ => none

/-- A const argument as written: a term, or one operation over two terms. -/
def elabConst (sc : NameScope) (pt : Point) (site : Site) (c : ConstW) : Except (Option Rejection) CArg := do
  let a ← elabCTerm sc pt site c.left
  match c.op with
  | none => pure a
  | some (o, mode, r) =>
    let b ← elabCTerm sc pt site r
    pure (.op (o ++ mode) a b)

/-- The shape a type name's target and arguments make: a type parameter, a
prelude or host nominal, or a program's nominal by its module and name;
the prelude name of the paged run is the referent `Run<T>`. -/
def namedTy (f : Found) (args : List TArg) (sc : NameScope) : Ty :=
  let ts := args.filterMap fun | .ty t => some t | _ => none
  let cs := args.filterMap fun | .c a => some a | _ => none
  match f with
  | .local l => .param (typeParamIndex sc.d l.name)
  | .target (.decl r _) _ => .named (DeclId.ofRef sc.p.stdRoot r) ts cs []
  | .target (.prelude "Run" _) _ => .run true (ts.headD .unit)
  | .target (.prelude n _) _ => .named (.prelude n) ts cs []
  | .target _ _ => .unit

/-- Within a program, these are the two inputs that determine a binding's
declaring scope. Before inventory checks, one reference can name different
declarations in different records. -/
structure BindingKey where
  ref : DeclRef
  decl : DeclView
  deriving DecidableEq

abbrev ItemElab := StateT (List (BindingKey × List TArg)) (Except (Option Rejection))

-- spec FN-3 c503cec1d105ce92
-- spec FN-3 df847661210f258a
/-- Elaborate `n` written items in prefix order, with the tokens left after
them: each a const argument, a primitive, a contiguous run, or a type name
with its own arguments. In an argument list (`inArgs`), FN-3 expands a
group's name before anything is formed: a binding's name stands for its
complete argument list, its application's arguments read in the binding,
and an interface application forwards the binders of the one in-scope
introduction it names, in order. A shape holds no function argument, so a
function argument, written or a binding's entry, reads to nothing here. The
complete reader (`L3.FullArguments.read`) reads it, and FN-2 and FN-3 judge
it where it is written. -/
def shapeItems (binding : DeclRef → DeclView → ItemElab (List TArg))
    (sc : NameScope) (pt : Point) (site : Site) (inArgs : Bool) :
    Nat → Nat → TyW → ItemElab (List TArg × TyW)
  | _, 0, ts => pure ([], ts)
  | 0, _ + 1, _ => throw none
  | _ + 1, _ + 1, [] => throw none
  | fuel + 1, n + 1, tok :: rest =>
    match tok with
    | .const c => do
      let a ← match elabConst sc pt site c with
        | .ok a => pure a
        | .error e => throw e
      let (more, r) ← shapeItems binding sc pt site inArgs fuel n rest
      pure (.c a :: more, r)
    | .prim kw =>
      (match primTy kw with
       | some t => do
         let (more, r) ← shapeItems binding sc pt site inArgs fuel n rest
         pure (.ty t :: more, r)
       | none => throw none)
    | .run => do
      let (es, r) ← shapeItems binding sc pt site false fuel 1 rest
      let (more, r') ← shapeItems binding sc pt site inArgs fuel n r
      (match es with
       | [.ty e] => pure (.ty (.run false e) :: more, r')
       | _ => throw none)
    | .name q k =>
      match (if inArgs then groupTarget sc pt site q else none) with
      | some (.binding r b) => do
        if k != 0 then throw none
        let own ← binding r b
        let (more, r') ← shapeItems binding sc pt site inArgs fuel n rest
        pure (own ++ more, r')
      | some (.iface r _) => do
        let some (items, r1) := takeItems (fuel + 1) k rest | throw none
        match introductionOf sc r items with
        | none => throw none
        | some (_, g) =>
          let own : List TArg := g.binders.map fun b =>
            if Modules.isTypeId b then .ty (.param (typeParamIndex sc.d b)) else .c (.param (constParamIndex sc.d b))
          let (more, r') ← shapeItems binding sc pt site inArgs fuel n r1
          pure (own ++ more, r')
      | none =>
        match lookup sc (typeNameUse q pt site) with
        | .error miss => throw (missRejection (typeNameUse q pt site) miss)
        | .ok found => do
          let (as, r) ← shapeItems binding sc pt site true fuel k rest
          let (more, r') ← shapeItems binding sc pt site inArgs fuel n r
          pure (.ty (namedTy found as sc) :: more, r')
    | .fnArg _ k a => do
      let some (_, r1) := takeItems (fuel + 1) (a + k) rest | throw none
      if inArgs then shapeItems binding sc pt site inArgs fuel n r1 else throw none

/-- An interface header has only type and const positions [FN-3].
Function arguments would disappear from the type projection, so check
for them at the top level before reading the projected list. -/
def suppliesFunction (sc : NameScope) : TyW → Bool
  | .fnArg .. :: _ => true
  | .name q _ :: _ =>
    match groupTarget sc none sc.d.site q with
    | some (.binding _ d) => !d.entries.isEmpty
    | _ => false
  | _ => false

def TArg.kind : TArg → L3.Kind
  | .ty _ => .ty
  | .c _ => .const

/-- The positions an interface's header gives a binding [FN-3]: one for
each type or const parameter, in order. The header holds no group and no
function parameter (FN-3 condition 8), so either one is a position no
binding fills. -/
def interfacePositions (i : DeclView) : List (Option L3.Kind) :=
  i.header.generics.map fun g =>
    if g.kind == "" then some .ty else if g.kind == "const" then some .const else none

/-- Read one binding in its own scope. Each child is read in that scope
and only a list matching the declared interface can be published. -/
def bindingShapeStep (read : NameScope → DeclRef → DeclView → ItemElab (List TArg))
    (sc : NameScope) (r : DeclRef) (b : DeclView) : ItemElab (List TArg) := do
  let some src := scopeOf sc r b | throw none
  let some (q, args) := b.bindsTo | throw none
  let some (.iface ir iface) := groupTarget src none b.site q | throw none
  if (scopeOf src ir iface).isNone || b.entries.map (·.member) != iface.members.map (·.name) ||
      args.any (suppliesFunction src) then
    throw none
  let ts := args.flatten
  let (xs, tail) ← tryCatch
    (shapeItems (read src) src none b.site true (ts.length + 1) args.length ts)
    (fun _ => throw none)
  if !tail.isEmpty || xs.map (some ·.kind) != interfacePositions iface then throw none
  return xs

/-- Each step enters a different declaration on an acyclic FN-3 path.
Each binding contributes at most its written header width, even on a
rejected chain. Failure supplies no arguments. The binding's own checks
report faults at their written sites. -/
def bindingShapes : Nat → NameScope → DeclRef → DeclView → ItemElab (List TArg)
  | 0, _, _, _ => throw none
  | depth + 1, sc, r, b => do
    if let some xs := (← get).lookup ⟨r, b⟩ then return xs
    let xs ← bindingShapeStep (fun src r' d => bindingShapes depth src r' d) sc r b
    modify fun memo => (⟨r, b⟩, xs) :: memo
    return xs

/-- Local descent consumes a token per step. Only following a binding
consumes a declaration step. FN-3 condition 7 checks cycles separately. -/
def shapeArgs (sc : NameScope) (pt : Point) (site : Site) (inArgs : Bool)
    (n : Nat) (ts : TyW) : Except (Option Rejection) (List TArg × TyW) :=
  let read := fun r b => bindingShapes (L3.FullArguments.bound sc.p) sc r b
  ((shapeItems read sc pt site inArgs (ts.length + 1) n ts).run []).map Prod.fst

/-- The shape of a written type at a point of its declaration: its type with
every nominal's function arguments left out. It gives the complete reader the
head and the failed lookup of each written type. `elabTy` gives the type. -/
def shapeTy (sc : NameScope) (pt : Point) (site : Site) (t : TyW) : Except (Option Rejection) Ty :=
  match shapeArgs sc pt site false 1 t with
  | .ok ([.ty ty], []) => .ok ty
  | .ok _ => .error none
  | .error e => .error e

/-- At the head of a type, group expansion is off. The outer name
therefore comes from the lookup at the type's own point and site. -/
theorem shapeTy_name {sc : NameScope} {pt : Point} {site : Site} {q : Modules.Path}
    {k : Nat} {rest : TyW} {t : Ty}
    (h : shapeTy sc pt site (.name q k :: rest) = .ok t) :
    ∃ found args, lookup sc (typeNameUse q pt site) = .ok found ∧ t = namedTy found args sc := by
  unfold shapeTy at h
  split at h <;> try contradiction
  rename_i ty he
  cases h
  simp only [shapeArgs, List.length_cons, shapeItems, Bool.false_eq_true, ↓reduceIte] at he
  split at he
  · cases he
  · rename_i found hl
    rw [StateT.run_bind] at he
    let read := fun r b => bindingShapes (L3.FullArguments.bound sc.p) sc r b
    cases ha : (shapeItems read sc pt site true (rest.length + 1) k rest).run [] with
    | error => rw [ha] at he; cases he
    | ok result =>
      rcases result with ⟨⟨args, tail⟩, memo⟩
      rw [ha] at he
      cases he
      exact ⟨found, args, hl, rfl⟩

/-! ## Bounds -/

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

/-! ## FN-3's expansion of generic lists -/

/-- A position of a generic list after FN-3's expansion, before any const
parameter's type is read: a type parameter with its bound, a const parameter
with the scope and the written type that give its integer type, or none where
no const parameter supplies one, or a function parameter with its written
signature, where the view holds one. -/
inductive ParamHead where
  | ty (name : String) (bound : Bound)
  | c (name : String) (source : Option (NameScope × TyW))
  | fn (name : String) (sig : Option Modules.FnSigW)

def ParamHead.kind : ParamHead → L3.Kind
  | .ty .. => .ty
  | .c .. => .const
  | .fn .. => .fn

-- spec FN-2 a26f179ad8738792
-- spec FN-3 4a176a3ab99ea6e2
-- spec FN-3 2c235096284ce94c
/-- A generic list after FN-3's expansion, in written order, before any
instance is formed: each type, const and function parameter, and for each
group introduction one type or const binder per header parameter of its
interface, in order, with that parameter's bound or integer type, then one
function parameter per member, whose identity is indexed by the
introduction's position in the list and the member's ordinal, so it names
no unqualified spelling. A binder whose kind differs from its header
parameter's, or that has none, is FN-3's condition 3, and it takes no bound
or no written type here. Reading a const parameter's type needs the complete
argument reader, which needs these positions, so `expandParams` reads it
after both. -/
def paramHeads (sc : NameScope) (gs : List Generic) : List ParamHead :=
  (Modules.indexed gs).flatMap fun (k, g) =>
    if g.kind == "interface" then
      match groupScope sc g with
      | some (_, isc) =>
        let hdr := isc.d.header.generics
        (Modules.indexed g.binders).map (fun (j, b) =>
          match hdr[j]? with
          | some h =>
            if Modules.isTypeId b then ParamHead.ty b (if h.kind == "" then Bound.ofWritten h.bound else Bound.none)
            else ParamHead.c b (if h.kind == "const" then some (isc, h.ty) else none)
          | none => if Modules.isTypeId b then ParamHead.ty b Bound.none else ParamHead.c b none) ++
        (Modules.indexed isc.d.members).map fun (j, mem) => ParamHead.fn s!"#{k}.{j} {mem.name}" none
      | none => g.binders.map fun b => if Modules.isTypeId b then ParamHead.ty b Bound.none else ParamHead.c b none
    else if g.kind == "const" then [ParamHead.c g.name (some (sc, g.ty))]
    else if g.kind == "fn" then [ParamHead.fn g.name g.fnSig]
    else [ParamHead.ty g.name (Bound.ofWritten g.bound)]

namespace L3

/-- The kinds of a declaration's expanded parameters, in order. -/
def header (sc : NameScope) : List Kind :=
  (paramHeads sc sc.d.header.generics).map ParamHead.kind

end L3

/-- A declaration's function parameters after FN-3's expansion, in order, by
their identities: a function parameter of an introduction is its function
parameter at that position of `Inst.fns` (part L13). -/
def fnBinders (sc : NameScope) : List String :=
  (paramHeads sc sc.d.header.generics).filterMap fun
    | .fn n _ => some n
    | _ => none

/-! ## Function targets -/

/-- The ordinary function a function argument's or a binding entry's path
names, by FN-3's lookup of it [TYPE-6]: a program's or the prelude's. A
function parameter, and a path whose lookup fails, name none. -/
def fnTarget (sc : NameScope) (q : Modules.Path) (pt : Point) (site : Site) : Option DeclRef :=
  match lookup sc (fnArgUse q pt site) with
  | .ok (.target (.decl r _) _) => some r
  | .ok (.target (.prelude n _) _) => some (.prel n)
  | _ => none

/-- The callable selected before reading any additional written arguments. -/
inductive FnArgTarget where
  | source (r : DeclRef) (d : DeclView)
  | prelude (name : String)
  | formal (position : Nat)
  | member (r : DeclRef) (binding : DeclView) (ordinal : Nat)

/-- FN-3 can identify a dependency on a declared member before checking
the supplying application. Look up the interface in the binding's file. -/
def declaredBindingInterface (sc : NameScope) (r : DeclRef) (b : DeclView) : Option DeclView := do
  let src ← scopeOf sc r b
  let (q, _) ← b.bindsTo
  let some (.iface _ i) := groupTarget src none (b.sitesAt 0 0 b.site).argument q | none
  return i

/-- Selecting the actual function still requires the complete application
and ordered member table. -/
def bindingInterface (sc : NameScope) (r : DeclRef) (b : DeclView) : Option DeclView := do
  let i ← declaredBindingInterface sc r b
  let .ok _ := (bindingShapes (L3.FullArguments.bound sc.p) sc r b).run [] | none
  return i

def ordinaryFnArgTarget (sc : NameScope) (q : Modules.Path) (pt : Point) (site : Site) :
    Except Miss FnArgTarget :=
  match lookup sc (fnArgUse q pt site) with
  | .ok (.target (.decl r d) _) => .ok (.source r d)
  | .ok (.target (.prelude n _) _) => .ok (.prelude n)
  | .ok (.local l) =>
    match (fnBinders sc).findIdx? (· == l.name) with
    | some k => .ok (.formal k)
    | none => .error (.absent [])
  | .ok _ => .error .qualified
  | .error miss => .error miss

/-- Only a multi-component callable can have a qualifier. -/
def fnArgGroup (sc : NameScope) (q : Modules.Path) (pt : Point) (site : Site) : Option GroupTarget :=
  q.memberQualifier?.bind (groupTarget sc pt site)

def fnArgIntroduction (sc : NameScope) (r : DeclRef) (qualifier : List TyW) : Option (Nat × Generic) :=
  if qualifier.isEmpty then
    match introductions sc r with | [g] => some g | _ => none
  else introductionOf sc r qualifier

/-- Split a member path only where the prefix names a group. A module
qualified ordinary function continues through the ordinary lookup. -/
def fnArgTarget (sc : NameScope) (q : Modules.Path) (pt : Point) (site : Site)
    (qualifier : List TyW := []) :
    Except Miss FnArgTarget :=
  let name := q.comps.getLast?.getD ""
  match fnArgGroup sc q pt site with
  | some (.binding r b) =>
    match if qualifier.isEmpty then bindingInterface sc r b else none with
    | some i =>
      match i.members.findIdx? (·.name == name) with
      | some j => .ok (.member r b j)
      | none => .error .qualified
    | none => .error .qualified
  | some (.iface r i) =>
    match fnArgIntroduction sc r qualifier, i.members.findIdx? (·.name == name) with
    | some (gi, _), some j =>
      match (fnBinders sc).findIdx? (· == s!"#{gi}.{j} {name}") with
      | some k => .ok (.formal k)
      | none => .error .qualified
    | _, _ => .error .qualified
  | none =>
    if qualifier.isEmpty then ordinaryFnArgTarget sc q pt site else .error .qualified

/-- Whether the selected callable can receive a generic argument list of
its own. A source function's written header supplies this judgment. -/
def FnArgTarget.takesArguments (sc : NameScope) : FnArgTarget → Bool
  | .source _ d => !d.header.generics.isEmpty
  | .prelude n => sc.l3.exchange n || (sc.l3.prelSig n).any (!·.generics.isEmpty)
  | .formal _ | .member .. => false

def FnArgTarget.ordinaryRef : FnArgTarget → Option DeclRef
  | .source r _ => some r
  | .prelude n => some (.prel n)
  | _ => none

theorem fnArgTarget_origin {sc : NameScope} {q : Modules.Path} {pt : Point} {site : Site}
    {target : FnArgTarget} (h : fnArgTarget sc q pt site = .ok target) :
    match target with
    | .member r b _ => fnArgGroup sc q pt site = some (.binding r b)
    | .formal _ => True
    | _ => fnTarget sc q pt site = target.ordinaryRef := by
  unfold fnArgTarget at h
  dsimp only at h
  simp only [List.isEmpty_nil, ↓reduceIte] at h
  split at h
  · rename_i r b hg
    cases hi : bindingInterface sc r b with
    | none => simp [hi] at h
    | some i =>
      cases hm : i.members.findIdx? (·.name == q.comps.getLast?.getD "") with
      | none => simp [hi, hm] at h
      | some j =>
        simp only [hi, hm, Except.ok.injEq] at h
        subst target
        exact hg
  · rename_i r i _
    generalize fnArgIntroduction sc r [] = intro at h
    cases intro with
    | none => simp at h
    | some intro =>
      obtain ⟨gi, _⟩ := intro
      cases hm : i.members.findIdx? (·.name == q.comps.getLast?.getD "") with
      | none => simp [hm] at h
      | some j =>
        simp only [hm] at h
        split at h
        · cases h; trivial
        · cases h
  · unfold ordinaryFnArgTarget at h
    split at h
    · rename_i hl
      cases h
      simp [fnTarget, hl, FnArgTarget.ordinaryRef]
    · rename_i hl
      cases h
      simp [fnTarget, hl, FnArgTarget.ordinaryRef]
    · split at h
      · cases h; trivial
      · cases h
    · cases h
    · cases h

theorem fnArgGroup_member_prefix {sc : NameScope} {q : Modules.Path} {pt : Point} {site : Site}
    {r : DeclRef} {b : DeclView} (hg : fnArgGroup sc q pt site = some (.binding r b)) :
    ¬ q.comps.length < 2 ∧ groupTarget sc pt site { q with comps := q.comps.dropLast } = some (.binding r b) := by
  by_cases short : q.comps.length < 2
  · simp [fnArgGroup, Modules.Path.memberQualifier?, short] at hg
  · refine ⟨short, ?_⟩
    by_cases kind : q.comps.dropLast.getLast?.any Modules.isTypeId = true
    · simpa [fnArgGroup, Modules.Path.memberQualifier?, short, kind] using hg
    · simp [fnArgGroup, Modules.Path.memberQualifier?, short, kind] at hg

theorem fnArgTarget_member_prefix {sc : NameScope} {q : Modules.Path} {pt : Point} {site : Site}
    {r : DeclRef} {b : DeclView} {j : Nat} (h : fnArgTarget sc q pt site = .ok (.member r b j)) :
    ¬ q.comps.length < 2 ∧ groupTarget sc pt site { q with comps := q.comps.dropLast } = some (.binding r b) := by
  exact fnArgGroup_member_prefix (r := r) (b := b) (fnArgTarget_origin h)

theorem fnArgTarget_ordinary_ref {sc : NameScope} {q : Modules.Path} {pt : Point} {site : Site}
    {target : FnArgTarget} {r : DeclRef} (h : fnArgTarget sc q pt site = .ok target)
    (hr : target.ordinaryRef = some r) : fnTarget sc q pt site = some r := by
  have ht := fnArgTarget_origin h
  cases target <;> first | exact ht.trans hr | cases hr

/-- The raw entry remains available to the diagnostics of its children. -/
def entryStream (e : Modules.BindEntry) : TyW :=
  .fnArg e.fn e.targs.length e.qualifier.length :: (e.qualifier ++ e.targs).flatten

/-- Reading the prefix stream must preserve each separately stored item,
including the boundary between the qualifier and trailing arguments. -/
abbrev EntryIntact (e : Modules.BindEntry) : Prop :=
  fnArgumentItems e.targs.length e.qualifier.length (e.qualifier ++ e.targs).flatten =
    some (e.qualifier, e.targs, [])

/-- An unreadable entry still occupies its ordinal. A required item
with no tokens fails expansion, whereas an empty list would succeed. -/
def entryItem (e : Modules.BindEntry) : TyW :=
  if EntryIntact e then entryStream e else []

/-- The binding's application arguments precede its ordered entries. -/
def bindingMemberArg {α : Type} (b : DeclView) (j : Nat) (xs : List α) : Option α :=
  xs[xs.length - b.entries.length + j]?

end Kernel
