import Whitefoot.Names
import Whitefoot.Layout
import Whitefoot.Constants
import Whitefoot.TypeArguments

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

/-- The declaration a nominal type's identity names, as part L13 names it: a
host module's declaration in its standard library module. -/
def DeclId.toRef (stdRoot : Modules.DirId) : DeclId → DeclRef
  | .program m n => .decl m n
  | .prelude n => .prel n
  | .host path =>
    let cs := (path.splitOn "::").drop 1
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

/-- The number of declarations a program's records write. -/
def declCount (p : Program) : Nat :=
  p.records.foldl (fun n (_, v) => n + v.decls.length) 0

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
inventory: the value is known before any type is elaborated. A chain longer
than `fuel` repeats a const in a module, a cycle that CONST-2 refuses, and
gives none. -/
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

/-- The integer value CONST-2 gives the named const a lookup found. A record
read by several modules gives each of them its consts, so a chain of
distinct consts can pass one declaration once in each module; it is no
longer than the module splits of the records' declarations count. -/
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
below zero, which no literal argument holds, stays its name, for CONST-1 to
judge. -/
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

/-- The type a type name's target and arguments make: a type parameter, a
prelude or host nominal, or a program's nominal by its module and name;
the prelude name of the paged run is the referent `Run<T>`. -/
def namedTy (f : Found) (args : List TArg) (sc : NameScope) : Ty :=
  let ts := args.filterMap fun | .ty t => some t | _ => none
  let cs := args.filterMap fun | .c a => some a | _ => none
  match f with
  | .local l => .param (typeParamIndex sc.d l.name)
  | .target (.decl r _) _ => .named (DeclId.ofRef sc.p.stdRoot r) ts cs
  | .target (.prelude "Run" _) _ => .run true (ts.headD .unit)
  | .target (.prelude n _) _ => .named (.prelude n) ts cs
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
introduction it names, in order. A type holds no function argument, so a
function argument, written or a binding's entry, elaborates to nothing
here; FN-2 and FN-3 judge it where its call writes it. -/
def elabItems (binding : DeclRef → DeclView → ItemElab (List TArg))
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
      let (more, r) ← elabItems binding sc pt site inArgs fuel n rest
      pure (.c a :: more, r)
    | .prim kw =>
      (match primTy kw with
       | some t => do
         let (more, r) ← elabItems binding sc pt site inArgs fuel n rest
         pure (.ty t :: more, r)
       | none => throw none)
    | .run => do
      let (es, r) ← elabItems binding sc pt site false fuel 1 rest
      let (more, r') ← elabItems binding sc pt site inArgs fuel n r
      (match es with
       | [.ty e] => pure (.ty (.run false e) :: more, r')
       | _ => throw none)
    | .name q k =>
      match (if inArgs then groupTarget sc pt site q else none) with
      | some (.binding r b) => do
        if k != 0 then throw none
        let own ← binding r b
        let (more, r') ← elabItems binding sc pt site inArgs fuel n rest
        pure (own ++ more, r')
      | some (.iface r _) => do
        let some (items, r1) := takeItems (fuel + 1) k rest | throw none
        match introductionOf sc r items with
        | none => throw none
        | some (_, g) =>
          let own : List TArg := g.binders.map fun b =>
            if Modules.isTypeId b then .ty (.param (typeParamIndex sc.d b)) else .c (.param (constParamIndex sc.d b))
          let (more, r') ← elabItems binding sc pt site inArgs fuel n r1
          pure (own ++ more, r')
      | none =>
        match lookup sc (typeNameUse q pt site) with
        | .error miss => throw (missRejection (typeNameUse q pt site) miss)
        | .ok found => do
          let (as, r) ← elabItems binding sc pt site true fuel k rest
          let (more, r') ← elabItems binding sc pt site inArgs fuel n r
          pure (.ty (namedTy found as sc) :: more, r')
    | .fnArg _ k a => do
      let some (_, r1) := takeItems (fuel + 1) (a + k) rest | throw none
      if inArgs then elabItems binding sc pt site inArgs fuel n r1 else throw none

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
def bindingStep (read : NameScope → DeclRef → DeclView → ItemElab (List TArg))
    (sc : NameScope) (r : DeclRef) (b : DeclView) : ItemElab (List TArg) := do
  let some src := scopeOf sc r b | throw none
  let some (q, args) := b.bindsTo | throw none
  let some (.iface ir iface) := groupTarget src none b.site q | throw none
  if (scopeOf src ir iface).isNone || b.entries.map (·.member) != iface.members.map (·.name) ||
      args.any (suppliesFunction src) then
    throw none
  let ts := args.flatten
  let (xs, tail) ← tryCatch
    (elabItems (read src) src none b.site true (ts.length + 1) args.length ts)
    (fun _ => throw none)
  if !tail.isEmpty || xs.map (some ·.kind) != interfacePositions iface then throw none
  return xs

/-- Each step enters a different declaration on an acyclic FN-3 path.
Each binding contributes at most its written header width, even on a
rejected chain. Failure supplies no arguments. The binding's own checks
report faults at their written sites. -/
def bindingItems : Nat → NameScope → DeclRef → DeclView → ItemElab (List TArg)
  | 0, _, _, _ => throw none
  | depth + 1, sc, r, b => do
    if let some xs := (← get).lookup ⟨r, b⟩ then return xs
    let xs ← bindingStep (fun src r' d => bindingItems depth src r' d) sc r b
    modify fun memo => (⟨r, b⟩, xs) :: memo
    return xs

/-- Local descent consumes a token per step. Only following a binding
consumes a declaration step. FN-3 condition 7 checks cycles separately. -/
def elabArgs (sc : NameScope) (pt : Point) (site : Site) (inArgs : Bool)
    (n : Nat) (ts : TyW) : Except (Option Rejection) (List TArg × TyW) :=
  let read := fun r b => bindingItems (L3.FullArguments.bound sc.p) sc r b
  ((elabItems read sc pt site inArgs (ts.length + 1) n ts).run []).map Prod.fst

/-- A written type's elaboration at a point of its declaration. -/
def elabTy (sc : NameScope) (pt : Point) (site : Site) (t : TyW) : Except (Option Rejection) Ty :=
  match elabArgs sc pt site false 1 t with
  | .ok ([.ty ty], []) => .ok ty
  | .ok _ => .error none
  | .error e => .error e

/-- At the head of a type, group expansion is off. The outer name
therefore comes from the lookup at the type's own point and site. -/
theorem elabTy_name {sc : NameScope} {pt : Point} {site : Site} {q : Modules.Path}
    {k : Nat} {rest : TyW} {t : Ty}
    (h : elabTy sc pt site (.name q k :: rest) = .ok t) :
    ∃ found args, lookup sc (typeNameUse q pt site) = .ok found ∧ t = namedTy found args sc := by
  unfold elabTy at h
  split at h <;> try contradiction
  rename_i ty he
  cases h
  simp only [elabArgs, List.length_cons, elabItems, Bool.false_eq_true, ↓reduceIte] at he
  split at he
  · cases he
  · rename_i found hl
    rw [StateT.run_bind] at he
    let read := fun r b => bindingItems (L3.FullArguments.bound sc.p) sc r b
    cases ha : (elabItems read sc pt site true (rest.length + 1) k rest).run [] with
    | error => rw [ha] at he; cases he
    | ok result =>
      rcases result with ⟨⟨args, tail⟩, memo⟩
      rw [ha] at he
      cases he
      exact ⟨found, args, hl, rfl⟩

/-- A written type's elaboration where its lookups have already been judged:
the unit type when it does not elaborate. -/
def elabTy! (sc : NameScope) (pt : Point) (t : TyW) : Ty :=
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

/-! ## FN-3's expansion of generic lists and argument lists -/

/-- A parameter of a generic list after FN-3's expansion: a type parameter
with its bound, a const parameter with its integer type, or a function
parameter with its written signature, where the view holds one. -/
inductive XParam where
  | ty (name : String) (bound : Bound)
  | c (name : String) (ty : Ty)
  | fn (name : String) (sig : Option Modules.FnSigW)

def L3.kindOf : XParam → L3.Kind
  | .ty .. => .ty
  | .c .. => .const
  | .fn .. => .fn

def L3.Kind.text : L3.Kind → String
  | .ty => "type"
  | .const => "const"
  | .fn => "fn"

def XParam.kind (p : XParam) : String := (L3.kindOf p).text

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
or the type `u64` here. -/
def expandParams (sc : NameScope) (gs : List Generic) : List XParam :=
  (Modules.indexed gs).flatMap fun (k, g) =>
    if g.kind == "interface" then
      match groupScope sc g with
      | some (_, isc) =>
        let hdr := isc.d.header.generics
        (Modules.indexed g.binders).map (fun (j, b) =>
          match hdr[j]? with
          | some h =>
            if Modules.isTypeId b then XParam.ty b (if h.kind == "" then Bound.ofWritten h.bound else Bound.none)
            else XParam.c b (if h.kind == "const" then elabTy! isc none h.ty else Ty.u64)
          | none => if Modules.isTypeId b then XParam.ty b Bound.none else XParam.c b Ty.u64) ++
        (Modules.indexed isc.d.members).map fun (j, mem) => XParam.fn s!"#{k}.{j} {mem.name}" none
      | none => g.binders.map fun b => if Modules.isTypeId b then XParam.ty b Bound.none else XParam.c b Ty.u64
    else if g.kind == "const" then [XParam.c g.name (elabTy! sc none g.ty)]
    else if g.kind == "fn" then [XParam.fn g.name g.fnSig]
    else [XParam.ty g.name (Bound.ofWritten g.bound)]

namespace L3

def header (sc : NameScope) : List Kind :=
  (expandParams sc sc.d.header.generics).map kindOf

/-- A group introduction may contribute no parameters. Its presence
still makes a generic argument list mandatory at a construction. -/
structure ConstructionHeader where
  requiresList : Bool
  kinds : List Kind

def constructionHeader (sc : NameScope) : DeclId → Option ConstructionHeader
  | .program m n =>
    (inventoryScope sc.pr sc.l3 sc.p m n (fun k => k == .struct || k == .enum)).map fun decl =>
      ⟨!decl.d.header.generics.isEmpty, header decl⟩
  | id => ((Inventory.of []).find? id).map fun d =>
      ⟨!d.tparams.isEmpty || d.cparams != 0,
       List.replicate d.tparams.length Kind.ty ++ List.replicate d.cparams Kind.const⟩

def nominalHeader (sc : NameScope) (id : DeclId) : Option (List Kind) :=
  (constructionHeader sc id).map ConstructionHeader.kinds

/-- The parameters behind `nominalHeader`, read from the same
declaration with their bounds. FN-2's bound condition pairs the
arguments with these, so both of its conditions judge one header. -/
def nominalParamsOf (sc : NameScope) : DeclId → Option (List XParam)
  | .program m n =>
    (inventoryScope sc.pr sc.l3 sc.p m n (fun k => k == .struct || k == .enum)).map fun decl =>
      expandParams decl decl.d.header.generics
  | id => ((Inventory.of []).find? id).map fun d =>
      d.tparams.map (XParam.ty "") ++ List.replicate d.cparams (XParam.c "" Ty.u64)

theorem nominalHeader_params (sc : NameScope) (id : DeclId) :
    nominalHeader sc id = (nominalParamsOf sc id).map (·.map kindOf) := by
  cases id <;> first
    | (simp [nominalHeader, constructionHeader, nominalParamsOf, header, Function.comp_def,
        kindOf]; done)
    | (simp only [nominalHeader, constructionHeader, nominalParamsOf, Option.map_map]; rfl)
    | (simp only [nominalHeader, constructionHeader, nominalParamsOf, Option.map_map]
       congr 1
       funext d
       simp [Function.comp_def, kindOf, List.map_replicate]
       all_goals
         generalize d.tparams = ts
         induction ts with
         | nil => rfl
         | cons _ _ ih => simp [List.replicate_succ, ih])

end L3

/-- The bounds of a declaration's type parameters after FN-3's expansion, in
order, a group introduction's type binders taking its interface's bounds. -/
def boundsOf (sc : NameScope) (d : DeclView) : List Bound :=
  (expandParams sc d.header.generics).filterMap fun
    | .ty _ b => some b
    | _ => none

/-- The integer type of a declaration's const parameter or const binder of a
spelling, an introduction's const binder taking its header parameter's. -/
def constParamTy (sc : NameScope) (name : String) : Option Ty :=
  (expandParams sc sc.d.header.generics).findSome? fun
    | .c n t => if n == name then some t else none
    | _ => none

/-- The declared type of a named constant in a place or a const term. -/
def namedConstTy (sc : NameScope) (m : ModId) (n : String) : Option Ty :=
  (constantScope sc m n).map fun source => elabTy! source none source.d.constTy

/-- A declaration's function parameters after FN-3's expansion, in order, by
their identities: a function parameter of an introduction is its function
parameter at that position of `Inst.fns` (part L13). -/
def fnBinders (sc : NameScope) : List String :=
  (expandParams sc sc.d.header.generics).filterMap fun
    | .fn n _ => some n
    | _ => none

/-- A binding member is fixed by its declaration and its ordinal. Two
members can name the same function with different arguments. -/
abbrev EntryId := DeclRef × Nat

/-- An argument of a written argument list after FN-3's expansion: a type; a
const argument (its spelling and location belong to ConstSlot), or a
function argument: a raw one with its written argument items, read
where it is written, a function parameter of the declaration that writes the
list, by its position among its expanded function parameters, or a resolved
function argument (`resolveFns`): a function with its complete expanded
argument list, read where that list is written, whose own function
arguments are resolved in turn. A binding entry's function is one, read in
the binding. Only that entry carries its origin for reuse on subsequent
visits in the same program. -/
inductive XArg where
  | ty (t : Ty)
  | c (a : CArg)
  | raw (q : Modules.Path) (items : List TyW)
  | formal (k : Nat)
  | entry (r : DeclRef) (args : List XArg) (origin : Option EntryId)

def XArg.kindOf : XArg → L3.Kind
  | .ty _ => .ty
  | .c _ => .const
  | .raw .. | .formal .. | .entry .. => .fn

def XArg.kind (x : XArg) : String := x.kindOf.text

/-- Elaborated items as expanded type and const arguments. -/
def TArg.toXArg : TArg → XArg
  | .ty t => .ty t
  | .c a => .c a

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
  let .ok _ := (bindingItems (L3.FullArguments.bound sc.p) sc r b).run [] | none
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

/-- An interface application's forwarded list [FN-3]: the binders of the
introduction it names, in order, then that introduction's function
parameters, by their positions among the declaration's expanded function
parameters. -/
def forwardedArgs (sc : NameScope) (gi : Nat) (g : Generic) : List XArg :=
  g.binders.map (fun b =>
    if Modules.isTypeId b then XArg.ty (.param (typeParamIndex sc.d b))
    else XArg.c (.param (constParamIndex sc.d b))) ++
  (Modules.indexed (fnBinders sc)).filterMap fun (k, n) =>
    if n.startsWith s!"#{gi}." then some (XArg.formal k) else none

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

/-- The tokens a written argument list holds: no function argument in it
nests deeper. -/
def tokensOf (items : List TyW) : Nat := items.foldl (fun n t => n + t.length) 0

/-- During one expansion a binding is read in its own scope just once.
The first record marks a visit in progress (a back edge fails), and the
second publishes the complete result, including failure. Lookup takes the
newest record. FN-3 condition 7 diagnoses cycles separately. -/
abbrev BindingMemo := List (BindingKey × Option (List XArg))

def readBinding (r : BindingKey) (read : Unit → StateM BindingMemo (Option (List XArg))) :
    StateM BindingMemo (Option (List XArg)) := do
  if let some result := (← get).lookup r then return result
  modify fun memo => (r, none) :: memo
  let result ← read ()
  modify fun memo => (r, result) :: memo
  return result

/-- Mark the roots selected by this binding. Forwarded members and
arguments supplied by other bindings keep their original origins. -/
def markEntries (r : DeclRef) (entries : List XArg) : List XArg :=
  (Modules.indexed entries).map fun
    | (j, .entry f args none) => .entry f args (some (r, j))
    | (_, x) => x

/-- The binding's application arguments precede its ordered entries. -/
def bindingMemberArg {α : Type} (b : DeclView) (j : Nat) (xs : List α) : Option α :=
  xs[xs.length - b.entries.length + j]?

mutual
/-- A binding's complete argument list [FN-3]: its application's arguments,
read in the binding, then each entry's function in written order, which
FN-3's condition 4 holds to its interface's member order, with its complete
argument list, read in the binding as `Expands` reads `entryItem`, every
function argument in it resolved (`resolveFns`). `depth` bounds the bindings
followed, as `bindingItems`' does: each step enters a binding on an acyclic
FN-3 path, which FN-3 condition 7 checks. -/
def bindingArgsAt : Nat → NameScope → DeclRef → DeclView → StateM BindingMemo (Option (List XArg))
  | 0, _, _, _ => pure none
  | d + 1, sc, r, b => readBinding ⟨r, b⟩ fun _ =>
    match scopeOf sc r b with
    | none => pure none
    | some bsc => do
      let some (app, _) := ((bindingItems (L3.FullArguments.bound sc.p) sc r b).run []).toOption | return none
      let items := b.entries.map entryItem
      let (some xs, _) ← expandArgsAt d bsc none b.site items | return none
      let some entries ← resolveFnsAt d bsc none b.site (tokensOf items + 1) xs | return none
      return some (app.map TArg.toXArg ++ markEntries r entries)
termination_by depth _ _ _ => (depth, 0, 0)

-- spec FN-3 c503cec1d105ce92
-- spec FN-3 df847661210f258a
/-- One written argument can supply zero or more positions. A failed
lookup keeps its resolution report. A malformed group or a failed
binding is diagnosed at its own use or declaration. -/
def expandItemAt (depth : Nat) (sc : NameScope) (pt : Point) (site : Site) (t : TyW) :
    StateM BindingMemo (Except (Option Rejection) (List XArg)) :=
  match t with
  | [.const k] => pure ((elabConst sc pt site k).map fun a => [XArg.c a])
  | .fnArg q n a :: rest =>
    match fnArgumentItems n a rest with
    | some (qualifier, items, []) =>
      match fnArgTarget sc q pt site qualifier with
      | .ok (.formal k) => if n != 0 then pure (.error none) else pure (.ok [.formal k])
      | _ => if a == 0 then pure (.ok [.raw q items]) else pure (.error none)
    | _ => pure (.error none)
  | .name q k :: rest =>
    match groupTarget sc pt site q with
    | some (.binding r b) => do
      if k != 0 then return .error none
      let some xs ← bindingArgsAt depth sc r b | return .error none
      return .ok xs
    | some (.iface r _) =>
      match takeItems (rest.length + 1) k rest with
      | some (items, []) =>
        match introductionOf sc r items with
        | some (gi, g) => pure (.ok (forwardedArgs sc gi g))
        | none => pure (.error none)
      | _ => pure (.error none)
    | none => pure ((elabTy sc pt site t).map fun a => [XArg.ty a])
  | _ => pure ((elabTy sc pt site t).map fun a => [XArg.ty a])
termination_by (depth, 1, 0)

/-- Resolve every item independently. Only a complete expansion supplies
positions for a parent's instantiation judgment [DIAG-4]. In particular,
an empty group gives `some []` and a failed child gives `none`. -/
def expandArgsAt (depth : Nat) (sc : NameScope) (pt : Point) (site : Site) (items : List TyW) :
    StateM BindingMemo (Option (List XArg) × List Rejection) := do
  let results ← items.mapM fun t => expandItemAt depth sc pt site t
  let groups : Option (List (List XArg)) := results.mapM Except.toOption
  return (groups.map List.flatten, results.filterMap fun | .error r => r | .ok _ => none)
termination_by (depth, 2, 0)

/-- An expanded list with each raw function argument resolved where the list
is written: its function by FN-3's lookup (`fnArgTarget`), and its written
arguments expanded and resolved in turn, at every depth. A written list
nests no deeper than its `fuel` tokens. -/
def resolveFnsAt (depth : Nat) (sc : NameScope) (pt : Point) (site : Site) :
    Nat → List XArg → StateM BindingMemo (Option (List XArg))
  | _, [] => pure (some [])
  | 0, .raw _ _ :: _ => pure none
  | f + 1, .raw q items :: rest => do
    let .ok target := fnArgTarget sc q pt site | return none
    if !target.takesArguments sc && !items.isEmpty then return none
    let arg ← match target with
      | .member r b j => do
        let some xs ← bindingArgsAt depth sc r b | return none
        pure (bindingMemberArg b j xs)
      | .formal k => pure (some (.formal k))
      | ordinary => do
        let some r := ordinary.ordinaryRef | return none
        let (some xs, _) ← expandArgsAt depth sc pt site items | return none
        let some args ← resolveFnsAt depth sc pt site f xs | return none
        pure (some (.entry r args none))
    let some arg := arg | return none
    let some more ← resolveFnsAt depth sc pt site (f + 1) rest | return none
    return some (arg :: more)
  | fuel, x :: rest => do
    let more ← resolveFnsAt depth sc pt site fuel rest
    return more.map (x :: ·)
termination_by fuel xs => (depth, 3 + fuel, xs.length)
end

/-- A written argument list after FN-3's expansion (`expandArgsAt`). -/
def expandArgs (sc : NameScope) (pt : Point) (site : Site) (items : List TyW) :
    Option (List XArg) × List Rejection :=
  (expandArgsAt (L3.FullArguments.bound sc.p + 1) sc pt site items).run' []

/-- Expand a call and resolve nested raw arguments in the same memo so a
binding can be reused across different levels of the written list. -/
def resolveFns (sc : NameScope) (pt : Point) (site : Site) (items : List TyW) :
    StateM BindingMemo (Option (List XArg)) := do
  let depth := L3.FullArguments.bound sc.p + 1
  let (some xs, _) ← expandArgsAt depth sc pt site items | return none
  resolveFnsAt depth sc pt site (tokensOf items + 1) xs

/-- A const argument's spelling, as CONST-1's fence writes it. -/
def Modules.ConstW.spelling (c : ConstW) : String :=
  let term : CTerm → String := fun
    | .num n => toString n
    | .name s => s
  match c.op with
  | none => term c.left
  | some (o, mode, r) => s!"{term c.left} {o}{mode} {term r}"

/-- The type and const arguments of an expanded list, in order. -/
def XArg.types (as : List XArg) : List Ty := as.filterMap fun | .ty t => some t | _ => none
def XArg.consts (as : List XArg) : List CArg := as.filterMap fun | .c a => some a | _ => none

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
def elaborate (sc : NameScope) (d : DeclView) : Decl :=
  let fld (x : FieldView) : Field := { name := x.name, ty := elabTy! sc none x.ty, readonly := x.readonly }
  { kind := if d.kind == .enum then .enum else .struct,
    isOpaque := d.isOpaque,
    modifier := d.modifier,
    tparams := boundsOf sc d,
    cparams := (constBinders d.header.generics).length,
    fields := (d.fields.filter (!·.payload)).map fld,
    variants := d.variants.map fun v => { name := v, fields := (d.fields.filter (·.variant == some v)).map fld } }

/-- The modules of a program's bound unit, in its module order. -/
def Modules.Program.unitModules (p : Program) : List ModId :=
  match Modules.boundUnit p with
  | .ok u => u.modules
  | _ => []

/-- Collect each module once, keeping its declarations in record order.
Distinct module identities can share a physical file key. -/
def nominalsFrom (ms : List ModId) (decls : ModId → List (FileId × DeclView)) :
    List (ModId × FileId × DeclView) :=
  ms.eraseDups.flatMap fun m =>
    ((decls m).filter fun x => x.2.kind == .struct || x.2.kind == .enum).map (m, ·)

/-- Every struct and enum in bound-unit and record order. -/
def Modules.Program.nominals (p : Program) : List (ModId × FileId × DeclView) :=
  nominalsFrom p.unitModules (moduleDecls p)

/-- A program's inventory: the prelude's and the host modules' declarations,
and each struct and enum its modules write that is not a host module's,
by its module and its name. -/
def Inventory.ofNominals (pr : Modules.Params) (l3 : L3Params) (p : Program)
    (ds : List (ModId × FileId × DeclView)) : Inventory :=
  ⟨Prelude.decls ++ Host.decls ++ (ds.filterMap fun (m, f, d) =>
    match DeclId.ofRef p.stdRoot (.decl m d.name) with
    | .program m' n => some (DeclId.program m' n, elaborate (NameScope.of pr l3 p m f d) d)
    | _ => none)⟩

def Inventory.ofProgram (pr : Modules.Params) (l3 : L3Params) (p : Program) : Inventory :=
  Inventory.ofNominals pr l3 p p.nominals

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
