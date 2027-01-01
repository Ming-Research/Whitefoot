module

public import Whitefoot.ArgumentReader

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

@[expose] public section


namespace Kernel

open Modules (genericBinders Program ModId FileId DeclView Site Rejection StmtW StmtKind Generic Param TyW WTok ConstW CTerm
  Target DeclRef FieldView TyRef TyTok)

/-! ## Written types -/

/-- The type a written type's items give in full, from its shape. The referent
of a reference is the run of its one element, which is no argument [TYPE-8].
A primitive type and a type parameter hold no argument. -/
def readTy (sc : NameScope) (pt : Point) (site : Site) : TyW → Ty → Option Ty
  | .run :: rest, .run _ e => (readTy sc pt site rest e).map (.run false)
  | t, .run p _ =>
    (L3.FullArguments.read sc pt site (L3.referentItems sc pt site t)).bind fun xs =>
      match L3.typeParts xs with
      | [e] => some (.run p e)
      | _ => none
  | t, .named .. =>
    (L3.FullArguments.read sc pt site [t]).bind fun xs =>
      match L3.typeParts xs with
      | [ty] => some ty
      | _ => none
  | _, shape => some shape

/-- A written type's elaboration at a point of its declaration: its shape's
failed lookup, or the type with every function argument it writes [FN-2]. A
type whose function arguments do not read is no type. FN-3 and FN-2 report
the fault where it is written. -/
def elabTy (sc : NameScope) (pt : Point) (site : Site) (t : TyW) : Except (Option Rejection) Ty :=
  match shapeTy sc pt site t with
  | .error e => .error e
  | .ok shape =>
    match readTy sc pt site t shape with
    | some ty => .ok ty
    | none => .error none

/-- The function arguments a written list gives after FN-3's expansion. -/
def writtenFns (sc : NameScope) (pt : Point) (site : Site) (items : List TyW) : Option (List FnTy) :=
  (L3.FullArguments.read sc pt site items).map L3.fnParts

/-- A written type's elaboration, with `unit` standing where the type does not
read in full. The stand-in is no fact about the type: what compares a declared
type reads `declaredTy`, which says whether there is one. -/
def elabTy! (sc : NameScope) (pt : Point) (t : TyW) : Ty :=
  match elabTy sc pt default t with
  | .ok ty => ty
  | .error _ => .unit

/-- The type a declaration writes for a parameter, a result, a field or a
const, or none where it does not read in full. The fault is reported where the
type is written, so a use of what it declares has no type to disagree with
[DIAG-4]. -/
def declaredTy (sc : NameScope) (t : TyW) : Option Ty :=
  match elabTy sc none default t with
  | .ok ty => some ty
  | .error _ => none

theorem declaredTy_some {sc : NameScope} {w : TyW} {t : Ty} (h : declaredTy sc w = some t) :
    elabTy! sc none w = t := by
  unfold declaredTy at h
  unfold elabTy!
  split at h <;> cases h
  rfl

theorem elabTy!_declared (sc : NameScope) (w : TyW) :
    elabTy! sc none w = (declaredTy sc w).getD .unit := by
  unfold elabTy! declaredTy
  cases elabTy sc none default w <;> rfl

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

/-- A generic list's positions (`paramHeads`) with each const parameter's
integer type read. A const binder that no const parameter of its header
supplies takes `u64` here. -/
def expandParams (sc : NameScope) (gs : List Generic) : List XParam :=
  (paramHeads sc gs).map fun
    | .ty n b => .ty n b
    | .c n (some (src, w)) => .c n (elabTy! src none w)
    | .c n none => .c n Ty.u64
    | .fn n s => .fn n s

namespace L3

theorem header_eq (sc : NameScope) :
    header sc = (expandParams sc sc.d.header.generics).map kindOf := by
  unfold header expandParams
  rw [List.map_map]
  refine List.map_congr_left fun h _ => ?_
  rcases h with _ | ⟨_, _ | _⟩ | _ <;> rfl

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
    | (simp [nominalHeader, constructionHeader, nominalParamsOf, header_eq, Function.comp_def,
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

/-- The declared type of a named constant in a place or a const term, where it
reads. -/
def namedConstTy (sc : NameScope) (m : ModId) (n : String) : Option Ty :=
  (constantScope sc m n).bind fun source => declaredTy source source.d.constTy

theorem fnBinders_eq (sc : NameScope) :
    fnBinders sc = (expandParams sc sc.d.header.generics).filterMap fun
      | .fn n _ => some n
      | _ => none := by
  unfold fnBinders expandParams
  rw [List.filterMap_map]
  congr 1
  funext h
  rcases h with _ | ⟨_, _ | _⟩ | _ <;> rfl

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

/-- An argument of a binding's interface application as an expanded one. An
interface's header holds no function parameter (FN-3 condition 8), so a
function argument has no position there. -/
def L3.Argument.toXArg : L3.Argument → Option XArg
  | .constant c => some (.c c)
  | a => (L3.typePart a).map .ty

/-- The type and const arguments of a binding's interface application, read
in the binding `bsc` with every function argument a type of them holds. -/
def bindingApplication (bsc : NameScope) (b : DeclView) : Option (List XArg) := do
  let (_, items) ← b.bindsTo
  let xs ← L3.FullArguments.read bsc none (b.sitesAt 0 0 b.site).argument items
  return xs.filterMap L3.Argument.toXArg

/-- A binding reader at a fixed depth. The argument readers use it
without changing the depth until they enter another binding. -/
abbrev BindingReader := NameScope → DeclRef → DeclView → StateM BindingMemo (Option (List XArg))

-- spec FN-3 c503cec1d105ce92
-- spec FN-3 df847661210f258a
/-- One written argument can supply zero or more positions. A failed
lookup keeps its resolution report. A malformed group or a failed
binding is diagnosed at its own use or declaration. -/
def expandItemWith (read : BindingReader) (sc : NameScope) (pt : Point) (site : Site) (t : TyW) :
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
      let some xs ← read sc r b | return .error none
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

/-- Resolve every item independently. Only a complete expansion supplies
positions for a parent's instantiation judgment [DIAG-4]. In particular,
an empty group gives `some []` and a failed child gives `none`. -/
def expandArgsWith (read : BindingReader) (sc : NameScope) (pt : Point) (site : Site) (items : List TyW) :
    StateM BindingMemo (Option (List XArg) × List Rejection) := do
  let results ← items.mapM fun t => expandItemWith read sc pt site t
  let groups : Option (List (List XArg)) := results.mapM Except.toOption
  return (groups.map List.flatten, results.filterMap fun | .error r => r | .ok _ => none)

/-- Traverse siblings in written order. Only raw arguments need a
recursive descent into a nested argument list. -/
abbrev RawReader := Modules.Path → List TyW → (Unit → StateM BindingMemo (Option (List XArg))) →
  StateM BindingMemo (Option (List XArg))

def resolveList (raw : RawReader) : List XArg → StateM BindingMemo (Option (List XArg))
  | [] => pure (some [])
  | .raw q items :: rest => raw q items fun _ => resolveList raw rest
  | x :: rest => do
    let more ← resolveList raw rest
    return more.map (x :: ·)

/-- An expanded list with each raw function argument resolved where the list
is written: its function by FN-3's lookup (`fnArgTarget`), and its written
arguments expanded and resolved in turn, at every depth. A written list
nests no deeper than its `fuel` tokens. -/
def resolveRaw (read : BindingReader) (sc : NameScope) (pt : Point) (site : Site) :
    Nat → RawReader
  | 0 => fun _ _ _ => pure none
  | f + 1 => fun q items tail => do
    let .ok target := fnArgTarget sc q pt site | return none
    if !target.takesArguments sc && !items.isEmpty then return none
    let arg ← match target with
      | .member r b j => do
        let some xs ← read sc r b | return none
        pure (bindingMemberArg b j xs)
      | .formal k => pure (some (.formal k))
      | ordinary => do
        let some r := ordinary.ordinaryRef | return none
        let (some xs, _) ← expandArgsWith read sc pt site items | return none
        let some args ← resolveList (resolveRaw read sc pt site f) xs | return none
        pure (some (.entry r args none))
    let some arg := arg | return none
    let some more ← tail () | return none
    return some (arg :: more)

/-- A binding's complete argument list [FN-3]: its application's arguments,
read in the binding, then each entry's function in written order, which
FN-3's condition 4 holds to its interface's member order, with its complete
argument list, read in the binding as `Expands` reads `entryItem`, every
function argument in it resolved (`resolveFns`). `depth` bounds the bindings
followed, as `bindingShapes`' does: each step enters a binding on an acyclic
FN-3 path, which FN-3 condition 7 checks. -/
def bindingArgsAt : Nat → BindingReader
  | 0 => fun _ _ _ => pure none
  | d + 1 => fun sc r b => readBinding ⟨r, b⟩ fun _ =>
    match scopeOf sc r b with
    | none => pure none
    | some bsc => do
      let some _ := ((bindingShapes (L3.FullArguments.bound sc.p) sc r b).run []).toOption | return none
      let some app := bindingApplication bsc b | return none
      let items := b.entries.map entryItem
      let (some xs, _) ← expandArgsWith (bindingArgsAt d) bsc none b.site items | return none
      let some entries ← resolveList (resolveRaw (bindingArgsAt d) bsc none b.site (tokensOf items + 1)) xs | return none
      return some (app ++ markEntries r entries)

def expandItemAt (depth : Nat) := expandItemWith (bindingArgsAt depth)

def expandArgsAt (depth : Nat) := expandArgsWith (bindingArgsAt depth)

def resolveFnsAt (depth : Nat) (sc : NameScope) (pt : Point) (site : Site) (fuel : Nat) :=
  resolveList (resolveRaw (bindingArgsAt depth) sc pt site fuel)

/-- The equations at the original depth and token bounds follow by
reduction, including the order in which the memo is threaded. -/
theorem bindingArgsAt_succ (d : Nat) (sc : NameScope) (r : DeclRef) (b : DeclView) :
    bindingArgsAt (d + 1) sc r b = (readBinding ⟨r, b⟩ fun _ =>
    match scopeOf sc r b with
    | none => pure none
    | some bsc => do
      let some _ := ((bindingShapes (L3.FullArguments.bound sc.p) sc r b).run []).toOption | return none
      let some app := bindingApplication bsc b | return none
      let items := b.entries.map entryItem
      let (some xs, _) ← expandArgsAt d bsc none b.site items | return none
      let some entries ← resolveFnsAt d bsc none b.site (tokensOf items + 1) xs | return none
      return some (app ++ markEntries r entries)) := rfl

theorem expandArgsAt_eq (depth : Nat) (sc : NameScope) (pt : Point) (site : Site) (items : List TyW) :
    expandArgsAt depth sc pt site items = (do
      let results ← items.mapM fun t => expandItemAt depth sc pt site t
      let groups : Option (List (List XArg)) := results.mapM Except.toOption
      return (groups.map List.flatten, results.filterMap fun | .error r => r | .ok _ => none)) := rfl

theorem resolveFnsAt_nil (d : Nat) (sc : NameScope) (pt : Point) (site : Site) (f : Nat) :
    resolveFnsAt d sc pt site f [] = pure (some []) := rfl

theorem resolveFnsAt_cons (depth : Nat) (sc : NameScope) (pt : Point) (site : Site) (fuel : Nat)
    (x : XArg) (rest : List XArg) :
    resolveFnsAt depth sc pt site fuel (x :: rest) =
    (match x, fuel with
    | .raw _ _, 0 => pure none
    | .raw q items, f + 1 => do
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
    | _, _ => do
      let more ← resolveFnsAt depth sc pt site fuel rest
      return more.map (x :: ·)) := by
  cases x <;> cases fuel <;> rfl

/-- A written argument list after FN-3's expansion (`expandArgsAt`). -/
def expandArgs (sc : NameScope) (pt : Point) (site : Site) (items : List TyW) :
    Option (List XArg) × List Rejection :=
  (expandArgsAt (L3.FullArguments.bound sc.p + 1) sc pt site items).run' []

/-- The kinds of the positions one written item gives, from what its expansion
gives [FN-2]. A written type takes one type position also where it is no
argument, because it nests a run or a function argument in it does not read. -/
def itemKinds (sc : NameScope) (pt : Point) (site : Site) (w : TyW) :
    Except (Option Rejection) (List XArg) → Option (List L3.Kind)
  | .ok xs => some (xs.map XArg.kindOf)
  | .error _ => (shapeTy sc pt site w).toOption.map fun _ => [.ty]

/-- The kinds of a written list's positions after FN-3's expansion. Every
comparison of a written list with a header's count and kinds reads them here
[FN-2 condition 1, FN-3 conditions 3 and 6, TYPE-5 condition 6, OP-7], so one
type that does not read in full does not hide it. What needs the arguments
themselves reads `expandArgs`. -/
def argumentKinds (sc : NameScope) (pt : Point) (site : Site) (items : List TyW) :
    Option (List L3.Kind) :=
  let kinds := (items.mapM fun w =>
    itemKinds sc pt site w <$> expandItemAt (L3.FullArguments.bound sc.p + 1) sc pt site w).run []
  (kinds.1.mapM id).map List.flatten

/-- One written item as FN-2 condition 2 judges it: the positions its
expansion gives, or for a type that does not read in full its shape. A
function argument is no part of a type's capabilities [TYPE-12]. -/
def judgedItem (sc : NameScope) (pt : Point) (site : Site) (w : TyW) : Option (List XArg) :=
  match (expandArgs sc pt site [w]).1 with
  | some xs => some xs
  | none => (shapeTy sc pt site w).toOption.map fun t => [XArg.ty t]

/-- The arguments FN-2 condition 2 judges in a written list, at the
positions `argumentKinds` counts, so one type that does not read in full
does not hide another argument's fault. -/
def judgedArgs (sc : NameScope) (pt : Point) (site : Site) (items : List TyW) : Option (List XArg) :=
  match (expandArgs sc pt site items).1 with
  | some xs => some xs
  | none => ((items.map (judgedItem sc pt site)).mapM id).map List.flatten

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

mutual
/-- A resolved function argument as a type holds it. A raw one names no
function until `resolveFns` reads it. -/
def XArg.fnTy : XArg → Option FnTy
  | .formal k => some (.param k)
  | .entry r args _ => some (.fn r (XArg.types args) (XArg.consts args) (XArg.fns args))
  | _ => none

/-- The function arguments of an expanded list, in order, each resolved. -/
def XArg.fns : List XArg → List FnTy
  | [] => []
  | a :: as => a.fnTy.toList ++ XArg.fns as
end

-- spec TYPE-2 1913cf19226c03dc
-- spec TYPE-2 36737be635bb5b9a
-- spec TYPE-2 82a11cabdc2891b6
-- spec TYPE-2 3f5120d2fb252669
-- spec TYPE-2 295ad915c2692abb
/-- The nominal type a struct or enum declaration declares, as the type
property table reads it: a struct's fields in declaration order, an enum's
variants each with its payload fields, the capability modifier the
declaration carries, whether a struct is `opaque`, which fields are
`readonly` and which have a declared type that reads, its type parameters'
bounds and its numbers of const parameters and of function parameters. The
Copy and Drop cells read the modifier (TYPE-12). -/
def elaborate (sc : NameScope) (d : DeclView) : Decl :=
  let fld (x : FieldView) : Field :=
    { name := x.name, ty := elabTy! sc none x.ty, readonly := x.readonly, reads := (declaredTy sc x.ty).isSome }
  { kind := if d.kind == .enum then .enum else .struct,
    isOpaque := d.isOpaque,
    modifier := d.modifier,
    tparams := boundsOf sc d,
    cparams := (constBinders d.header.generics).length,
    fparams := ((paramHeads sc d.header.generics).map ParamHead.kind).count .fn,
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
  | .fieldsInSequence, .named _ ts cs fs | .tagThenPayloads, .named _ ts cs fs =>
    match inv.declOf t with
    | some decl => decl.allFields.map fun f => (f.ty.subst ts cs fs, some f.name)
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

-- spec TYPE-2 d66c87d4372e3d54
-- spec TYPE-2 bdd44ce1055b7017
-- spec TYPE-2 c94bd5c7277d39cf
-- spec TYPE-2 1a29939a3aa59b9c
/-- Whether a nominal type is among its own proper owned parts other than
below a part whose Layout ceiling cell is a pair, since its own pair would
otherwise be read from itself, an element type's pair being read at capacity
zero too (`layoutStepTys`): a chain of fields and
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
  | .named d ts cs fs =>
    (if (rowOf inv (.named d ts cs fs)).placement == .noPlace then [Ty.named d ts cs fs] else []) ++
      noPlaceFormsList inv ts
  | .run p e => .run p e :: noPlaceForms inv e
  | _ => []

def noPlaceFormsList (inv : Inventory) : List Ty → List Ty
  | [] => []
  | t :: ts => noPlaceForms inv t ++ noPlaceFormsList inv ts
end

end Kernel
