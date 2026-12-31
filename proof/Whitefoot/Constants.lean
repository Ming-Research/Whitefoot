module

public import Whitefoot.Equality
public import Whitefoot.Layout
public import Whitefoot.Float

/-!
# Const items (CONST-2)

A const item's value, which its `cvalue` totally defines, is immutable static
storage for the program's lifetime: a root of its own that admits only reads
(`Access.admitted`, `Root.constant`).
-/

@[expose] public section


namespace Kernel

-- spec CONST-2 7540e216b91f44fa
-- spec CONST-2 2553b7d1ae37a189
-- spec CONST-2 63d0058011aaf646
/-- A `cvalue`: an integer literal with the type its suffix names [FORM-5], a
float literal with its text before the suffix and its suffix's width, a unit
literal, a STRING, an IDENT naming another const, a list `[cvalue, ...]`, or a
construction naming its type, for an enum its variant, and each field's value
in order. -/
inductive CValue where
  | num (n : Int) (suffix : Ty)
  | floatLit (text : String) (bits : Nat)
  | unitLit
  | str (text : String)
  | ident (name : String)
  | list (items : List CValue)
  /-- A complete prefix whose head or arguments failed to resolve. Its
  fields still contribute dependencies and it defines no value. -/
  | unresolved (names : List String) (values : List CValue)
  | construct (ty : Ty) (variant : Option String) (names : List String) (values : List CValue)
  deriving Repr

/-- A `const IDENT: type = cvalue;` item. -/
structure ConstItem where
  name : String
  ty : Ty
  value : CValue
  deriving Repr

-- spec CONST-2 ded184ecd40fb7b2
-- spec CONST-2 dc08b411ea5e6af8
/-- Whether a const item's type is admitted: none of its owned parts, the type
itself among them, has a Placement cell that excludes a const item. A type
whose declaration carries `nodrop`, or whose parts are linear, is admitted on
the same terms: no modifier enters the condition. -/
def ConstAdmitted (inv : Inventory) (t : Ty) : Prop :=
  ∀ u, OwnedPart inv t u → (rowOf inv u).placement.admits .constItem = true

/-- The consts already evaluated: each name with its type and its value. -/
abbrev ConstEnv := List (String × Ty × Owned)

/-- The index of a variant, by its name. -/
def variantIndex (vs : List Variant) (name : String) : Option Nat :=
  vs.findIdx? (·.name == name)

/-- The constant capacity of a nominal type that writes one. -/
def constCapacityOf : Ty → Option Nat
  | .named _ _ cs _ => constCapacity cs
  | _ => none

/-- The value of a STRING: one `u8` element per byte of its UTF-8 encoding. -/
def stringBytes (text : String) : List Owned :=
  text.toUTF8.toList.map fun b => Owned.int 8 false b.toNat

/-- Why a `cvalue` defines no value of a type: the innermost `cvalue` that
defines none and the type it is judged at. -/
inductive CFault where
  | noValue (cv : CValue) (ty : Ty)
  deriving Repr

mutual
-- spec CONST-2 42500d86fc6a18e5
/-- The value a `cvalue` defines at a type, or the fault where it defines none:
a type whose Parts cell is `none` takes a literal whose suffix names exactly
that type, an integer in the type's range or the float a float literal
denotes (`floatLiteralValue?`), or an IDENT naming a const of
exactly that type; a type whose Measures cell is `len
constant` takes exactly `len` entries of its element type, or, for `u8`
elements, a STRING whose UTF-8 byte length is `len`; a type whose Parts cell
is `fields owned` takes the construction naming exactly that type and writing
every field in declared order; a type whose Parts cell is `payload fields
owned`, the construction of one of its variants writing every payload field
in declared order. -/
def evalCV (inv : Inventory) (env : ConstEnv) : CValue → Ty → Except CFault Owned
  | .floatLit text bits, .float b =>
    match (numericShape s!"{text}_f{bits}").bind floatLiteralValue? with
    | some v => if bits == b then .ok v else .error (.noValue (.floatLit text bits) (.float b))
    | none => .error (.noValue (.floatLit text bits) (.float b))
  | .num n suffix, .int b s =>
    if suffix == .int b s && inRange b s n then .ok (.int b s n) else .error (.noValue (.num n suffix) (.int b s))
  | .unitLit, .unit => .ok .unit
  | .ident x, t =>
    match env.find? (·.1 == x) with
    | some (_, t', v) =>
      if (rowOf inv t).parts == .noStep && t' == t then .ok v else .error (.noValue (.ident x) t)
    | none => .error (.noValue (.ident x) t)
  | .list items, t =>
    match (rowOf inv t).measures, elementType inv t, constCapacityOf t with
    | [.lenConstant], some e, some n =>
      if items.length == n then
        (evalList inv env items e).map Owned.fullArray
      else .error (.noValue (.list items) t)
    | _, _, _ => .error (.noValue (.list items) t)
  | .str text, t =>
    match (rowOf inv t).measures, elementType inv t, constCapacityOf t with
    | [.lenConstant], some (.int 8 false), some n =>
      let bs := stringBytes text
      if bs.length == n then .ok (.fullArray bs)
      else .error (.noValue (.str text) t)
    | _, _, _ => .error (.noValue (.str text) t)
  | .construct ty variant names values, t =>
    let fault := CFault.noValue (.construct ty variant names values) t
    if ty != t then .error fault else
    match (rowOf inv t).parts, inv.declOf t, t, variant with
    | .fieldsOwned, some decl, .named _ ts cs fs, none =>
      if names == decl.fields.map (·.name) then
        (evalFields inv env values (decl.fields.map fun f => f.ty.subst ts cs fs) fault).map
          fun vs => Owned.agg false 0 (Parts.ofList (vs.map some))
      else .error fault
    | .payloadFieldsOwned, some decl, .named id ts cs fs, some vn =>
      match variantIndex (decl.variantsByTag id) vn, (decl.variantsByTag id).find? (·.name == vn) with
      | some tag, some v =>
        if names == v.fields.map (·.name) then
          (evalFields inv env values (v.fields.map fun f => f.ty.subst ts cs fs) fault).map
            fun vs => Owned.agg false tag (Parts.ofList (vs.map some))
        else .error fault
      | _, _ => .error fault
    | _, _, _, _ => .error fault
  | cv, t => .error (.noValue cv t)

/-- `evalCV` of each entry at one element type. -/
def evalList (inv : Inventory) (env : ConstEnv) : List CValue → Ty → Except CFault (List Owned)
  | [], _ => .ok []
  | c :: cs, e => do
    let v ← evalCV inv env c e
    let vs ← evalList inv env cs e
    pure (v :: vs)

/-- `evalCV` of each field value at its field's type, in order; as many values
as fields, else the construction's `fault`. -/
def evalFields (inv : Inventory) (env : ConstEnv) :
    List CValue → List Ty → CFault → Except CFault (List Owned)
  | [], [], _ => .ok []
  | c :: cs, t :: ts, fault => do
    let v ← evalCV inv env c t
    let vs ← evalFields inv env cs ts fault
    pure (v :: vs)
  | _, _, fault => .error fault
end

mutual
/-- The consts a `cvalue` names. -/
def CValue.idents : CValue → List String
  | .ident x => [x]
  | .list items => CValue.identsList items
  | .construct _ _ _ values | .unresolved _ values => CValue.identsList values
  | _ => []

def CValue.identsList : List CValue → List String
  | [] => []
  | c :: cs => CValue.idents c ++ CValue.identsList cs
end

/-- The consts reachable from a const's value through chains of consts, in at
most `fuel` steps. -/
def constReach (items : List ConstItem) : Nat → List String → List String
  | 0, seen => seen
  | n + 1, seen =>
    let next := seen.flatMap fun x =>
      ((items.find? (·.name == x)).map (·.value.idents)).getD []
    let more := next.filter (!seen.contains ·)
    if more.isEmpty then seen else constReach items n (seen ++ more.eraseDups)

-- spec CONST-2 51f80d2fbfbbed6c
/-- The first const in item order whose value depends on itself through some
chain of consts; the dependency graph is acyclic when there is none. -/
def firstOnCycle (items : List ConstItem) : Option String :=
  (items.find? fun c =>
    (constReach items items.length c.value.idents).contains c.name).map (·.name)

-- spec CONST-2 212e570bb7972bef
/-- The values of a module's consts, evaluated along the dependencies by
substitution from `seed`, the consts of other modules its lookups see, each
with its type and value: each pass evaluates each const whose `cvalue` names
only consts already evaluated, and there are as many passes as consts. A
const whose `cvalue` defines no value has none. Each value is the type's
ordinary representation, laid out once as read-only static storage. The
seed's names are not the module's own, as no two visible consts share a
spelling [TYPE-6]. -/
def evalConsts (inv : Inventory) (seed : ConstEnv) (items : List ConstItem) : ConstEnv :=
  (List.range items.length).foldl (fun (env : ConstEnv) _ =>
    items.foldl (fun (env : ConstEnv) c =>
      if env.any (·.1 == c.name) then env
      else if c.value.idents.all (fun x => env.any (·.1 == x)) then
        (match evalCV inv env c.value c.ty with
          | .ok v => env ++ [(c.name, c.ty, v)]
          | .error _ => env)
      else env) env) seed

-- spec CONST-2 1d433e51819e2f79
-- spec CONST-2 9023d70b1a93592b
/-- The reads of a const: by a subscript, a measure, a field suffix or a
reference to it, and, when its type is copy, as a whole value, which reads a
copy of it. A field or element read copies out a copy scalar and keeps the
whole-composite read rules for a composite. -/
inductive ConstRead where
  | subscript
  | measure
  | field
  | reference
  | whole
  deriving DecidableEq, Repr

/-- Whether a const of a type admits a read. -/
def constReadAdmitted (inv : Inventory) (t : Ty) : ConstRead → Bool
  | .whole => decideCopy inv [] t
  | _ => true

end Kernel
