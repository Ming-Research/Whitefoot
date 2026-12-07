import Whitefoot.Equality
import Whitefoot.Layout

/-!
# Const items (CONST-2)

A const item's value, which its `cvalue` totally defines, is immutable static
storage for the program's lifetime: a root of its own that admits only reads
(`Access.admitted`, `Root.constant`).
-/

namespace Kernel

-- spec CONST-2 7540e216b91f44fa
-- spec CONST-2 2553b7d1ae37a189
-- spec CONST-2 63d0058011aaf646
/-- A `cvalue`: a numeric or unit literal, a STRING, an IDENT naming another
const, a list `[cvalue, ...]`, or a construction naming its type, for an enum
its variant, and each field's value in order. A float literal has no value of
the machine yet: the machine's values hold no float until part L5 gives the
float rows, so a const of a float type is outside this model. -/
inductive CValue where
  | num (n : Int)
  | unitLit
  | str (text : String)
  | ident (name : String)
  | list (items : List CValue)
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
  | .named _ _ cs => constCapacity cs
  | _ => none

/-- The value of a STRING: one `u8` element per byte of its UTF-8 encoding. -/
def stringBytes (text : String) : List Owned :=
  text.toUTF8.toList.map fun b => Owned.int 8 false b.toNat

mutual
-- spec CONST-2 1bb1cdecb03bdf0e
/-- The value a `cvalue` defines at a type, or `none` where it defines none: a
type whose Parts cell is `none` takes a literal of its range, or an IDENT
naming a const of exactly that type; a type whose Measures cell is `len
constant` takes exactly `len` entries of its element type, or, for `u8`
elements, a STRING whose UTF-8 byte length is `len`; a type whose Parts cell
is `fields owned` takes the construction naming exactly that type and writing
every field in declared order; a type whose Parts cell is `payload fields
owned`, the construction of one of its variants writing every payload field
in declared order. -/
def evalCV (inv : Inventory) (env : ConstEnv) : CValue → Ty → Option Owned
  | .num n, .int b s => if inRange b s n then some (.int b s n) else none
  | .unitLit, .unit => some .unit
  | .ident x, t =>
    match env.find? (·.1 == x) with
    | some (_, t', v) => if t' == t then some v else none
    | none => none
  | .list items, t =>
    match (rowOf inv t).measures, elementType inv t, constCapacityOf t with
    | [.lenConstant], some e, some n =>
      if items.length == n then
        (evalList inv env items e).map fun vs => Owned.agg false 0 (Parts.ofList (vs.map some))
      else none
    | _, _, _ => none
  | .str text, t =>
    match (rowOf inv t).measures, elementType inv t, constCapacityOf t with
    | [.lenConstant], some (.int 8 false), some n =>
      let bs := stringBytes text
      if bs.length == n then some (.agg false 0 (Parts.ofList (bs.map some))) else none
    | _, _, _ => none
  | .construct ty variant names values, t =>
    if ty != t then none else
    match (rowOf inv t).parts, inv.declOf t, t, variant with
    | .fieldsOwned, some decl, .named _ ts cs, none =>
      if names == decl.fields.map (·.name) then
        (evalFields inv env values (decl.fields.map fun f => f.ty.subst ts cs)).map
          fun vs => Owned.agg false 0 (Parts.ofList (vs.map some))
      else none
    | .payloadFieldsOwned, some decl, .named _ ts cs, some vn =>
      match variantIndex decl.variants vn, decl.variants.find? (·.name == vn) with
      | some tag, some v =>
        if names == v.fields.map (·.name) then
          (evalFields inv env values (v.fields.map fun f => f.ty.subst ts cs)).map
            fun vs => Owned.agg false tag (Parts.ofList (vs.map some))
        else none
      | _, _ => none
    | _, _, _, _ => none
  | _, _ => none

/-- `evalCV` of each entry at one element type. -/
def evalList (inv : Inventory) (env : ConstEnv) : List CValue → Ty → Option (List Owned)
  | [], _ => some []
  | c :: cs, e => do
    let v ← evalCV inv env c e
    let vs ← evalList inv env cs e
    pure (v :: vs)

/-- `evalCV` of each field value at its field's type, in order; as many values
as fields. -/
def evalFields (inv : Inventory) (env : ConstEnv) : List CValue → List Ty → Option (List Owned)
  | [], [] => some []
  | c :: cs, t :: ts => do
    let v ← evalCV inv env c t
    let vs ← evalFields inv env cs ts
    pure (v :: vs)
  | _, _ => none
end

mutual
/-- The consts a `cvalue` names. -/
def CValue.idents : CValue → List String
  | .ident x => [x]
  | .list items => CValue.identsList items
  | .construct _ _ _ values => CValue.identsList values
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
/-- The values of the consts, evaluated along the dependencies by
substitution: each pass evaluates each const whose `cvalue` names only consts
already evaluated, and there are as many passes as consts. A const whose
`cvalue` defines no value has none. Each value is the type's ordinary
representation, laid out once as read-only static storage. -/
def evalConsts (inv : Inventory) (items : List ConstItem) : ConstEnv :=
  (List.range items.length).foldl (fun (env : ConstEnv) _ =>
    items.foldl (fun (env : ConstEnv) c =>
      if env.any (·.1 == c.name) then env
      else if c.value.idents.all (fun x => env.any (·.1 == x)) then
        (match evalCV inv env c.value c.ty with
          | some v => env ++ [(c.name, c.ty, v)]
          | none => env)
      else env) env) ([] : ConstEnv)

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
