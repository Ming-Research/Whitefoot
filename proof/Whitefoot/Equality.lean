import Whitefoot.Summaries
import Whitefoot.Value

/-!
# Value equality (OP-16)

Which values a type has (`HasType`), and the one value equality `==` over the
equality types.
-/

namespace Kernel

/-- Whether an integer lies in the range of its width and signedness. -/
def inRange (bits : Nat) (signed : Bool) (x : Int) : Bool :=
  if signed then decide (-((2 : Int) ^ (bits - 1)) ≤ x ∧ x < (2 : Int) ^ (bits - 1))
  else decide (0 ≤ x ∧ x < (2 : Int) ^ bits)

mutual
/-- The values of a type, over the machine's values [EXEC-1]: an integer in
its range, a float's encoding of its format's width, `unit`, a struct's fields
in order, an enum's variant tag and its
payload fields, a constant-capacity array's elements, a cell holding its
content in one allocation, and a handle for a type whose release ends one. A
fieldless opaque struct has one value, the empty node. -/
inductive HasType (inv : Inventory) : Ty → Owned → Prop where
  | int (bits : Nat) (signed : Bool) (x : Int) :
      inRange bits signed x = true → HasType inv (.int bits signed) (.int bits signed x)
  | float (bits : Nat) (x : Nat) :
      (bits = 32 ∨ bits = 64) → x < 2 ^ bits → HasType inv (.float bits) (.float bits x)
  | unit : HasType inv .unit .unit
  | struct_ (d : DeclId) (ts : List Ty) (cs : List CArg) (fas : List FnTy) (fs : List FnTy) (decl : Decl) (ps : Parts) :
      inv.find? d = some decl → (rowOf inv (.named d ts cs fas fs)).parts = .fieldsOwned →
      PartsTyped inv (decl.fields.map fun f => f.ty.subst ts cs fas fs) ps →
      HasType inv (.named d ts cs fas fs) (.agg false 0 ps)
  | fieldless (d : DeclId) (ts : List Ty) (cs : List CArg) (fas : List FnTy) (fs : List FnTy) :
      (rowOf inv (.named d ts cs fas fs)).parts = .noStep →
      (rowOf inv (.named d ts cs fas fs)).layout ≠ .na →
      HasType inv (.named d ts cs fas fs) (.agg false 0 .nil)
  | enum_ (d : DeclId) (ts : List Ty) (cs : List CArg) (fas : List FnTy) (fs : List FnTy) (decl : Decl) (tag : Nat) (v : Variant)
      (ps : Parts) :
      inv.find? d = some decl → (rowOf inv (.named d ts cs fas fs)).parts = .payloadFieldsOwned →
      decl.variants[tag]? = some v →
      PartsTyped inv (v.fields.map fun f => f.ty.subst ts cs fas fs) ps →
      HasType inv (.named d ts cs fas fs) (.agg false tag ps)
  | array (e : Ty) (n : Nat) (ps : Parts) :
      PartsTyped inv (List.replicate n e) ps →
      HasType inv (.named (.prelude "Array") [e] [.lit n] []) (.arrayParts n ps)
  | box (e : Ty) (v : Owned) :
      HasType inv e v → HasType inv (.named (.prelude "Box") [e] [] []) (.agg true 0 (.full v .nil))
  | handle (t : Ty) (o : ObjId) :
      (rowOf inv t).release = .handle → HasType inv t (.handle o)

/-- Parts holding values of the types in order, each holding a value. -/
inductive PartsTyped (inv : Inventory) : List Ty → Parts → Prop where
  | nil : PartsTyped inv [] .nil
  | cons (t : Ty) (ts : List Ty) (v : Owned) (ps : Parts) :
      HasType inv t v → PartsTyped inv ts ps → PartsTyped inv (t :: ts) (.full v ps)
end

mutual
-- spec OP-16 6ce4be36140014dc
-- spec OP-16 b701dee9de770fa7
/-- `a == b`: whether two values are the same value [EXEC-1], comparing the
held variant and then the parts pairwise, integers as mathematical integers.
It reads only the two values, evaluates no function and converts nothing, so
it is pure and total; `a != b` is its complement (`neqValue`). The order of
the comparisons is not observable. -/
def eqValue : Owned → Owned → Bool
  | .int b s x, .int b' s' y => b == b' && s == s' && x == y
  | .unit, .unit => true
  | .handle o, .handle o' => o == o'
  | .agg h t ps, .agg h' t' qs => h == h' && t == t' && eqParts ps qs
  | _, _ => false

/-- `eqValue` over parts, pairwise; a part holding no value is never compared
with one holding a value. -/
def eqParts : Parts → Parts → Bool
  | .nil, .nil => true
  | .full v r, .full w s => eqValue v w && eqParts r s
  | .vacant r, .vacant s => eqParts r s
  | _, _ => false
end

/-- `a != b`, the exact Boolean complement of `a == b`. -/
def neqValue (a b : Owned) : Bool := !eqValue a b

-- spec OP-16 07938127e5a434cc
/-- The repair of an `==` whose operand type is not an equality type: the
first owned part one step below it, in declaration order, that is not one, or
the type itself where every such part is one (its own row or declaration
removing the capability). -/
def eqRepairPart (inv : Inventory) (ctx : List Bound) (t : Ty) : Option Ty :=
  if decideEq inv ctx t then none
  else
    match (ownedStepTys inv t).find? fun u => !decideEq inv ctx u with
    | some u => some u
    | none => some t

-- spec OP-16 db2aa716e831b034
/-- The ordering operations compare integers only: whether a type has them. -/
def hasOrdering : Ty → Bool
  | .int _ _ => true
  | _ => false

end Kernel
