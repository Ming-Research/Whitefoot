import Whitefoot.Store

/-!
# What the relation language reads from other chapters (part L7)

The relation language of chapter 10 reads values and places as the machine of
chapter 2 holds them: `Owned`, `Held`, `Place` and `Store`. Everything else it
reads is stated by other chapters, and `RelSetting` collects it. Each field
names the rule that states it and the part of the model that defines it.
Until a setting is built from those parts' definitions, every statement of
part L7 quantifies over all settings, and a fixture gives a setting of its
own. Part L3 is built: `research/investigations/spec-redesign/LEAN-L7.md`
names the definition of L3 that each field it fills takes.

What chapter 9 gives a place (its parameters and their modes, the rows that
write a referent, the instance after substitution and a formal's binding) is
not here: it is `PlaceCtx` in `Contract.lean`, which part L6 will fill.
-/

namespace Kernel

/-- A value as a relation reads it [REL-2]: an integer is its mathematical
value, whatever its width and signedness, and any other value is the
machine's value. -/
inductive Val where
  | int (z : Int)
  | other (v : Owned)

namespace Val

/-- The value a relation reads from a machine value. -/
def ofOwned : Owned → Val
  | .int _ _ z => .int z
  | v => .other v

/-- The integer, for an integer value. -/
def asInt : Val → Option Int
  | .int z => some z
  | .other _ => none

end Val

/-- What chapter 10 reads from other chapters. -/
structure RelSetting where
  /-- A type (chapter 6, part L3). -/
  Ty : Type
  /-- Whether two types are one type (L3). -/
  sameTy : Ty → Ty → Bool
  /-- The type a written type name or type argument names, after
  substitution [FN-2] (L3, L6). -/
  named : String → Option Ty
  /-- The integer type of a width and a signedness, the type of a typed
  integer literal (L3). -/
  int : Nat → Bool → Ty
  /-- The float type of a format's width, the type of a float literal, where
  the setting has float types (L3). -/
  float : Nat → Option Ty := fun _ => none
  /-- Whether a type is an integer type (L3). -/
  isInteger : Ty → Bool
  /-- Whether a type is an unsigned integer type, which a certificate's
  multiplicity must have [PRF-1] (L3). -/
  unsigned : Ty → Bool
  /-- Whether a type is an equality type [OP-16] (L3). -/
  isEquality : Ty → Bool
  /-- The variants of a type that has them, in declaration order; a value
  holding the `k`th is an aggregate with tag `k` [TYPE-12] (L3). -/
  variants : Ty → Option (List String)
  /-- A declared field of a type: the index of its part and its type (L3). -/
  field : Ty → String → Option (Nat × Ty)
  /-- A declared field of a variant of a type: the index of its part and its
  type (L3). -/
  payloadField : Ty → String → String → Option (Nat × Ty)
  /-- Whether a field of a type is accessible where the relation is written
  [MOD-5] (L13). -/
  accessible : Ty → String → Bool
  /-- The referent's type of a reference type [TYPE-7] (L3, L4). -/
  referent : Ty → Option Ty
  /-- The element type of a type a subscript selects in (L3). -/
  element : Ty → Option Ty
  /-- Path to the slot aggregate. A private logical projection uses the
  aggregate itself, while storage puts its slots beside the descriptor. -/
  slotsPath : Ty → Path := fun _ => [Layout.slots]
  /-- TYPE-12's physical index within that aggregate, when the slot exists. -/
  slot : Ty → Owned → Int → Option Nat
  /-- Whether a type has a measure of a name, TYPE-12's measures column (L3). -/
  hasMeasure : Ty → String → Bool
  /-- A measure's value in a value of the type (L3). -/
  measure : Ty → String → Owned → Option Int
  /-- What part L4 defines over the execution so far, which reference
  validity reads [REF-2]. -/
  History : Type
  /-- Whether the reference a root holds is valid [REF-2] (L4). Validity is a
  fact about the reference, established where it is formed, so it is no
  function of the target place and the store. -/
  refValid : History → Root → Bool
  /-- An operation table row's result type at its type arguments and operand
  types, when the row admits them [OP-17] (L5). -/
  rowType : String → List Ty → List Ty → Option Ty
  /-- Whether a row's domain holds for every operand of its operand types at
  its type arguments [REL-2] (L5). -/
  rowTotal : String → List Ty → Bool
  /-- Whether a row is a domain query [OP-17] (L5). -/
  rowQuery : String → Bool
  /-- A row's Result value at its type arguments, its operands' types and its
  operand values, where its Domain admits them [OP-17] (L5). A relation reads
  an integer as its mathematical value alone, so the operands' types give
  each its width and signedness, which an integer row's value reads. -/
  rowValue : String → List Ty → List Ty → List Val → Option Val
  /-- The type of a named const [CONST-2] or an integer const generic
  [MSR-6], and the integer it folds to where its type is an integer, which
  REL-2 folds and REL-5 types where no store is (L3). A named const's value,
  of any type, is the machine's: a read rooted at it starts at its place
  `Root.constant` in a store. The key is a bare spelling, while a const
  generic's value belongs to one function instance, so the part that gives
  instances (L6) resolves const generics per instance before they reach a
  setting, or gives their values with the instance. -/
  constant : String → Option (Ty × Option Int)
  /-- An invariant a type carries [INV-2]: one the type declares, or one the
  type of one of its owned parts declares, lifted to the path that reaches
  that part (L11). -/
  Carried : Type
  /-- The invariants a type carries, in the carried set's order: by path, a
  shorter path first, then in the declaring type's order [INV-2] (L11). -/
  carries : Ty → List Carried

/-- The nonempty machine path to a physical slot of this type. -/
def RelSetting.slotPath (σ : RelSetting) (ty : σ.Ty) (i : Nat) : Path :=
  σ.slotsPath ty ++ [i]

end Kernel
