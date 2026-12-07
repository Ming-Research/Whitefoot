import Whitefoot.Numeric

/-!
# The types the operation table names (a stand-in for part L3)

What the operation table reads of chapter 6's types: numeric types, `Bool`,
`unit`, the prelude's `Result` with its three error enums, live type
parameters with the numeric types their bounds admit, other named types, and
the storage shapes of the window rows. Part L3 models the types and the type
property table (TYPE-12) and replaces this file; until it does, the cells of
that table the operation rules read are the parameter `TypeCells`.
-/

namespace Kernel

/-- The error enums of the prelude a table row returns [PRE-1]. -/
inductive ErrTy where
  | overflow
  | divError
  | narrowError
  deriving DecidableEq, Repr

/-- A storage shape [TYPE-12]: a constant capacity when it has one. -/
inductive WinShape where
  | slots (n : Option Nat)
  | ring (n : Option Nat)
  | paged
  | segments
  | array (n : Nat)
  deriving DecidableEq, Repr

/-- A type, as the operation rules see it. -/
inductive OpTy where
  | num (t : NumTy)
  /-- A live type parameter and the numeric types its bound admits [FN-2]. -/
  | param (name : String) (bound : List NumTy)
  | bool
  | unit
  | result (ok : OpTy) (err : ErrTy)
  /-- Any other type, by its name. -/
  | named (name : String)
  /-- A window of a shape over an element type, or a box holding one. -/
  | window (shape : WinShape) (boxed : Bool) (elem : OpTy)
  deriving DecidableEq, Repr

namespace OpTy

/-- Whether the type is an integer T of the table: an integer type, or a
type parameter whose bound admits only integer types. -/
def intLike : OpTy → Bool
  | .num (.int _) => true
  | .param _ bound => !bound.isEmpty && bound.all NumTy.isInt
  | _ => false

/-- Whether the type is a float F: a float type, or a type parameter whose
bound admits only float types. -/
def floatLike : OpTy → Bool
  | .num (.float _) => true
  | .param _ bound => !bound.isEmpty && bound.all NumTy.isFloat
  | _ => false

/-- The numeric types a type stands for: itself, or what its bound admits. -/
def instances : OpTy → List NumTy
  | .num t => [t]
  | .param _ bound => bound
  | _ => []

end OpTy

/-- A written type argument of a conversion or of `finf` and `fnan`: a numeric
type, or a type parameter with the numeric types its bound admits. -/
inductive TyArg where
  | num (t : NumTy)
  | param (name : String) (bound : List NumTy)
  deriving DecidableEq, Repr

/-- The type a written argument names. -/
def TyArg.toOpTy : TyArg → OpTy
  | .num t => .num t
  | .param n b => .param n b

/-- The Subscript cell of a base type [TYPE-12]: its offset type and element
type, whether the length bounds the offset, whether the base holds an entry
under every key [SHARE-1], whether it selects a run of elements [REF-4], and
whether it is reached through the content operator [TYPE-7]. -/
structure SubscriptCell where
  offset : OpTy
  elem : OpTy
  bounded : Bool
  keyed : Bool
  run : Bool
  throughContent : Bool
  deriving DecidableEq, Repr

/-- The cells of the type property table the operation rules read, as a
parameter until part L3 models the table: the equality-type cell [OP-16]
and the Subscript cell. -/
structure TypeCells where
  eq : OpTy → Bool
  subscript : OpTy → Option SubscriptCell

end Kernel
