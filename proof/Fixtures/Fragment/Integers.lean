/-! Integer literal bounds and operator names for the fragment reader. -/

namespace Whitefoot

/-- The closed integer-type set `i8 i16 i32 i64 u8 u16 u32 u64`. -/
inductive IntTy where
  | i8 | i16 | i32 | i64 | u8 | u16 | u32 | u64
  deriving DecidableEq, Repr

namespace IntTy

/-- The width `K` of `iK` and `uK`. -/
def bits : IntTy → Nat
  | .i8 | .u8 => 8
  | .i16 | .u16 => 16
  | .i32 | .u32 => 32
  | .i64 | .u64 => 64

/-- Whether the type is one of the signed `iK`. -/
def signed : IntTy → Bool
  | .i8 | .i16 | .i32 | .i64 => true
  | .u8 | .u16 | .u32 | .u64 => false

/-- `MIN(T)`, the least member of the value set: `-2^(K-1)` for `iK`, `0` for `uK`. -/
def minVal (t : IntTy) : Int :=
  if t.signed then -((2 : Int) ^ (t.bits - 1)) else 0

/-- The greatest member of the value set: `2^(K-1)-1` for `iK`, `2^K-1` for `uK`. -/
def maxVal (t : IntTy) : Int :=
  if t.signed then (2 : Int) ^ (t.bits - 1) - 1 else (2 : Int) ^ t.bits - 1

/-- `z` belongs to T. Values are mathematical integers, never host-language
machine words. -/
def Mem (t : IntTy) (z : Int) : Prop :=
  t.minVal ≤ z ∧ z ≤ t.maxVal

instance (t : IntTy) (z : Int) : Decidable (t.Mem z) :=
  inferInstanceAs (Decidable (t.minVal ≤ z ∧ z ≤ t.maxVal))

end IntTy

/-- Add, subtract and multiply. -/
inductive ArithOp where
  | add | sub | mul
  deriving DecidableEq, Repr

/-- Division and remainder. -/
inductive DivOp where
  | div | rem
  deriving DecidableEq, Repr

/-- Negation and absolute value, defined for the signed types. -/
inductive UnaryOp where
  | neg | abs
  deriving DecidableEq, Repr

/-- The six integer comparisons, total and `Bool`-valued, over the operands'
mathematical values in T. The values of an unsigned T are nonnegative, so
mathematical order is unsigned order there. -/
inductive CmpOp where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

end Whitefoot
