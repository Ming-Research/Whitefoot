module

public import Whitefoot.Value
public import Whitefoot.Types

/-!
# Numeric types and integer arithmetic (OP-17)

The eight integer types and the two float formats of the operation table, and
the integer arithmetic its rows compute with: over mathematical integers,
never by a host's fixed-width words, with the fixed-width wrap, truncating and
floor division, and the bit operations on K-bit two's complements written out
here. Which types exist and their properties are chapter 6's (part L3, `Ty`);
this file names only what the rows read of them.
-/

@[expose] public section


namespace Kernel

-- spec OP-17 3612ae6d6da88ac0
/-- The eight integer types [TYPE-1]. An integer T of the table is one of
these, of width K and range [m, M]: [-2^(K - 1), 2^(K - 1) - 1] when signed
and [0, 2^K - 1] when unsigned. A type parameter whose bound admits only
integer types [FN-2] is an integer T too (`isIntegerTy` in `OpRows.lean`),
and every instance substitutes one of these for it. -/
inductive IntTy where
  | i8 | i16 | i32 | i64 | u8 | u16 | u32 | u64
  deriving DecidableEq, Repr

-- spec OP-17 c28c2c40ceebcda4
/-- The two float formats [TYPE-1], IEEE 754 binary32 and binary64. A float F
of the table is one of these or a type parameter whose bound admits only float
types. -/
inductive FloatFmt where
  | f32 | f64
  deriving DecidableEq, Repr

/-- A numeric type: a conversion's written endpoints Src and Dst are two of
these, or type parameters so bounded [TYPE-5]. -/
inductive NumTy where
  | int (t : IntTy)
  | float (f : FloatFmt)
  deriving DecidableEq, Repr

namespace IntTy

/-- Every integer type. -/
def all : List IntTy := [.i8, .i16, .i32, .i64, .u8, .u16, .u32, .u64]

/-- The width K. -/
def bits : IntTy → Nat
  | .i8 | .u8 => 8
  | .i16 | .u16 => 16
  | .i32 | .u32 => 32
  | .i64 | .u64 => 64

/-- Whether the type is signed. -/
def signed : IntTy → Bool
  | .i8 | .i16 | .i32 | .i64 => true
  | .u8 | .u16 | .u32 | .u64 => false

/-- m: -2^(K - 1) when signed, 0 when unsigned. -/
def lo (t : IntTy) : Int :=
  if t.signed then -((2 ^ (t.bits - 1) : Nat) : Int) else 0

/-- M: 2^(K - 1) - 1 when signed, 2^K - 1 when unsigned. -/
def hi (t : IntTy) : Int :=
  if t.signed then ((2 ^ (t.bits - 1) : Nat) : Int) - 1 else ((2 ^ t.bits : Nat) : Int) - 1

/-- Whether an integer lies in [m, M]. -/
def mem (t : IntTy) (z : Int) : Bool :=
  decide (t.lo ≤ z) && decide (z ≤ t.hi)

/-- The integer type of a width and signedness. -/
def ofShape? (bits : Nat) (signed : Bool) : Option IntTy :=
  all.find? fun t => t.bits == bits && t.signed == signed

/-- The value of this type holding `z`. -/
def val (t : IntTy) (z : Int) : Owned := .int t.bits t.signed z

/-- The type as chapter 6 writes it. -/
def ty (t : IntTy) : Ty := .int t.bits t.signed

/-- The unsigned type of the same width. -/
def unsignedOf : IntTy → IntTy
  | .i8 | .u8 => .u8
  | .i16 | .u16 => .u16
  | .i32 | .u32 => .u32
  | .i64 | .u64 => .u64

end IntTy

namespace FloatFmt

/-- Both float formats. -/
def all : List FloatFmt := [.f32, .f64]

/-- The encoding's width. -/
def width : FloatFmt → Nat
  | .f32 => 32
  | .f64 => 64

/-- The exponent field's width. -/
def ebits : FloatFmt → Nat
  | .f32 => 8
  | .f64 => 11

/-- The fraction field's width. -/
def mbits : FloatFmt → Nat
  | .f32 => 23
  | .f64 => 52

/-- The precision p: 24 for `f32`, 53 for `f64`. -/
def prec (f : FloatFmt) : Nat := f.mbits + 1

/-- The exponent bias, also the largest exponent E: 127 and 1023. -/
def bias : FloatFmt → Nat
  | .f32 => 127
  | .f64 => 1023

/-- The least normal exponent: -126 and -1022. -/
def emin (f : FloatFmt) : Int := 1 - (f.bias : Int)

/-- The greatest normal exponent, the bias: 127 and 1023. -/
def emax (f : FloatFmt) : Int := f.bias

/-- The format of an encoding width. -/
def ofWidth? : Nat → Option FloatFmt
  | 32 => some .f32
  | 64 => some .f64
  | _ => none

/-- The value of this format with the encoding `b`. -/
def val (f : FloatFmt) (b : Nat) : Owned := .float f.width b

/-- The type as chapter 6 writes it. -/
def ty (f : FloatFmt) : Ty := .float f.width

end FloatFmt

namespace NumTy

/-- The ten numeric types, so the 100 ordered pairs of a conversion's
endpoints. -/
def all : List NumTy := IntTy.all.map .int ++ FloatFmt.all.map .float

/-- The type as chapter 6 writes it. -/
def ty : NumTy → Ty
  | .int t => t.ty
  | .float f => f.ty

/-- The numeric type a type is, when it is one. -/
def ofTy? : Ty → Option NumTy
  | .int b s => (IntTy.ofShape? b s).map .int
  | .float b => (FloatFmt.ofWidth? b).map .float
  | _ => none

/-- Whether the type is an integer type. -/
def isInt : NumTy → Bool
  | .int _ => true
  | .float _ => false

end NumTy

/-- A value's integer type and integer, when it is an integer. -/
def intOf? : Owned → Option (IntTy × Int)
  | .int b s v => (IntTy.ofShape? b s).map fun t => (t, v)
  | _ => none

/-- A value's float format and encoding, when it is a float. -/
def floatOf? : Owned → Option (FloatFmt × Nat)
  | .float w b => (FloatFmt.ofWidth? w).map fun f => (f, b)
  | _ => none

/-- z modulo n in [0, n), for n > 0. -/
def emodNat (z : Int) (n : Nat) : Nat :=
  if 0 ≤ z then z.toNat % n else (n - (-z).toNat % n) % n

-- spec OP-17 2c728c5088b9b304
/-- wrap_T(z): the value of T congruent to z modulo 2^K. -/
def wrap (t : IntTy) (z : Int) : Int :=
  let r := emodNat z (2 ^ t.bits)
  if t.signed && decide (2 ^ (t.bits - 1) ≤ r) then (r : Int) - ((2 ^ t.bits : Nat) : Int) else r

/-- The number of binary digits of n. -/
def bitlenNat (n : Nat) : Nat := if n == 0 then 0 else Nat.log2 n + 1

/-- bitlen(x): the number of binary digits of x >= 0, bitlen(0) = 0. -/
def bitlen (x : Int) : Int := (bitlenNat x.toNat : Nat)

/-- The quotient of a by b truncated toward zero; b = 0 gives 0, which no row
reads. -/
def tquot (a b : Int) : Int :=
  let q : Int := ((a.natAbs / b.natAbs : Nat) : Int)
  if decide (a < 0) == decide (b < 0) then q else -q

/-- floor(a / d) for d > 0. -/
def fdivNat (a : Int) (d : Nat) : Int :=
  if 0 ≤ a then ((a.toNat / d : Nat) : Int) else -((((-a).toNat + d - 1) / d : Nat) : Int)

/-- The K-bit two's complement of a value of T. -/
def twos (t : IntTy) (z : Int) : Nat := emodNat z (2 ^ t.bits)

/-- The value of T whose K bits are `n`'s low K bits. -/
def ofTwos (t : IntTy) (n : Nat) : Int := wrap t (n : Int)

/-- The bitwise and, or and exclusive or of two naturals, bit by bit from the
least significant, over k bits. -/
def bitwiseK (op : Bool → Bool → Bool) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, x, y =>
    (if op (x % 2 == 1) (y % 2 == 1) then 1 else 0) + 2 * bitwiseK op k (x / 2) (y / 2)

/-- The number of one bits among the low k bits of n. -/
def popcountK : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => n % 2 + popcountK k (n / 2)

/-- The number of zero bits below the lowest one bit among the low k bits of n,
and k when they are all zero. -/
def ctzK : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => if n % 2 == 1 then 0 else 1 + ctzK k (n / 2)

/-- The number of zero bits above the highest one bit among the low k bits of
n, and k when they are all zero. -/
def clzK (k n : Nat) : Nat := k - bitlenNat (n % 2 ^ k)

/-- The low `bytes` bytes of n in reverse order. -/
def bswapK (bytes : Nat) (n : Nat) : Nat :=
  (List.range bytes).foldl (fun acc i => acc * 256 + (n / 256 ^ i) % 256) 0

/-- The low k bits of n rotated left by s, for s < k. -/
def rotlK (k s n : Nat) : Nat :=
  ((n * 2 ^ s) % 2 ^ k) + (n % 2 ^ k) / 2 ^ (k - s)

-- spec OP-17 8e645f76193a3045
/-- Whether an integer fits i128: every hull, interval and condition is
computed over mathematical integers with i128 arithmetic [OP-17]. -/
def fitsI128 (z : Int) : Bool :=
  decide (-((2 ^ 127 : Nat) : Int) ≤ z) && decide (z ≤ ((2 ^ 127 : Nat) : Int) - 1)

end Kernel
