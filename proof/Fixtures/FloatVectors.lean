import Whitefoot.OpTable

/-!
# The float rows against Lean's floats and fixed vectors (part L5)

Each float row of the operation table, applied through `Op.apply`, against a
reference that does not use the model's own arithmetic:

| Rows | Reference |
| --- | --- |
| `fadd.strict`, `fsub.strict`, `fmul.strict`, `fdiv.strict`, `fsqrt.strict`, `ffloor`, `fceil`, the six comparisons, `cvt.nearest` from `i64` and `u64` to `f64`, `cvt` and `cvt.nearest` between `f64` and `f32` | Lean's `Float` and `Float32`, on every pair of the edge encodings below |
| `ftrunc` | `Float.ceil` below zero and `Float.floor` elsewhere |
| `froundeven` | fixed vectors, IEEE 754 roundToIntegralTiesToEven |
| `fneg`, `fabs`, `fcopysign`, the float `reinterpret` | `BitVec` expressions on the sign bit |
| `ffma.strict` | fixed vectors whose one rounding differs from two |
| `frem` | fixed vectors of C `fmod`, which is exact |
| `fmin`, `fmax` | fixed vectors with zeros of both signs and NaN |
| `cvt`, `cvt.checked` and `cvt.defined` from a float or into one | fixed vectors at the Domain's edges |
| `finf`, `fnan` and the NaN conversions | the canonical quiet NaN's bits, under two NaN rules |

A result that is not a NaN must have the reference's bits; where the
reference gives a NaN, the model's result must be a NaN, the specification
leaving its bits to the NaN rule. Lean's core has no `fma`, `fmod`, `trunc`,
round-half-even, `fmin` or `fmax` on floats, so those rows take fixed vectors,
whose expected encodings were computed with exact rational arithmetic.
-/

namespace FloatVectors

open Kernel

/-- Fails the build with the first failures when there are any. -/
def expect (what : String) (fails : List String) : IO Unit :=
  unless fails.isEmpty do
    throw <| IO.userError s!"{what}: {fails.length} failures, the first {fails.take 6}"

def f64t : Ty := .float 64
def f32t : Ty := .float 32
def i64t : Ty := .int 64 true
def u64t : Ty := .int 64 false

/-- A rule that picks the signalling NaN with payload 1. -/
def otherRule : NanRule := ⟨fun f _ => infBits f false + 1⟩

/-- The encoding a float row gives at operand encodings. -/
def run (n : NanRule) (o : Op) (f : FloatFmt) (targs : List Ty) (bs : List Nat) : Option Nat :=
  match o.apply n targs (bs.map f.val) with
  | some (.float _ b) => some b
  | _ => none

/-- Whether a result agrees with a reference encoding: the same bits, or both
a NaN. -/
def agrees (f : FloatFmt) (model : Option Nat) (ref : Nat) : Bool :=
  match model with
  | some b => b == ref || (isNaNBits f b && isNaNBits f ref)
  | none => false

def hex (n : Nat) : String := (Nat.toDigits 16 n).foldl String.push "0x"

/-- Zeros, the extreme subnormals and normals, ones, values near 2^p, a tie
of 2^p + 1, the largest finite values, the infinities, quiet and signalling
NaNs and a negative NaN with a payload. -/
def edges64 : List Nat :=
  [0x0, 0x8000000000000000, 0x1, 0x8000000000000001, 0xFFFFFFFFFFFFF, 0x800FFFFFFFFFFFFF,
   0x10000000000000, 0x8010000000000000, 0x3FF0000000000000, 0xBFF0000000000000,
   0x3FF0000000000001, 0x3FF8000000000000, 0xC000000000000000, 0x4008000000000000,
   0x3FB999999999999A, 0x4202A05F20000000, 0xC01D000000000000, 0x4330000000000000,
   0x4330000000000001, 0x433FFFFFFFFFFFFF, 0x4340000000000000, 0x3FE0000000000000,
   0xBFE0000000000000, 0x4004000000000000, 0x7FEFFFFFFFFFFFFF, 0xFFEFFFFFFFFFFFFF,
   0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8000000000000, 0x7FF0000000000001,
   0xFFF8000000000005]

def edges32 : List Nat :=
  [0x0, 0x80000000, 0x1, 0x80000001, 0x7FFFFF, 0x807FFFFF, 0x800000, 0x80800000,
   0x3F800000, 0xBF800000, 0x3F800001, 0x3FC00000, 0xC0000000, 0x40400000, 0x3DCCCCCD,
   0x501502F9, 0xC0E80000, 0x4B000000, 0x4B000001, 0x4B7FFFFF, 0x4B800000, 0x3F000000,
   0xBF000000, 0x40200000, 0x7F7FFFFF, 0xFF7FFFFF, 0x7F800000, 0xFF800000, 0x7FC00000,
   0x7F800001, 0xFFC00005]

def d (b : Nat) : Float := Float.ofBits b.toUInt64
def s (b : Nat) : Float32 := Float32.ofBits b.toUInt32
def bitsD (x : Float) : Nat := x.toBits.toNat
def bitsS (x : Float32) : Nat := x.toBits.toNat

def arith64 : Op → Float → Float → Float
  | .fsub => (· - ·)
  | .fmul => (· * ·)
  | .fdiv => (· / ·)
  | _ => (· + ·)

def arith32 : Op → Float32 → Float32 → Float32
  | .fsub => (· - ·)
  | .fmul => (· * ·)
  | .fdiv => (· / ·)
  | _ => (· + ·)

def arithFails : List String :=
  [Op.fadd, .fsub, .fmul, .fdiv].flatMap fun o =>
    (edges64.flatMap fun a => edges64.filterMap fun b =>
      if agrees .f64 (run .canonical o .f64 [] [a, b]) (bitsD (arith64 o (d a) (d b))) then none
      else some s!"{o.spelling} f64 {hex a} {hex b}") ++
    (edges32.flatMap fun a => edges32.filterMap fun b =>
      if agrees .f32 (run .canonical o .f32 [] [a, b]) (bitsS (arith32 o (s a) (s b))) then none
      else some s!"{o.spelling} f32 {hex a} {hex b}")

#eval expect "fadd, fsub, fmul and fdiv against Float and Float32" arithFails

def trunc64 (x : Float) : Float := if x < 0 then x.ceil else x.floor
def trunc32 (x : Float32) : Float32 := if x < 0 then x.ceil else x.floor

def unary64 : Op → Float → Float
  | .fsqrt => Float.sqrt
  | .ffloor => Float.floor
  | .fceil => Float.ceil
  | _ => trunc64

def unary32 : Op → Float32 → Float32
  | .fsqrt => Float32.sqrt
  | .ffloor => Float32.floor
  | .fceil => Float32.ceil
  | _ => trunc32

def unaryFails : List String :=
  [Op.fsqrt, .ffloor, .fceil, .ftrunc].flatMap fun o =>
    (edges64.filterMap fun a =>
      if agrees .f64 (run .canonical o .f64 [] [a]) (bitsD (unary64 o (d a))) then none
      else some s!"{o.spelling} f64 {hex a}") ++
    (edges32.filterMap fun a =>
      if agrees .f32 (run .canonical o .f32 [] [a]) (bitsS (unary32 o (s a))) then none
      else some s!"{o.spelling} f32 {hex a}")

#eval expect "fsqrt, ffloor, fceil and ftrunc against Float and Float32" unaryFails

def cmp64 : Op → Float → Float → Bool
  | .feq, x, y => x == y
  | .flt, x, y => decide (x < y)
  | .fle, x, y => decide (x ≤ y)
  | .fgt, x, y => decide (y < x)
  | .fge, x, y => decide (y ≤ x)
  | _, x, y => !(x == y)

def cmp32 : Op → Float32 → Float32 → Bool
  | .feq, x, y => x == y
  | .flt, x, y => decide (x < y)
  | .fle, x, y => decide (x ≤ y)
  | .fgt, x, y => decide (y < x)
  | .fge, x, y => decide (y ≤ x)
  | _, x, y => !(x == y)

def cmpFails : List String :=
  [Op.feq, .flt, .fle, .fgt, .fge, .fne].flatMap fun o =>
    (edges64.flatMap fun a => edges64.filterMap fun b =>
      if o.apply .canonical [] [FloatFmt.f64.val a, FloatFmt.f64.val b] == some (Owned.bool (cmp64 o (d a) (d b)))
      then none else some s!"{o.spelling} f64 {hex a} {hex b}") ++
    (edges32.flatMap fun a => edges32.filterMap fun b =>
      if o.apply .canonical [] [FloatFmt.f32.val a, FloatFmt.f32.val b] == some (Owned.bool (cmp32 o (s a) (s b)))
      then none else some s!"{o.spelling} f32 {hex a} {hex b}")

#eval expect "the comparisons against Float and Float32" cmpFails

/-- Integers whose nearest `f64` is a tie, a rounding, or exact. -/
def ints : List Int :=
  [0, 1, -1, 2 ^ 53, 2 ^ 53 + 1, 2 ^ 53 + 3, 2 ^ 63 - 1, -(2 ^ 63), 2 ^ 62 + 2 ^ 10 + 1,
   12345678901234567, -98765432109876543, -(2 ^ 53) - 1]

def nativeOfInt (z : Int) : Float :=
  if z < 0 then -(z.natAbs.toUInt64.toFloat) else z.toNat.toUInt64.toFloat

def nearestFails : List String :=
  (ints.filterMap fun z =>
    if agrees .f64 (match Op.cvtNearest.apply .canonical [i64t, f64t] [.int 64 true z] with
        | some (.float _ b) => some b
        | _ => none) (bitsD (nativeOfInt z)) then none
    else some s!"cvt.nearest i64 {z}") ++
  ((ints.filter (0 ≤ ·)).filterMap fun z =>
    if agrees .f64 (match Op.cvtNearest.apply .canonical [u64t, f64t] [.int 64 false z] with
        | some (.float _ b) => some b
        | _ => none) (bitsD (nativeOfInt z)) then none
    else some s!"cvt.nearest u64 {z}") ++
  (edges64.filterMap fun a =>
    if agrees .f32 (run .canonical .cvtNearest .f64 [f64t, f32t] [a]) (bitsS (d a).toFloat32) then none
    else some s!"cvt.nearest f64 to f32 {hex a}") ++
  (edges32.filterMap fun a =>
    if agrees .f64 (run .canonical .cvt .f32 [f32t, f64t] [a]) (bitsD (s a).toFloat) then none
    else some s!"cvt f32 to f64 {hex a}")

#eval expect "cvt.nearest and cvt between integers, f64 and f32 against Float" nearestFails

/-! ## Sign-bit rows against `BitVec` -/

def signFails : List String :=
  (edges64.flatMap fun a => edges64.filterMap fun b =>
    let x := BitVec.ofNat 64 a
    let y := BitVec.ofNat 64 b
    let sign := BitVec.ofNat 64 (2 ^ 63)
    let ok :=
      run .canonical .fneg .f64 [] [a] == some (x ^^^ sign).toNat &&
      run .canonical .fabs .f64 [] [a] == some (x &&& ~~~sign).toNat &&
      run .canonical .fcopysign .f64 [] [a, b] == some ((x &&& ~~~sign) ||| (y &&& sign)).toNat &&
      Op.reinterpret.apply .canonical [f64t, u64t] [FloatFmt.f64.val a] == some (.int 64 false x.toNat) &&
      Op.reinterpret.apply .canonical [f64t, i64t] [FloatFmt.f64.val a] == some (.int 64 true x.toInt)
    if ok then none else some s!"f64 {hex a} {hex b}") ++
  (edges32.flatMap fun a => edges32.filterMap fun b =>
    let x := BitVec.ofNat 32 a
    let y := BitVec.ofNat 32 b
    let sign := BitVec.ofNat 32 (2 ^ 31)
    let ok :=
      run .canonical .fneg .f32 [] [a] == some (x ^^^ sign).toNat &&
      run .canonical .fabs .f32 [] [a] == some (x &&& ~~~sign).toNat &&
      run .canonical .fcopysign .f32 [] [a, b] == some ((x &&& ~~~sign) ||| (y &&& sign)).toNat
    if ok then none else some s!"f32 {hex a} {hex b}")

#eval expect "fneg, fabs, fcopysign and reinterpret against BitVec" signFails

/-! ## Fixed vectors -/

/-- An operation, its format, its operand encodings and its expected
encoding, `none` for a NaN. -/
structure Vec where
  op : Op
  fmt : FloatFmt
  args : List Nat
  out : Option Nat

def nanOut : Option Nat := none

def vecs : List Vec :=
  -- ffma.strict: one rounding, where two would give 0.
  [⟨.ffma, .f64, [0x3FF0000000400000, 0x3FF0000000400000, 0xBFF0000000800000], some 0x3C30000000000000⟩,
   ⟨.ffma, .f64, [0x3FB999999999999A, 0x4024000000000000, 0xBFF0000000000000], some 0x3C90000000000000⟩,
   ⟨.ffma, .f64, [0x4000000000000000, 0x4008000000000000, 0x4010000000000000], some 0x4024000000000000⟩,
   ⟨.ffma, .f64, [0x0, 0xBFF0000000000000, 0x0], some 0x0⟩,
   ⟨.ffma, .f64, [0x8000000000000000, 0x3FF0000000000000, 0x8000000000000000], some 0x8000000000000000⟩,
   ⟨.ffma, .f64, [0x7FF0000000000000, 0x0, 0x3FF0000000000000], nanOut⟩,
   ⟨.ffma, .f32, [0x3F800800, 0x3F800800, 0xBF801000], some 0x33800000⟩,
   ⟨.ffma, .f32, [0x40000000, 0x40400000, 0x40800000], some 0x41200000⟩,
   -- frem: C fmod.
   ⟨.frem, .f64, [0x4016000000000000, 0x4000000000000000], some 0x3FF8000000000000⟩,
   ⟨.frem, .f64, [0xC016000000000000, 0x4000000000000000], some 0xBFF8000000000000⟩,
   ⟨.frem, .f64, [0x4014000000000000, 0x0], nanOut⟩,
   ⟨.frem, .f64, [0x7FF0000000000000, 0x4000000000000000], nanOut⟩,
   ⟨.frem, .f64, [0x4000000000000000, 0x7FF0000000000000], some 0x4000000000000000⟩,
   ⟨.frem, .f64, [0x8000000000000000, 0x4008000000000000], some 0x8000000000000000⟩,
   ⟨.frem, .f64, [0x7E37E43C8800759C, 0x4008000000000000], some 0x0⟩,
   ⟨.frem, .f64, [0x401C000000000000, 0xC004000000000000], some 0x4000000000000000⟩,
   ⟨.frem, .f64, [0x3FB999999999999A, 0x3F9EB851EB851EB8], some 0x3F847AE147AE1480⟩,
   ⟨.frem, .f64, [0x7FF8000000000000, 0x4000000000000000], nanOut⟩,
   -- fmin and fmax: -0 below +0, NaN when either is.
   ⟨.fmin, .f64, [0x8000000000000000, 0x0], some 0x8000000000000000⟩,
   ⟨.fmin, .f64, [0x0, 0x8000000000000000], some 0x8000000000000000⟩,
   ⟨.fmax, .f64, [0x8000000000000000, 0x0], some 0x0⟩,
   ⟨.fmax, .f64, [0x0, 0x8000000000000000], some 0x0⟩,
   ⟨.fmin, .f64, [0x3FF0000000000000, 0x7FF8000000000000], nanOut⟩,
   ⟨.fmax, .f64, [0x7FF8000000000000, 0x3FF0000000000000], nanOut⟩,
   ⟨.fmin, .f64, [0x3FF0000000000000, 0x4000000000000000], some 0x3FF0000000000000⟩,
   ⟨.fmax, .f64, [0xFFF0000000000000, 0x4008000000000000], some 0x4008000000000000⟩,
   ⟨.fmin, .f32, [0x80000000, 0x0], some 0x80000000⟩,
   ⟨.fmax, .f32, [0x7FC00000, 0x3F800000], nanOut⟩,
   -- froundeven: ties to even, a zero keeping its operand's sign.
   ⟨.froundeven, .f64, [0x3FE0000000000000], some 0x0⟩,
   ⟨.froundeven, .f64, [0x3FF8000000000000], some 0x4000000000000000⟩,
   ⟨.froundeven, .f64, [0x4004000000000000], some 0x4000000000000000⟩,
   ⟨.froundeven, .f64, [0xBFE0000000000000], some 0x8000000000000000⟩,
   ⟨.froundeven, .f64, [0xBFF8000000000000], some 0xC000000000000000⟩,
   ⟨.froundeven, .f64, [0x432FFFFFFFFFFFFF], some 0x4330000000000000⟩,
   ⟨.froundeven, .f64, [0x3FDFFFFFFFFFFFFF], some 0x0⟩,
   ⟨.froundeven, .f64, [0x8000000000000000], some 0x8000000000000000⟩,
   ⟨.froundeven, .f64, [0x7E37E43C8800759C], some 0x7E37E43C8800759C⟩,
   ⟨.froundeven, .f64, [0xC004000000000000], some 0xC000000000000000⟩,
   ⟨.froundeven, .f64, [0x400D99999999999A], some 0x4010000000000000⟩,
   ⟨.froundeven, .f64, [0xFFF0000000000000], some 0xFFF0000000000000⟩,
   ⟨.froundeven, .f64, [0x7FF8000000000000], nanOut⟩,
   ⟨.froundeven, .f32, [0x3F000000], some 0x0⟩,
   ⟨.froundeven, .f32, [0x40200000], some 0x40000000⟩,
   ⟨.froundeven, .f32, [0xC0200000], some 0xC0000000⟩,
   ⟨.froundeven, .f32, [0xBF000000], some 0x80000000⟩,
   ⟨.froundeven, .f32, [0x4AFFFFFF], some 0x4B000000⟩]

def vecFails : List String :=
  vecs.filterMap fun v =>
    let got := run .canonical v.op v.fmt [] v.args
    let ok :=
      match v.out, got with
      | some b, some g => b == g
      | none, some g => isNaNBits v.fmt g
      | _, none => false
    if ok then none else some s!"{v.op.spelling} {v.args.map hex}: {got.map hex}"

#eval expect "ffma, frem, fmin, fmax and froundeven against fixed vectors" vecFails

/-! ## Conversions at the Domain's edges -/

def f64v (b : Nat) : Owned := FloatFmt.f64.val b

/-- A conversion from `f64` to an integer type: the operand, the type, and
its integer where `cvt` is defined. -/
def toInt : List (Nat × Ty × Option Int) :=
  [(0x405FC00000000000, .int 8 true, some 127), (0x4060000000000000, .int 8 true, none),
   (0xC060000000000000, .int 8 true, some (-128)), (0xC060200000000000, .int 8 true, none),
   (0x3FF8000000000000, .int 8 true, none), (0x8000000000000000, .int 8 true, some 0),
   (0x7FF8000000000000, .int 8 true, none), (0x7FF0000000000000, .int 64 true, none),
   (0x406FE00000000000, .int 8 false, some 255), (0xBFF0000000000000, .int 8 false, none),
   (0x43E0000000000000, .int 64 true, none), (0x43E0000000000000, .int 64 false, some (2 ^ 63)),
   (0x43DFFFFFFFFFFFFF, .int 64 true, some (2 ^ 63 - 1024))]

def toIntFails : List String :=
  toInt.filterMap fun (a, t, z) =>
    let want : Option Owned :=
      match t, z with
      | .int b sg, some z => some (.int b sg z)
      | _, _ => none
    let ok :=
      Op.cvt.apply .canonical [f64t, t] [f64v a] == want &&
      Op.cvtDefined.apply .canonical [f64t, t] [f64v a] == some (Owned.bool z.isSome) &&
      (Op.cvtChecked.apply .canonical [f64t, t] [f64v a]).map isErrValue == some z.isNone
    if ok then none else some s!"cvt f64 {hex a}"

#eval expect "cvt, cvt.defined and cvt.checked from f64 to integers" toIntFails

def fromIntFails : List String :=
  [((2 : Int) ^ 53, some 0x4340000000000000), (2 ^ 53 + 1, none), (2 ^ 53 + 2, some 0x4340000000000001),
   (-1, some 0xBFF0000000000000), (0, some 0x0)].filterMap fun (z, out) =>
    let ok :=
      Op.cvt.apply .canonical [i64t, f64t] [.int 64 true z] == out.map f64v &&
      Op.cvtDefined.apply .canonical [i64t, f64t] [.int 64 true z] == some (Owned.bool out.isSome)
    if ok then none else some s!"cvt i64 {z}"

#eval expect "cvt and cvt.defined from i64 to f64" fromIntFails

/-! ## The canonical quiet NaN under two NaN rules -/

def nanFails : List String :=
  [NanRule.canonical, otherRule].flatMap fun n =>
    let checks : List (String × Bool) :=
      [("fnan f64", Op.fnan.apply n [f64t] [] == some (f64v 0x7FF8000000000000)),
       ("fnan f32", Op.fnan.apply n [f32t] [] == some (FloatFmt.f32.val 0x7FC00000)),
       ("finf f64", Op.finf.apply n [f64t] [] == some (f64v 0x7FF0000000000000)),
       ("cvt f64 NaN to f32", Op.cvt.apply n [f64t, f32t] [f64v 0xFFF8000000000005] ==
          some (FloatFmt.f32.val 0x7FC00000)),
       ("cvt f32 NaN to f64", Op.cvt.apply n [f32t, f64t] [FloatFmt.f32.val 0x7F800001] ==
          some (f64v 0x7FF8000000000000)),
       ("cvt.nearest f64 NaN to f32", Op.cvtNearest.apply n [f64t, f32t] [f64v 0x7FF0000000000001] ==
          some (FloatFmt.f32.val 0x7FC00000)),
       ("cvt f64 NaN to f64", Op.cvt.apply n [f64t, f64t] [f64v 0xFFF8000000000005] ==
          some (f64v 0xFFF8000000000005))]
    checks.filterMap fun (w, ok) => if ok then none else some w

#eval expect "the canonical quiet NaN" nanFails

/-- The NaN rule picks the bits of a NaN the strict rows produce: under
`otherRule`, the NaN of 0 / 0 is its pick, and under the canonical rule the
canonical quiet NaN. -/
def ruleFails : List String :=
  [("canonical", run .canonical .fdiv .f64 [] [0x0, 0x0] == some 0x7FF8000000000000),
   ("other", run otherRule .fdiv .f64 [] [0x0, 0x0] == some 0x7FF0000000000001)].filterMap
    fun (w, ok) => if ok then none else some w

#eval expect "the NaN rule" ruleFails

end FloatVectors
