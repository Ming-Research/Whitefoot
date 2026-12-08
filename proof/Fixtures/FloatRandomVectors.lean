import Whitefoot

/-!
# The float rows against Lean's floats on generated encodings (part L5)

`FloatVectors.lean` compares the float rows with Lean's `Float` and
`Float32` on about thirty chosen encodings per format. This file compares
them on encodings drawn by a fixed generator, weighted toward the places a
rounding goes wrong: subnormal operands and results, results at the overflow
threshold, sums of nearly equal values, and significands of all ones, all
zeros and few bits. The generator is a fixed function of a case's number, so
every build draws the same cases.

| Rows | Reference |
| --- | --- |
| `fadd.strict`, `fsub.strict`, `fmul.strict`, `fdiv.strict`, `fsqrt.strict`, the six comparisons | Lean's `Float` and `Float32` |
| `ffma.strict` at `f64` | `Float`'s `a * b + c` where a's and b's significands have at most 26 bits and their product is normal, so the product is exact and only the sum rounds |
| `ffma.strict` at `f32` | `Float`'s exact product of two `f32` values plus c, kept only where Knuth's TwoSum shows the `f64` sum exact, then rounded once to `f32` |
| `ffloor`, `fceil`, `ftrunc`, `froundeven` | `Float.floor` and `Float.ceil`, the tie of `froundeven` decided by the exact fraction x - floor(x) |
| `fmin`, `fmax` | the table's cell: NaN when either operand is NaN, -0 below +0, otherwise the lesser or greater by `Float`'s `<` |
| `frem` | ISO C 7.12.10.1 `fmod`: the value a - n * b for an integer n, with a's sign and magnitude below b's, read from the encodings by IEEE 754-2019 3.4 |
| `cvt`, `cvt.defined`, `cvt.checked` and `cvt.nearest` between the formats and to and from every integer type | `Float.toFloat32`, `Float32.toFloat`, `UInt64.toFloat`, `UInt64.toFloat32`, `Float.floor` and `Float.toUInt64` |
| the literal value `decimalBits` | correctly rounded `strtod` results for well-known hard decimal strings |

A result that is not a NaN must have the reference's bits; where the
reference gives a NaN, the model's result must be a NaN, the specification
leaving its bits to the NaN rule.
-/

namespace FloatRandomVectors

open Kernel

/-- Fails the build with the first failures when there are any. -/
def expect (what : String) (fails : List String) : IO Unit :=
  unless fails.isEmpty do
    throw <| IO.userError s!"{what}: {fails.length} failures, the first {fails.take 6}"

def hex (n : Nat) : String := (Nat.toDigits 16 n).foldl String.push "0x"

/-! ## The generator -/

/-- SplitMix64's output function: a 64-bit value from a 64-bit state. -/
def mix (z : Nat) : Nat :=
  let z := (z + 0x9E3779B97F4A7C15) % 2 ^ 64
  let z := ((z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9) % 2 ^ 64
  let z := ((z ^^^ (z >>> 27)) * 0x94D049BB133111EB) % 2 ^ 64
  z ^^^ (z >>> 31)

/-- The k-th random word of case i of a test numbered `salt`. -/
def rnd (salt i k : Nat) : Nat := mix (salt * 2 ^ 40 + i * 64 + k)

def expMax (f : FloatFmt) : Nat := 2 ^ f.ebits - 1

/-- An exponent field: zero, the smallest and largest normal ones, the
infinities' and NaNs', one near 1, or any. -/
def pickExp (f : FloatFmt) (r : Nat) : Nat :=
  match r % 8 with
  | 0 => 0
  | 1 => 1
  | 2 => expMax f - 1
  | 3 => expMax f
  | 4 => f.bias + (r / 8) % 5
  | 5 => (r / 8) % 4
  | _ => (r / 8) % (expMax f + 1)

/-- A fraction field: zero, all ones, one, the top bit alone, a random one
with its low bits cleared, near all ones, or any. -/
def pickFrac (f : FloatFmt) (r r' : Nat) : Nat :=
  let full := 2 ^ f.mbits
  match r % 8 with
  | 0 => 0
  | 1 => full - 1
  | 2 => 1
  | 3 => 2 ^ (f.mbits - 1) + (r / 8) % 2
  | 4 =>
    let k := (r / 8) % f.mbits
    r' % full / 2 ^ k * 2 ^ k
  | 5 => full - 1 - (r / 8) % 8
  | _ => r' % full

def encode (f : FloatFmt) (neg : Bool) (e frac : Nat) : Nat :=
  (if neg then 2 ^ (f.width - 1) else 0) + e * 2 ^ f.mbits + frac

def clampExp (f : FloatFmt) (z : Int) : Nat :=
  if z < 0 then 0 else if z > (expMax f : Int) then expMax f else z.toNat

/-- One encoding. -/
def gen1 (f : FloatFmt) (salt i : Nat) : Nat :=
  encode f (rnd salt i 0 % 2 == 1) (pickExp f (rnd salt i 1)) (pickFrac f (rnd salt i 2) (rnd salt i 3))

/-- A pair of encodings, b's exponent field chosen apart from a's, near it
(a sum of nearly equal values), or so that a product or a quotient of the two
falls near the subnormal range or near the overflow threshold. -/
def gen2 (f : FloatFmt) (salt i : Nat) : Nat × Nat :=
  let ea := pickExp f (rnd salt i 1)
  let fa := pickFrac f (rnd salt i 2) (rnd salt i 3)
  let a := encode f (rnd salt i 0 % 2 == 1) ea fa
  let r := rnd salt i 4
  let target : Int :=
    if r / 4 % 2 == 0 then (r / 8 % (f.mbits + 6) : Nat) - ((f.mbits : Int) + 3)
    else (expMax f : Int) - 3 + (r / 8 % 5 : Nat)
  let eb : Nat :=
    match r % 4 with
    | 0 => pickExp f (rnd salt i 5)
    | 1 => clampExp f ((ea : Int) + ((r / 8 % 129 : Nat) : Int) - 64)
    | 2 => clampExp f (target + f.bias - ea)
    | _ => clampExp f ((ea : Int) + f.bias - target)
  let fb :=
    if r % 4 == 1 && rnd salt i 6 % 2 == 0 then (fa + rnd salt i 7 % 5) % 2 ^ f.mbits
    else pickFrac f (rnd salt i 8) (rnd salt i 9)
  (a, encode f (rnd salt i 10 % 2 == 1) eb fb)

/-! ## Running a row -/

def f64t : Ty := .float 64
def f32t : Ty := .float 32

def run (o : Op) (f : FloatFmt) (targs : List Ty) (bs : List Nat) : Option Nat :=
  match o.apply .canonical targs (bs.map f.val) with
  | some (.float _ b) => some b
  | _ => none

/-- The same bits, or both a NaN. -/
def agrees (f : FloatFmt) (model : Option Nat) (ref : Nat) : Bool :=
  match model with
  | some b => b == ref || (isNaNBits f b && isNaNBits f ref)
  | none => false

def d (b : Nat) : Float := Float.ofBits b.toUInt64
def s (b : Nat) : Float32 := Float32.ofBits b.toUInt32
def bitsD (x : Float) : Nat := x.toBits.toNat
def bitsS (x : Float32) : Nat := x.toBits.toNat

/-- A format's value of an encoding as a `Float`, exactly. -/
def asD (f : FloatFmt) (b : Nat) : Float :=
  match f with
  | .f64 => d b
  | .f32 => (s b).toFloat

/-- The encoding in a format of a `Float` the format holds exactly. -/
def ofD (f : FloatFmt) (x : Float) : Nat :=
  match f with
  | .f64 => bitsD x
  | .f32 => bitsS x.toFloat32

def cases : Nat := 1500

/-! ## Arithmetic, square root and comparisons against `Float` and `Float32` -/

def native2 (o : Op) (f : FloatFmt) (a b : Nat) : Nat :=
  match f with
  | .f64 =>
    bitsD <| match o with
      | .fsub => d a - d b
      | .fmul => d a * d b
      | .fdiv => d a / d b
      | _ => d a + d b
  | .f32 =>
    bitsS <| match o with
      | .fsub => s a - s b
      | .fmul => s a * s b
      | .fdiv => s a / s b
      | _ => s a + s b

def arithFails : List String :=
  FloatFmt.all.flatMap fun f =>
    [(Op.fadd, 11), (.fsub, 12), (.fmul, 13), (.fdiv, 14)].flatMap fun (o, salt) =>
      (List.range cases).filterMap fun i =>
        let (a, b) := gen2 f salt i
        if agrees f (run o f [] [a, b]) (native2 o f a b) then none
        else some s!"{o.spelling} {repr f} {hex a} {hex b}: {(run o f [] [a, b]).map hex}, want {hex (native2 o f a b)}"

#eval expect "fadd, fsub, fmul and fdiv on generated encodings" arithFails

def sqrtFails : List String :=
  FloatFmt.all.flatMap fun f =>
    (List.range (2 * cases)).filterMap fun i =>
      let a := gen1 f 21 i
      let want := match f with
        | .f64 => bitsD (d a).sqrt
        | .f32 => bitsS (s a).sqrt
      if agrees f (run .fsqrt f [] [a]) want then none
      else some s!"fsqrt {repr f} {hex a}: {(run .fsqrt f [] [a]).map hex}, want {hex want}"

#eval expect "fsqrt on generated encodings" sqrtFails

def nativeCmp (o : Op) (x y : Float) : Bool :=
  match o with
  | .feq => x == y
  | .flt => decide (x < y)
  | .fle => decide (x ≤ y)
  | .fgt => decide (y < x)
  | .fge => decide (y ≤ x)
  | _ => !(x == y)

def cmpFails : List String :=
  FloatFmt.all.flatMap fun f =>
    [Op.feq, .flt, .fle, .fgt, .fge, .fne].flatMap fun o =>
      (List.range (cases / 3)).filterMap fun i =>
        let (a, b) := gen2 f 31 i
        if o.apply .canonical [] [f.val a, f.val b] == some (Owned.bool (nativeCmp o (asD f a) (asD f b)))
        then none else some s!"{o.spelling} {repr f} {hex a} {hex b}"

#eval expect "the comparisons on generated encodings" cmpFails

/-! ## `ffma.strict` -/

/-- `ffma.strict` at `f64` where the product is exact: significands of at most
26 bits and exponents keeping the product normal. -/
def fmaFails64 : List String :=
  (List.range cases).filterMap fun i =>
    let r := rnd 41 i 0
    let opd (k : Nat) : Nat :=
      encode .f64 (rnd 41 i k % 2 == 1) (1023 - 400 + rnd 41 i (k + 1) % 801) (rnd 41 i (k + 2) % 2 ^ 25 * 2 ^ 27)
    let a := if r % 16 == 0 then 0 else if r % 16 == 1 then 0x7FF0000000000000 else opd 1
    let b := if r % 16 == 2 then 0x8000000000000000 else if r % 16 == 3 then 0x7FF8000000000000 else opd 4
    let ea := a / 2 ^ 52 % 2 ^ 11
    let eb := b / 2 ^ 52 % 2 ^ 11
    let c :=
      match rnd 41 i 7 % 8 with
      | 0 => encode .f64 (rnd 41 i 8 % 2 == 1) 0 (rnd 41 i 9 % 2 ^ 52)
      | 1 => if rnd 41 i 8 % 2 == 0 then 0 else 0x8000000000000000
      | 2 => 0xFFF0000000000000
      | _ =>
        encode .f64 (rnd 41 i 8 % 2 == 1) (clampExp .f64 ((ea : Int) + eb - 1023 + ((rnd 41 i 10 % 121 : Nat) : Int) - 60))
          (pickFrac .f64 (rnd 41 i 9) (rnd 41 i 11))
    let want := bitsD (d a * d b + d c)
    if agrees .f64 (run .ffma .f64 [] [a, b, c]) want then none
    else some s!"ffma f64 {hex a} {hex b} {hex c}: {(run .ffma .f64 [] [a, b, c]).map hex}, want {hex want}"

/-- `ffma.strict` at `f32`: the product of two `f32` values is exact in `f64`;
where the `f64` sum with c is exact too (TwoSum's error is zero), rounding it
to `f32` is the one rounding of a * b + c. A non-finite operand takes `Float`'s
result as it is. -/
def fmaFails32 : List String :=
  (List.range (3 * cases)).filterMap fun i =>
    let (a, b) := gen2 .f32 51 i
    let ea := a / 2 ^ 23 % 2 ^ 8
    let eb := b / 2 ^ 23 % 2 ^ 8
    let c :=
      if rnd 51 i 20 % 4 == 0 then gen1 .f32 52 i
      else encode .f32 (rnd 51 i 21 % 2 == 1) (clampExp .f32 ((ea : Int) + eb - 127 + ((rnd 51 i 22 % 61 : Nat) : Int) - 30))
        (pickFrac .f32 (rnd 51 i 23) (rnd 51 i 24))
    let p := (s a).toFloat * (s b).toFloat
    let z := (s c).toFloat
    let sum := p + z
    let bb := sum - p
    let err := (p - (sum - bb)) + (z - bb)
    let finite := !(p.isNaN || p.isInf || z.isNaN || z.isInf)
    if finite && !(err == 0) then none
    else
      let want := bitsS sum.toFloat32
      if agrees .f32 (run .ffma .f32 [] [a, b, c]) want then none
      else some s!"ffma f32 {hex a} {hex b} {hex c}: {(run .ffma .f32 [] [a, b, c]).map hex}, want {hex want}"

#eval expect "ffma.strict at f64 against an exact product" fmaFails64
#eval expect "ffma.strict at f32 against an exact f64 sum" fmaFails32

/-! ## The integral roundings -/

def half : Float := Float.ofBits 0x3FE0000000000000

/-- The integral rounding of x, from `Float.floor` and `Float.ceil`. -/
def nativeRound (o : Op) (x : Float) : Float :=
  if x.isNaN || x.isInf then x
  else
    let fl := x.floor
    match o with
    | .ffloor => fl
    | .fceil => x.ceil
    | .ftrunc => if x < 0 then x.ceil else fl
    | _ =>
      let frac := x - fl
      if frac < half then fl
      else if half < frac then x.ceil
      else if (fl / 2).floor == fl / 2 then fl else x.ceil

def roundFails : List String :=
  FloatFmt.all.flatMap fun f =>
    [Op.ffloor, .fceil, .ftrunc, .froundeven].flatMap fun o =>
      (List.range cases).filterMap fun i =>
        let a :=
          -- Exponents from 2^-2 to 2^(p+1), where the fraction is cut.
          if rnd 61 i 30 % 2 == 0 then
            encode f (rnd 61 i 31 % 2 == 1) (f.bias - 2 + rnd 61 i 32 % (f.mbits + 4))
              (pickFrac f (rnd 61 i 33) (rnd 61 i 34))
          else gen1 f 62 i
        let want := ofD f (nativeRound o (asD f a))
        if agrees f (run o f [] [a]) want then none
        else some s!"{o.spelling} {repr f} {hex a}: {(run o f [] [a]).map hex}, want {hex want}"

#eval expect "ffloor, fceil, ftrunc and froundeven on generated encodings" roundFails

/-! ## `fmin` and `fmax` -/

def signSet (f : FloatFmt) (b : Nat) : Bool := b / 2 ^ (f.width - 1) % 2 == 1

def nativeMinMax (isMax : Bool) (f : FloatFmt) (a b : Nat) : Nat :=
  let x := asD f a
  let y := asD f b
  if x.isNaN || y.isNaN then canonicalNaN f
  else if x < y then (if isMax then b else a)
  else if y < x then (if isMax then a else b)
  else if x == 0 then
    -- Both zeros: -0 is below +0.
    (if isMax then (if signSet f a then b else a) else (if signSet f a then a else b))
  else a

def minMaxFails : List String :=
  FloatFmt.all.flatMap fun f =>
    [(Op.fmin, false), (.fmax, true)].flatMap fun (o, isMax) =>
      (List.range cases).filterMap fun i =>
        let (a, b) := gen2 f 71 i
        let (a, b) :=
          match rnd 71 i 40 % 8 with
          | 0 => (0, 2 ^ (f.width - 1))
          | 1 => (2 ^ (f.width - 1), 0)
          | 2 => (a % 2 ^ (f.width - 1), a % 2 ^ (f.width - 1) + 2 ^ (f.width - 1))
          | _ => (a, b)
        let want := nativeMinMax isMax f a b
        if agrees f (run o f [] [a, b]) want then none
        else some s!"{o.spelling} {repr f} {hex a} {hex b}: {(run o f [] [a, b]).map hex}, want {hex want}"

#eval expect "fmin and fmax on generated encodings" minMaxFails

/-! ## `frem` against C's `fmod` -/

/-- IEEE 754-2019 3.4: a finite encoding's value as (integer, exponent),
value = integer * 2^exponent; nothing for an infinity or a NaN. -/
def ieeeValue (f : FloatFmt) (b : Nat) : Option (Int × Int) :=
  let neg := b / 2 ^ (f.width - 1) % 2 == 1
  let e := b / 2 ^ f.mbits % 2 ^ f.ebits
  let t := b % 2 ^ f.mbits
  let sg := fun (n : Nat) => if neg then -(n : Int) else (n : Int)
  if e == 2 ^ f.ebits - 1 then none
  else if e == 0 then some (sg t, 1 - (f.bias : Int) - f.mbits)
  else some (sg (2 ^ f.mbits + t), (e : Int) - f.bias - f.mbits)

/-- Whether r is `fmod(a, b)` (ISO C 7.12.10.1 and Annex F.10.7.1). -/
def isFmod (f : FloatFmt) (a b : Nat) (r : Option Nat) : Bool :=
  match ieeeValue f a, ieeeValue f b, r with
  | some (an, ae), some (bn, be), some r =>
    if bn == 0 then isNaNBits f r
    else
      match ieeeValue f r with
      | some (rn, re) =>
        let lo := min ae (min be re)
        let A := an * 2 ^ (ae - lo).toNat
        let B := bn * 2 ^ (be - lo).toNat
        let R := rn * 2 ^ (re - lo).toNat
        (A - R) % B.natAbs == 0 && R.natAbs < B.natAbs && signSet f r == signSet f a
      | none => false
  | some _, none, some r => if isNaNBits f b then isNaNBits f r else r == a
  | none, _, some r => isNaNBits f r
  | _, _, none => false

def fremFails : List String :=
  FloatFmt.all.flatMap fun f =>
    (List.range cases).filterMap fun i =>
      let (a, b) := gen2 f 81 i
      if isFmod f a b (run .frem f [] [a, b]) then none
      else some s!"frem {repr f} {hex a} {hex b}: {(run .frem f [] [a, b]).map hex}"

#eval expect "frem against fmod on generated encodings" fremFails

/-! ## Conversions -/

def pow2 (k : Nat) : Float := Float.ofBits (UInt64.ofNat ((1023 + k) * 2 ^ 52))

/-- f64 encodings near `f32`'s subnormal range, its overflow threshold and
its precision, and any. -/
def genNarrow (i : Nat) : Nat :=
  let r := rnd 91 i 0
  let e :=
    match r % 4 with
    | 0 => 1023 - 126 - 23 - 3 + r / 4 % 30
    | 1 => 1023 + 125 + r / 4 % 5
    | 2 => 1023 + r / 4 % 30
    | _ => pickExp .f64 (r / 4)
  let frac :=
    -- Ties and near-ties at f32's precision: the 29 bits f32 drops.
    match rnd 91 i 1 % 4 with
    | 0 => rnd 91 i 2 % 2 ^ 23 * 2 ^ 29 + 2 ^ 28
    | 1 => rnd 91 i 2 % 2 ^ 23 * 2 ^ 29
    | _ => pickFrac .f64 (rnd 91 i 2) (rnd 91 i 3)
  encode .f64 (rnd 91 i 4 % 2 == 1) e frac

def narrowFails : List String :=
  (List.range (2 * cases)).filterMap fun i =>
    let a := genNarrow i
    let x := d a
    let nearest := bitsS x.toFloat32
    let exact := x.isNaN || x.isInf || x.toFloat32.toFloat == x
    let ok :=
      agrees .f32 (run .cvtNearest .f64 [f64t, f32t] [a]) nearest &&
      Op.cvtDefined.apply .canonical [f64t, f32t] [FloatFmt.f64.val a] == some (Owned.bool exact) &&
      (if exact then agrees .f32 (run .cvt .f64 [f64t, f32t] [a]) nearest
       else Op.cvt.apply .canonical [f64t, f32t] [FloatFmt.f64.val a] == none) &&
      agrees .f64 (run .cvt .f32 [f32t, f64t] [a % 2 ^ 32]) (bitsD (s (a % 2 ^ 32)).toFloat)
    if ok then none else some s!"cvt f64 to f32 {hex a}"

#eval expect "cvt, cvt.defined and cvt.nearest between f64 and f32 on generated encodings" narrowFails

/-- An integer of a type: its ends, powers of two and their neighbours, values
whose bits run past a format's precision, or any. -/
def genInt (t : IntTy) (salt i : Nat) : Int :=
  let r := rnd salt i 0
  let k := r / 8 % t.bits
  let z : Int :=
    match r % 8 with
    | 0 => t.lo
    | 1 => t.hi
    | 2 => (2 ^ k : Nat) + ((r / 1024 % 5 : Nat) : Int) - 2
    | 3 => -((2 ^ k : Nat) : Int) + ((r / 1024 % 5 : Nat) : Int) - 2
    | 4 => ((rnd salt i 1 % 2 ^ 24 : Nat) : Int) * ((2 ^ (r / 1024 % 41) : Nat) : Int) + 1
    | _ => (rnd salt i 1 : Int)
  wrap t z

/-- The rounding of an integer to a format, by `UInt64.toFloat` and
`UInt64.toFloat32` on its magnitude. -/
def nativeOfInt (f : FloatFmt) (z : Int) : Nat :=
  let u := z.natAbs.toUInt64
  match f with
  | .f64 => bitsD (if z < 0 then -u.toFloat else u.toFloat)
  | .f32 => bitsS (if z < 0 then -u.toFloat32 else u.toFloat32)

/-- Whether an integer's rounding to a format is the integer. -/
def nativeExact (f : FloatFmt) (z : Int) : Bool :=
  let u := z.natAbs.toUInt64
  let x : Float := match f with
    | .f64 => u.toFloat
    | .f32 => u.toFloat32.toFloat
  decide (x < pow2 64) && x.toUInt64 == u

def fromIntFails : List String :=
  IntTy.all.flatMap fun t =>
    FloatFmt.all.flatMap fun f =>
      (List.range (cases / 4)).filterMap fun i =>
        let z := genInt t (101 + t.bits + (if t.signed then 1 else 0)) i
        let want := nativeOfInt f z
        let exact := nativeExact f z
        let ok :=
          agrees f (match Op.cvtNearest.apply .canonical [t.ty, f.ty] [t.val z] with
            | some (.float _ b) => some b
            | _ => none) want &&
          Op.cvtDefined.apply .canonical [t.ty, f.ty] [t.val z] == some (Owned.bool exact) &&
          Op.cvt.apply .canonical [t.ty, f.ty] [t.val z] == (if exact then some (f.val want) else none) &&
          (Op.cvtChecked.apply .canonical [t.ty, f.ty] [t.val z]).map isErrValue == some !exact
        if ok then none else some s!"cvt {repr t} to {repr f} {z}"

#eval expect "cvt, cvt.defined, cvt.checked and cvt.nearest from integers on generated values" fromIntFails

/-- A float near an integer type's range: integral or not, at exponents from
2^-1 to 2^(K + 1). -/
def genToInt (f : FloatFmt) (t : IntTy) (i : Nat) : Nat :=
  let r := rnd 111 i 0
  if r % 8 == 0 then gen1 f 112 i
  else
    let k := r / 8 % (t.bits + 3)
    let e := f.bias - 1 + k
    let frac := pickFrac f (rnd 111 i 1) (rnd 111 i 2)
    -- Clear the bits below the units place half the time: an integral value.
    let frac := if rnd 111 i 3 % 2 == 0 && k ≥ 1 && k - 1 < f.mbits then
      frac / 2 ^ (f.mbits - (k - 1)) * 2 ^ (f.mbits - (k - 1)) else frac
    encode f (rnd 111 i 4 % 2 == 1) (min e (expMax f)) frac

/-- `cvt`'s Domain and value from a float to an integer type, by `Float`. -/
def nativeToInt (t : IntTy) (x : Float) : Option Int :=
  let inRange :=
    if t.signed then decide (-(pow2 (t.bits - 1)) ≤ x) && decide (x < pow2 (t.bits - 1))
    else decide (0 ≤ x) && decide (x < pow2 t.bits)
  if x.isNaN || x.isInf || !(x.floor == x) || !inRange then none
  else some (if 0 ≤ x then (x.toUInt64.toNat : Int) else -((-x).toUInt64.toNat : Int))

def toIntFails : List String :=
  IntTy.all.flatMap fun t =>
    FloatFmt.all.flatMap fun f =>
      (List.range (cases / 4)).filterMap fun i =>
        let a := genToInt f t i
        let want := nativeToInt t (asD f a)
        let ok :=
          Op.cvt.apply .canonical [f.ty, t.ty] [f.val a] == want.map t.val &&
          Op.cvtDefined.apply .canonical [f.ty, t.ty] [f.val a] == some (Owned.bool want.isSome) &&
          (Op.cvtChecked.apply .canonical [f.ty, t.ty] [f.val a]).map isErrValue == some want.isNone
        if ok then none else some s!"cvt {repr f} {hex a} to {repr t}: want {want}"

#eval expect "cvt, cvt.defined and cvt.checked from floats to integers on generated encodings" toIntFails

/-! ## Float literals -/

/-- Decimal strings whose correctly rounded `f64` or `f32` is well known, as
(format, negative, digits, fraction digits, exponent, encoding): the nearest
`f64` to 0.1 and to 1e23, the subnormal and normal neighbours of
2.2250738585072011e-308 and 2.2250738585072012e-308, the least subnormal, the
two sides of its half, the ties 2^53 + 1 and 2^53 + 3 to even, the greatest
finite values, and `f32`'s 0.1, 2^24 + 1, least subnormal and its half. -/
def literals : List (FloatFmt × Bool × Nat × Nat × Int × Nat) :=
  [(.f64, false, 1, 1, 0, 0x3FB999999999999A),
   (.f64, false, 1, 0, 23, 0x44B52D02C7E14AF6),
   (.f64, false, 22250738585072011, 16, -308, 0x000FFFFFFFFFFFFF),
   (.f64, false, 22250738585072012, 16, -308, 0x0010000000000000),
   (.f64, false, 49406564584124654, 16, -324, 0x1),
   (.f64, false, 24703282292062327, 16, -324, 0x0),
   (.f64, false, 24703282292062328, 16, -324, 0x1),
   (.f64, false, 9007199254740993, 0, 0, 0x4340000000000000),
   (.f64, false, 9007199254740995, 0, 0, 0x4340000000000002),
   (.f64, true, 17976931348623157, 16, 308, 0xFFEFFFFFFFFFFFFF),
   (.f64, false, 17976931348623158, 16, 308, 0x7FEFFFFFFFFFFFFF),
   (.f64, true, 0, 1, 0, 0x8000000000000000),
   (.f32, false, 1, 1, 0, 0x3DCCCCCD),
   (.f32, false, 16777217, 0, 0, 0x4B800000),
   (.f32, false, 34028235, 7, 38, 0x7F7FFFFF),
   (.f32, false, 14, 1, -45, 0x1),
   (.f32, false, 7006492, 6, -46, 0x0),
   (.f32, false, 1, 0, -45, 0x1)]

def literalFails : List String :=
  literals.filterMap fun (f, neg, c, fd, e, want) =>
    let got := decimalBits f neg c fd e
    if got == want then none else some s!"{repr f} {c}e{e - fd}: {hex got}, want {hex want}"

#eval expect "float literals against correctly rounded decimal conversions" literalFails

end FloatRandomVectors
