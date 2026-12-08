import Whitefoot.Numeric
import Whitefoot.Literals

/-!
# IEEE 754 binary32 and binary64 (OP-17)

The float rows' arithmetic, written over the encodings themselves: decoding a
bit pattern into a NaN, an infinity or an exact dyadic value, computing each
operation's exact result, and rounding it once to nearest with ties to even
(`roundBits`), as the specification defines the rounding. The rounding itself
is part L2's `roundBinary`, which a float literal's value [FORM-5] takes too,
so the model has one; this file encodes what it selects, and gives a float
literal its value (`floatLiteralValue?`). Nothing here calls a host's
floating point, so the model's results are its own, and the scripts of
`Fixtures/FloatVectors.lean` compare them with Lean's native operations.

Where the specification gives a NaN's bits (the canonical quiet NaN, and the
rows that change or keep an operand's bits) the model gives them. Where it
does not, an operation produces `FRes.nan`, and the parameter `NanRule` picks
its bits; `OpStatements.lean` states that the choice changes nothing else.
The readings this file takes where the specification gives no value are
listed with `canonicalNaN`, `frem` and `froundTo`.
-/

namespace Kernel

/-- A float's decoded value: a NaN, an infinity with its sign, or a finite
value (-1)^neg * m * 2^e, whose zero keeps its sign. -/
inductive FVal where
  | nan
  | inf (neg : Bool)
  | fin (neg : Bool) (m : Nat) (e : Int)
  deriving DecidableEq, Repr

/-- n with a sign. -/
def signed (neg : Bool) (n : Nat) : Int := if neg then -(n : Int) else n

/-- The value of an encoding. -/
def decode (f : FloatFmt) (b : Nat) : FVal :=
  let neg := b / 2 ^ (f.width - 1) % 2 == 1
  let ex := b / 2 ^ f.mbits % 2 ^ f.ebits
  let fr := b % 2 ^ f.mbits
  if ex == 2 ^ f.ebits - 1 then (if fr == 0 then .inf neg else .nan)
  else if ex == 0 then .fin neg fr f.qmin
  else .fin neg (2 ^ f.mbits + fr) ((ex : Int) - f.bias - f.mbits)

def isNaNBits (f : FloatFmt) (b : Nat) : Bool :=
  match decode f b with
  | .nan => true
  | _ => false

/-- The sign bit. -/
def signBit (f : FloatFmt) : Nat := 2 ^ (f.width - 1)

/-- The infinity with a sign. -/
def infBits (f : FloatFmt) (neg : Bool) : Nat :=
  (if neg then signBit f else 0) + (2 ^ f.ebits - 1) * 2 ^ f.mbits

/-- The zero with a sign. -/
def zeroBits (f : FloatFmt) (neg : Bool) : Nat := if neg then signBit f else 0

/-- The canonical quiet NaN, whose bits the specification does not write out
(an observation of this work): this model reads it as the NaN with its sign
clear, its quiet bit set and every other fraction bit clear, `0x7FC00000` and
`0x7FF8000000000000`, the bits the compiler gives a NaN in a conversion. -/
def canonicalNaN (f : FloatFmt) : Nat :=
  (2 ^ f.ebits - 1) * 2 ^ f.mbits + 2 ^ (f.mbits - 1)

/-- floor(log2(n / d)) for n, d > 0. -/
def flog2 (n d : Nat) : Int :=
  let c : Int := (Nat.log2 n : Int) - (Nat.log2 d : Int)
  let atLeast : Bool :=
    if 0 ≤ c then decide (d * 2 ^ c.toNat ≤ n) else decide (d ≤ n * 2 ^ (-c).toNat)
  if atLeast then c else c - 1

/-- The exponent of the last significand bit of a value in [2^E, 2^(E+1)),
never below the subnormal one. -/
def quantum (f : FloatFmt) (E : Int) : Int :=
  max (E - f.mbits) f.qmin

/-- The encoding of (-1)^neg * N * 2^q, N having at most p + 1 bits and q at
least the subnormal quantum: an infinity when it is at least 2^(E + 1). -/
def encodeFin (f : FloatFmt) (neg : Bool) (N : Nat) (q : Int) : Nat :=
  let sgn := if neg then signBit f else 0
  let N' := if 2 ^ f.prec ≤ N then N / 2 else N
  let q' := if 2 ^ f.prec ≤ N then q + 1 else q
  if N' == 0 then sgn
  else if N' < 2 ^ f.mbits then sgn + N'
  else
    let ex := q' + f.mbits + f.bias
    if (2 ^ f.ebits - 1 : Nat) ≤ ex then infBits f neg
    else sgn + ex.toNat * 2 ^ f.mbits + (N' - 2 ^ f.mbits)

-- spec OP-17 f782de26b4156f9d
-- spec OP-17 b3e603d2bbc5cdbc
-- spec OP-17 3d62be3aadcacb08
-- spec OP-17 72835ea9aded5feb
/-- The encoding of a finite value the rounding selects (`roundBinary`): the
zero with its sign, or (-1)^neg * m * 2^q. -/
def finBits (f : FloatFmt) (b : FloatBits) : Nat :=
  if b.m == 0 then zeroBits f b.neg else encodeFin f b.neg b.m b.q

/-- The rounding of the finite nonzero value (-1)^neg * n/d * 2^e, n and d
positive, to a float format: the candidate nearest it among the format's
finite values and ±2^(E + 1), of two equally near the even one, with gradual
underflow; a selected ±2^(E + 1) gives the infinity with the value's sign and
a selected zero the zero with its sign. The model's one rounding,
`roundBinary`, selects the value, or none where it reaches 2^(E + 1), and
this encodes it. `OpStatements.lean` states that it is the rounding
(`RoundIsRounding`). -/
def roundBits (f : FloatFmt) (neg : Bool) (n d : Nat) (e : Int) : Nat :=
  let x : Ratio := if 0 ≤ e then ⟨n * 2 ^ e.toNat, d⟩ else ⟨n, d * 2 ^ (-e).toNat⟩
  match roundBinary f neg x with
  | some b => finBits f b
  | none => infBits f neg

/-- The floor of the square root of n. -/
def isqrtAux : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | fuel + 1, n, x =>
    let y := (x + n / x) / 2
    if y < x then isqrtAux fuel n y else x

def isqrt (n : Nat) : Nat :=
  if n == 0 then 0 else isqrtAux (Nat.log2 n + 8) n (2 ^ (Nat.log2 n / 2 + 1))

/-- The square root of the positive value m * 2^e, rounded once. With
y = m * 2^(e - 2t), the root is sqrt(y) * 2^t, and t is chosen at least two
bits below the root's quantum q. Where y is no square, R = floor(sqrt(y)) is
at least 1, so no power of two lies strictly between R and R + 1, and every
value of the format and every midpoint between two of them in that binade is
a whole multiple of 2^(q - t - 1) >= 2 units of 2^t: the root and R + 1/2 lie
strictly between the same two integers, so the rounding (`roundBits`) selects
the same value for both. -/
def sqrtBits (f : FloatFmt) (m : Nat) (e : Int) : Nat :=
  let E := fdivNat (flog2 m 1 + e) 2
  let q := quantum f E
  let t := min (q - 2) (fdivNat e 2)
  let y := m * 2 ^ (e - 2 * t).toNat
  let R := isqrt y
  if R * R == y then roundBits f false R 1 t else roundBits f false (2 * R + 1) 2 t

/-- What a float operation gives: an encoding, or a NaN whose bits the
specification does not state. -/
inductive FRes where
  | bits (b : Nat)
  | nan
  deriving DecidableEq, Repr

/-- The exact sum (-1)^s m 2^e + (-1)^t m' 2^e', rounded once; an exact zero
sum is -0 only when both addends are -0, as rounding to nearest gives. -/
def sumBits (f : FloatFmt) (s : Bool) (m : Nat) (e : Int) (t : Bool) (m' : Nat) (e' : Int) : Nat :=
  let lo := min e e'
  let z := signed s (m * 2 ^ (e - lo).toNat) + signed t (m' * 2 ^ (e' - lo).toNat)
  if z == 0 then zeroBits f (s && t) else roundBits f (decide (z < 0)) z.natAbs 1 lo

/-- The order of two values that are not NaN, both zeros equal. -/
def numCmp : FVal → FVal → Ordering
  | .inf s, .inf t => if s == t then .eq else if s then .lt else .gt
  | .inf s, _ => if s then .lt else .gt
  | _, .inf t => if t then .gt else .lt
  | .fin s m e, .fin t m' e' =>
    let lo := min e e'
    compare (signed s (m * 2 ^ (e - lo).toNat)) (signed t (m' * 2 ^ (e' - lo).toNat))
  | _, _ => .eq

-- spec OP-3 403bd9408b105f35
/-- The IEEE 754 sum, rounded once: each strict row computes its own operation
and rounds its exact result once, with no reassociation and no contraction. -/
def fadd (f : FloatFmt) (a b : Nat) : FRes :=
  match decode f a, decode f b with
  | .nan, _ | _, .nan => .nan
  | .inf s, .inf t => if s == t then .bits (infBits f s) else .nan
  | .inf s, .fin .. | .fin .., .inf s => .bits (infBits f s)
  | .fin s m e, .fin t m' e' => .bits (sumBits f s m e t m' e')

/-- The difference: the sum with b's sign bit flipped. -/
def fsub (f : FloatFmt) (a b : Nat) : FRes :=
  fadd f a (if b / signBit f % 2 == 1 then b - signBit f else b + signBit f)

/-- The product, rounded once. -/
def fmul (f : FloatFmt) (a b : Nat) : FRes :=
  match decode f a, decode f b with
  | .nan, _ | _, .nan => .nan
  | .inf s, .inf t => .bits (infBits f (s != t))
  | .inf s, .fin t m _ | .fin t m _, .inf s =>
    if m == 0 then .nan else .bits (infBits f (s != t))
  | .fin s m e, .fin t m' e' =>
    if m * m' == 0 then .bits (zeroBits f (s != t))
    else .bits (roundBits f (s != t) (m * m') 1 (e + e'))

/-- The quotient, rounded once. -/
def fdiv (f : FloatFmt) (a b : Nat) : FRes :=
  match decode f a, decode f b with
  | .nan, _ | _, .nan => .nan
  | .inf _, .inf _ => .nan
  | .inf s, .fin t _ _ => .bits (infBits f (s != t))
  | .fin s _ _, .inf t => .bits (zeroBits f (s != t))
  | .fin s m e, .fin t m' e' =>
    if m' == 0 then (if m == 0 then .nan else .bits (infBits f (s != t)))
    else if m == 0 then .bits (zeroBits f (s != t))
    else .bits (roundBits f (s != t) m m' (e - e'))

/-- The square root, rounded once; -0 gives -0. -/
def fsqrt (f : FloatFmt) (a : Nat) : FRes :=
  match decode f a with
  | .nan => .nan
  | .inf s => if s then .nan else .bits a
  | .fin s m e => if m == 0 then .bits a else if s then .nan else .bits (sqrtBits f m e)

/-- a * b + c, rounded once. -/
def ffma (f : FloatFmt) (a b c : Nat) : FRes :=
  match decode f a, decode f b, decode f c with
  | .nan, _, _ | _, .nan, _ | _, _, .nan => .nan
  | .inf s, .inf t, vc =>
    match vc with
    | .inf u => if (s != t) == u then .bits (infBits f u) else .nan
    | _ => .bits (infBits f (s != t))
  | .inf s, .fin t m _, vc | .fin t m _, .inf s, vc =>
    if m == 0 then .nan
    else
      match vc with
      | .inf u => if (s != t) == u then .bits (infBits f u) else .nan
      | _ => .bits (infBits f (s != t))
  | .fin _ _ _, .fin _ _ _, .inf u => .bits (infBits f u)
  | .fin s m e, .fin t m' e', .fin u mc ec => .bits (sumBits f (s != t) (m * m') (e + e') u mc ec)

/-- IEEE 754-2019 minimum (`isMax` false) or maximum: a NaN when either
operand is one, and -0 below +0. -/
def fminmax (isMax : Bool) (f : FloatFmt) (a b : Nat) : FRes :=
  match decode f a, decode f b with
  | .nan, _ | _, .nan => .nan
  | va, vb =>
    let aFirst : Bool :=
      match numCmp va vb with
      | .lt => true
      | .gt => false
      | .eq => decide (b < a)
    .bits (if aFirst != isMax then a else b)

/-- A rounding direction of an integral rounding. -/
inductive Toward where
  | floor | ceil | trunc | even
  deriving DecidableEq, Repr

/-- a rounded to an integral value of its format. The table gives no value
at a NaN or an infinity, nor the sign of a zero result (an observation of
this work): this model reads them as IEEE 754-2019 roundToIntegral (5.9)
does, a NaN giving a NaN whose bits the rule picks, an infinity and a zero
giving themselves, and a zero result keeping a's sign. -/
def froundTo (d : Toward) (f : FloatFmt) (a : Nat) : FRes :=
  match decode f a with
  | .nan => .nan
  | .inf _ => .bits a
  | .fin s m e =>
    if m == 0 || decide (0 ≤ e) then .bits a
    else
      let den := 2 ^ (-e).toNat
      let q := m / den
      let r := m % den
      let mag :=
        match d with
        | .trunc => q
        | .floor => if s && r != 0 then q + 1 else q
        | .ceil => if !s && r != 0 then q + 1 else q
        | .even => if 2 * r > den then q + 1 else if 2 * r == den then q + q % 2 else q
      if mag == 0 then .bits (zeroBits f s) else .bits (roundBits f s mag 1 0)

/-- a - b * t exactly, t being a / b truncated toward zero, with a's sign.
The table gives no value where a is infinite, b is zero or an operand is a
NaN, though its Domain is always (an observation of this work): this model
reads those points as ISO C's `fmod` does (Annex F.10.7.1), a finite a with an
infinite b giving a, and the others a NaN whose bits the rule picks. -/
def frem (f : FloatFmt) (a b : Nat) : FRes :=
  match decode f a, decode f b with
  | .nan, _ | _, .nan => .nan
  | .inf _, _ => .nan
  | .fin .., .inf _ => .bits a
  | .fin s m e, .fin _ m' e' =>
    if m' == 0 then .nan
    else
      let lo := min e e'
      let r := (m * 2 ^ (e - lo).toNat) % (m' * 2 ^ (e' - lo).toNat)
      if r == 0 then .bits (zeroBits f s) else .bits (roundBits f s r 1 lo)

/-- a with its sign bit flipped. -/
def fnegBits (f : FloatFmt) (a : Nat) : Nat :=
  if a / signBit f % 2 == 1 then a - signBit f else a + signBit f

/-- a with its sign bit cleared. -/
def fabsBits (f : FloatFmt) (a : Nat) : Nat := a % signBit f

/-- a's magnitude with b's sign bit. -/
def fcopysignBits (f : FloatFmt) (a b : Nat) : Nat :=
  a % signBit f + (b / signBit f % 2) * signBit f

/-- The ordered comparisons: false when either operand is a NaN. -/
def fcmp (ok : Ordering → Bool) (f : FloatFmt) (a b : Nat) : Bool :=
  match decode f a, decode f b with
  | .nan, _ | _, .nan => false
  | va, vb => ok (numCmp va vb)

/-- The encoding of the finite value (-1)^neg * m * 2^e when the format holds
it exactly. -/
def exactBits? (f : FloatFmt) (neg : Bool) (m : Nat) (e : Int) : Option Nat :=
  if m == 0 then some (zeroBits f neg)
  else
    let b := roundBits f neg m 1 e
    match decode f b with
    | .fin s m' e' =>
      if s == neg && numCmp (.fin false m e) (.fin false m' e') == .eq then some b else none
    | _ => none

/-- The integer a float holds, when it is finite and integral. -/
def integralOf? (f : FloatFmt) (b : Nat) : Option Int :=
  match decode f b with
  | .fin s m e =>
    if 0 ≤ e then some (signed s (m * 2 ^ e.toNat))
    else if m % 2 ^ (-e).toNat == 0 then some (signed s (m / 2 ^ (-e).toNat))
    else none
  | _ => none

/-- Whether an encoding is an infinity or a NaN. -/
def isNonFinite (f : FloatFmt) (b : Nat) : Bool :=
  match decode f b with
  | .fin .. => false
  | _ => true

/-- The rounding of an integer to a format, integer zero giving positive zero:
`cvt.nearest`'s value outside `cvt`'s Domain, and `cvt`'s value inside it,
where the rounding is exact. -/
def intToFloatBits (f : FloatFmt) (z : Int) : Nat :=
  if z == 0 then zeroBits f false else roundBits f (decide (z < 0)) z.natAbs 1 0

/-- A float of one format converted to another: its value rounded once, its
zero sign and an infinity's sign kept, the canonical quiet NaN for a NaN. From
`f32` to `f64` the rounding is exact. -/
def floatToFloatBits (src dst : FloatFmt) (b : Nat) : Nat :=
  match decode src b with
  | .nan => canonicalNaN dst
  | .inf s => infBits dst s
  | .fin s m e => if m == 0 then zeroBits dst s else roundBits dst s m 1 e

/-- The value of a float literal: the float it denotes [FORM-5]
(`floatDenotes`), encoded in its suffix's format. None where it denotes no
float, as for one whose value rounds to an infinity, which is not legal
[FORM-7], so an accepted program never has one. -/
def floatLiteralValue? (s : LiteralShape) : Option Owned :=
  match s with
  | .float _ _ _ _ suffix =>
    match floatFormat? suffix, floatDenotes s with
    | some f, some (_, neg, none) => some (f.val (zeroBits f neg))
    | some f, some (_, _, some b) => some (f.val (finBits f b))
    | _, _ => none
  | _ => none

/-! ## The rounding, stated -/

/-- An exact rational `num / den` with its sign, `den` positive, for the
distances the rounding's statement compares; part L2's `Ratio` is positive. -/
structure SignedRatio where
  num : Int
  den : Nat
  deriving Repr

namespace SignedRatio

/-- (-1)^neg * n / d * 2^e. -/
def ofScaled (neg : Bool) (n d : Nat) (e : Int) : SignedRatio :=
  if 0 ≤ e then ⟨signed neg (n * 2 ^ e.toNat), d⟩ else ⟨signed neg n, d * 2 ^ (-e).toNat⟩

/-- |x - y|, as a ratio. -/
def dist (x y : SignedRatio) : SignedRatio :=
  ⟨(x.num * y.den - y.num * x.den).natAbs, x.den * y.den⟩

/-- x <= y. -/
def le (x y : SignedRatio) : Prop := x.num * y.den ≤ y.num * x.den

/-- x = y as rationals. -/
def same (x y : SignedRatio) : Prop := x.num * y.den = y.num * x.den

end SignedRatio

/-- A candidate of the rounding of a finite value to a format: a finite
encoding, or -2^(E + 1) or 2^(E + 1). -/
inductive Candidate where
  | enc (b : Nat)
  | big (neg : Bool)

namespace Candidate

/-- Whether a candidate is one of the format's. -/
def Valid (f : FloatFmt) : Candidate → Prop
  | .enc b => b < 2 ^ f.width ∧ isNonFinite f b = false
  | .big _ => True

/-- A candidate's value. -/
def value (f : FloatFmt) : Candidate → SignedRatio
  | .enc b =>
    match decode f b with
    | .fin s m e => SignedRatio.ofScaled s m 1 e
    | _ => ⟨0, 1⟩
  | .big neg => SignedRatio.ofScaled neg 1 1 ((f.bias : Int) + 1)

-- spec OP-17 3d62be3aadcacb08
/-- A candidate is even when the least significant bit of its encoding is
zero, and -2^(E + 1) and 2^(E + 1) are even. -/
def even : Candidate → Bool
  | .enc b => b % 2 == 0
  | .big _ => true

/-- The encoding the rounding gives when it selects a candidate: a selected
±2^(E + 1) gives the infinity with the value's sign and a selected zero the
zero with its sign. -/
def result (f : FloatFmt) (neg : Bool) : Candidate → Nat
  | .enc b =>
    match decode f b with
    | .fin _ m _ => if m == 0 then zeroBits f neg else b
    | _ => b
  | .big _ => infBits f neg

end Candidate

-- spec OP-17 b3e603d2bbc5cdbc
-- spec OP-17 72835ea9aded5feb
/-- `b` is the rounding of the finite nonzero value v = (-1)^neg * n / d * 2^e
to the format: it is what a candidate nearest v gives, and of two candidates
of different values equally near, the selected one is even
(roundTiesToEven, with gradual underflow, since the subnormal encodings are
candidates). `RoundIsRounding` states that `roundBits` computes it. -/
def IsRounding (f : FloatFmt) (neg : Bool) (n d : Nat) (e : Int) (b : Nat) : Prop :=
  let v := SignedRatio.ofScaled neg n d e
  ∃ c : Candidate, c.Valid f ∧ c.result f neg = b ∧
    (∀ c' : Candidate, c'.Valid f → (SignedRatio.dist v (c.value f)).le (SignedRatio.dist v (c'.value f))) ∧
    (∀ c' : Candidate, c'.Valid f → (SignedRatio.dist v (c'.value f)).same (SignedRatio.dist v (c.value f)) →
      ¬ (c'.value f).same (c.value f) → c.even = true)

/-- The rule that picks the bits of a NaN the specification leaves unstated:
a parameter, so that every statement holds whichever bits a target gives. It
sees the operation's format and operand encodings, and whatever it picks
counts only if it is a NaN of the format, the canonical quiet NaN standing in
otherwise. -/
structure NanRule where
  pick : FloatFmt → List Nat → Nat

/-- The NaN a rule gives. -/
def NanRule.produce (n : NanRule) (f : FloatFmt) (ops : List Nat) : Nat :=
  let b := n.pick f ops % 2 ^ f.width
  if isNaNBits f b then b else canonicalNaN f

/-- The rule that gives the canonical quiet NaN. -/
def NanRule.canonical : NanRule := ⟨fun f _ => canonicalNaN f⟩

/-- The encoding an operation's result has under a rule. -/
def FRes.toBits (n : NanRule) (f : FloatFmt) (ops : List Nat) : FRes → Nat
  | .bits b => b
  | .nan => n.produce f ops

end Kernel
