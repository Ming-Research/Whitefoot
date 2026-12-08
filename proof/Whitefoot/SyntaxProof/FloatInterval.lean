import Whitefoot.Literals

/-!
# The rounding interval of a float value

The interval of positive rationals that round to a nonzero finite value of a
format under [FORM-5]'s rounding, and which bits are such a value: the terms
in which `RoundBinaryExact` states `roundBinary`. `canonicalFloat`
(`Literals.lean`) bounds its candidates by the same interval, computed in
its own body. These definitions sit above `Literals.lean` because nearly half
of the library imports that file, so a change to it rebuilds the operation
table's model and proofs as well (`research/investigations/spec-redesign/LEAN-L2.md`,
"The shared files").
-/

namespace Kernel

/-- The low end of the rounding interval of a nonzero finite value of a
format: halfway to the next value below, which is a quarter of the value's
spacing below it at the least significand of a binade above the subnormals,
where the values below are spaced half as far, and half of it elsewhere. -/
def FloatBits.lower (b : FloatBits) (f : FloatFmt) : Ratio :=
  if b.m == pow2 (f.prec - 1) && b.q > f.qmin then Ratio.ofBinary (4 * b.m - 1) (b.q - 2)
  else Ratio.ofBinary (2 * b.m - 1) (b.q - 1)

/-- The high end of the rounding interval of a nonzero finite value: halfway
to the next value above, or to the infinity past the largest. -/
def FloatBits.upper (b : FloatBits) : Ratio := Ratio.ofBinary (2 * b.m + 1) (b.q - 1)

/-- Whether the rounding interval holds its ends: a tie rounds to the even
significand. -/
def FloatBits.closed (b : FloatBits) : Bool := b.m % 2 == 0

/-- Whether a positive rational lies in the rounding interval of a nonzero
finite value of a format, its ends included where it is closed. -/
def FloatBits.holds (b : FloatBits) (f : FloatFmt) (x : Ratio) : Bool :=
  if b.closed then Ratio.le (b.lower f) x && Ratio.le x b.upper
  else Ratio.lt (b.lower f) x && Ratio.lt x b.upper

/-- Whether bits are a nonzero finite value of a format: a significand below
`2 ^ p` and an exponent of the last bit between the least and the largest,
the significand at least `2 ^ (p - 1)` unless the value is subnormal. -/
def FloatBits.valid (b : FloatBits) (f : FloatFmt) : Bool :=
  0 < b.m && b.m < pow2 f.prec && f.qmin ≤ b.q && b.q ≤ f.emax - (f.prec - 1 : Nat) &&
    (pow2 (f.prec - 1) ≤ b.m || b.q == f.qmin)

end Kernel
