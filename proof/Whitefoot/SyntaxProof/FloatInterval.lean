module

public import Whitefoot.Literals

/-!
# The bits of a float value

Which bits are a nonzero finite value of a format: with the rounding interval
of such a value (`FloatBits.lower`, `upper`, `closed` and `holds`, in
`Literals.lean`, where `canonicalFloat` searches it), the terms in which
`RoundBinaryExact` states `roundBinary`.
-/

@[expose] public section


namespace Kernel

/-- Whether bits are a nonzero finite value of a format: a significand below
`2 ^ p` and an exponent of the last bit between the least and the largest,
the significand at least `2 ^ (p - 1)` unless the value is subnormal. -/
def FloatBits.valid (b : FloatBits) (f : FloatFmt) : Bool :=
  0 < b.m && b.m < pow2 f.prec && f.qmin ≤ b.q && b.q ≤ f.emax - (f.prec - 1 : Nat) &&
    (pow2 (f.prec - 1) ≤ b.m || b.q == f.qmin)

end Kernel
