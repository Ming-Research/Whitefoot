module

/-!
# The disposition of an obligation

It is stated apart from what a certificate reads (`CertSetting.lean`), since the
diagnostics name it alone.
-/

@[expose] public section

namespace Kernel

/-- The disposition of an obligation that is not derived, which a rejection's
payload carries [DIAG-1, DER-1]: refuted, unproved, over a ceiling, or
redundant. -/
inductive Disposition where
  | refuted
  | unproved
  | overCeiling
  | redundant
  deriving DecidableEq, Repr

end Kernel
