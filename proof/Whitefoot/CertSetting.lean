module

public import Whitefoot.Contract

/-!
# What a certificate reads from other chapters (part L10)

Chapter 11's certificates (PRF-1, PRF-2) read the state at a point, the
derivation's basis and outcome, and the invariants a type declares. The
state is part L8's, which gives none of these fields yet; the derivation is part L9's,
which runs on a problem that only L8's map forms from a state and an
obligation; and a type's declarations are part L3's. A relation setting built
from them (`ChapterInput.relSetting`, `ChapterSetting.lean`) gives a type's
fields and variants, and `RelSetting` has no field for the invariants a type
declares. So `CertSetting` collects what part L10 takes from them, over L7's
`Derivation`, and `Scope` what a point gives a certificate. Each field names the rule that states it and the part that
fills it. What PRF-1 and PRF-2 state themselves (the lookup of a
multiplicity and of a named step, the either-order match of a product, the
order of failures) is computed in `Certificate.lean` and `NamedStep.lean`
from these, never taken from them.
`research/investigations/spec-redesign/LEAN-L10.md` records the hand-offs.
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

-- spec PRF-2 c07fa44a5fc0ed85
/-- What a named step's name is found as: a range clause found by the lexical
lookup, or an invariant the type of the first written value declares over
its binder, a range clause or a relation. -/
inductive NamedFact where
  | range (c : RangeClause)
  | typeRange (binder : String) (c : RangeClause)
  | typeRel (name binder : String) (r : Rel)

/-- What part L10 reads from the parts that define the state, the derivation
and the types, for the derivation `D`. -/
structure CertSetting (σ : RelSetting) (D : Derivation σ) where
  /-- Whether the basis of a relation decides it in a state [DER-3]: L9's
  `Der.basis` of the problem L8 forms for it. -/
  basis : D.State → Stated → Bool
  /-- The disposition and the residual of an obligation's outcome in a state,
  which a rejection's payload names [DIAG-1, DER-1]: L9's `Der.derive` of
  the problem L8 forms, as DIAG-1 reads its outcome. -/
  outcome : D.State → Obligation → Disposition × String
  /-- The applications of the exact multiplication row [OP-17] that the state
  holds on every path to its point with their domain derived: each as its two
  operands and its result [STATE-3] (L8, L5). At a separation certificate's
  state they hold, besides, for each application in the loop's body whose
  operands are the multiplicity and the binder and whose domain is derived
  where the body begins, that application at each of the two iterations the
  certificate names [PRF-1, PAR-3]: every iteration then has the product as a
  value, whichever path it takes. -/
  products : D.State → List (Term × Term × Term)
  /-- Whether two values are one value in the state [STATE-3] (L8). -/
  same : D.State → Term → Term → Bool
  /-- The invariants a type declares, after substitution, in declaration
  order [REL-3] (L3). An invariant a type carries to a part [INV-2] is not
  among them: it is named through the part. -/
  declared : σ.Ty → List TypeInvariant
  /-- The instance of a range fact at written values that the state holds
  without a condition [STATE-3, INV-2], with each read at the version at which
  the state holds the fact, whatever was written since; `none` where the state
  holds the fact at no version, or only under a condition (L8). For a type's
  range invariant it is that of a value the state holds as one with the first
  written value. -/
  held : D.State → NamedFact → List Term → Option Stated

/-- What a point gives a certificate written at it: the local invariant's
place, with its live bindings and the consts in scope [REL-3]; the range
requirements of the function, with its block's definitions substituted; and
the header invariants of each loop whose body encloses the step, innermost
first. Parts L6 and L8 fill it. -/
structure Scope (σ : RelSetting) where
  ctx : PlaceCtx σ
  requires : List Stated := []
  headers : List HeaderInvariant := []
  /-- `none` where the certificate is judged as its body is written, in a
  nongeneric function or at a generic one's symbolic instance; at a concrete
  instance of a generic body, the steps whose comparison or named instance is
  inactive there [REL-3] (L7's `Instance`, which part L3's instances fill). -/
  concrete : Option (ProofUse → Bool) := none

-- spec PRF-1 ff4e81a734c899b8
/-- Whether a step states nothing at the scope's instance: its comparison or
its named instance is inactive there. No step is where the body is judged as
it is written. -/
def Scope.inactive {σ : RelSetting} (sc : Scope σ) (u : ProofUse) : Bool :=
  match sc.concrete with
  | none => false
  | some off => off u

/-- Whether an obligation carries no certificate: the obligations a
derivation is asked alone. -/
def Obligation.certificateFree : Obligation → Bool
  | .holds _ _ _ (some _) => false
  | _ => true

end Kernel
