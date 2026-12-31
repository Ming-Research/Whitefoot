module

public import Whitefoot.Certificate
public import Whitefoot.RelStatements

/-!
# The statements of part L10

What chapter 11's certificates promise, stated over the model's own
definitions. The
hypotheses below are what the parts that define the state and the
derivation (L8, L9) and the types (L3) owe part L10; each says which.
-/

@[expose] public section


namespace Kernel

/-- What a derivation derives without a certificate holds in every frame its
state describes: the soundness parts L8 and L9 owe for the obligations a
derivation is asked alone. -/
def BareSound (σ : RelSetting) (D : Derivation σ) : Prop :=
  ∀ (st : D.State) (o : Obligation) (f : RelFrame σ),
    o.certificateFree = true → D.derives st o = true → D.models st f → ObligationHolds σ f o

/-- The product and identity tables at one entering frame. -/
def FoldAt {σ : RelSetting} {D : Derivation σ} (C : CertSetting σ D) (st : D.State) (f : RelFrame σ) : Prop :=
    (∀ a b r, (a, b, r) ∈ C.products st → ∀ x y, evalInt σ f a = some x → evalInt σ f b = some y →
      evalInt σ f r = some (x * y)) ∧
    ∀ a b, C.same st a b = true → evalVal σ f a = evalVal σ f b

/-- The setting's folds and identities hold in every frame a state
describes: each application of the exact multiplication row it gives has the
product of its operands' values as its result, and two values it calls one
are one value. Parts L8 and L5 owe it. -/
def FoldSound {σ : RelSetting} {D : Derivation σ} (C : CertSetting σ D) : Prop :=
  ∀ (st : D.State) (f : RelFrame σ), D.models st f →
    FoldAt C st f

/-- An instance the setting says a state holds holds in every frame the state
describes: the state holds a fact at the versions its reads name, and a later
write makes a new version and changes no earlier one [STATE-3]. Part L8 owes
it. -/
def HeldSound {σ : RelSetting} {D : Derivation σ} (C : CertSetting σ D) : Prop :=
  ∀ (st : D.State) (f : RelFrame σ) (fact : NamedFact) (vals : List Term) (s : Stated),
    D.models st f → C.held st fact vals = some s → Holds σ f s

/-- The values a state's frames hold have the types the place gives them: a
multiplicity of an unsigned integer type has an integer value of at least 0,
and a term the place types as an integer has an integer value where it has
one. Parts L8 (STATE-2's ranges) and L3 owe it. -/
def ValuesTyped {σ : RelSetting} (D : Derivation σ) (sc : D.State → Scope σ) : Prop :=
  ∀ (st : D.State) (f : RelFrame σ), D.models st f →
    (∀ m ty, multiplicityType (sc st) m = some ty → σ.unsigned ty = true →
      ∃ z, evalInt σ f (.name m) = some z ∧ 0 ≤ z) ∧
    ∀ t ty v, typeOf σ ((sc st).ctx.rootTy .localInvariant []) t = some ty → σ.isInteger ty = true →
      evalVal σ f t = some v → ∃ z, v = .int z

/-- A step's own relation, before any product folds, holds wherever its
written comparison holds over integers: a comparison step is that
comparison, and a scaled step's `n * e <= 0` or `n * e == 0`, for the
comparison as DER-1 writes it, holds for every value of `n` that is at least
0. Stated over `ProofUse.unfolded` and `Cmp.written`, so it fails for a
meaning with its sides swapped or that writes a strict comparison as a weak
one. -/
def StepRelHoldsWhereWritten : Prop :=
  ∀ (σ : RelSetting) (f : RelFrame σ) (op : Cmp) (a b : Term) (x y : Int),
    evalInt σ f a = some x → evalInt σ f b = some y → Holds σ f (.rel (.cmp op a b)) →
    (∀ s, ProofUse.unfolded (.cmp op a b) = some s → Holds σ f s) ∧
    ∀ (m : String) (z : Int), evalInt σ f (.name m) = some z → 0 ≤ z →
      ∀ s, ProofUse.unfolded (.scaled m op a b) = some s → Holds σ f s

/-- Every relation an accepted certificate's steps give holds in every frame
the entering state describes, given a derivation sound without certificates,
sound folds, sound held instances and typed values. Stated over the steps' judgment both kinds of
certificate reach, for any verdict `b` of the basis: a local invariant's,
whose `b` is its target's basis (`checkCertificate`), and a separation
certificate's, whose `b` is its obligation's (part L12's
`Judges.certificate`). -/
def StepsHoldInEnteringState : Prop :=
  ∀ (σ : RelSetting) (D : Derivation σ) (C : CertSetting σ D) (sc : D.State → Scope σ)
    (st : D.State) (b : Bool) (steps : List ProofUse) (rels : List Stated) (f : RelFrame σ),
    BareSound σ D → FoldSound C → HeldSound C → ValuesTyped D sc → D.models st f →
    judgeProofSteps (StepJudge.at C (sc st) st) b steps = .ok rels →
    ∀ r ∈ rels, Holds σ f r

/-- Folding a scaled step's products keeps its meaning: where the
multiplicity and the scaled term have values, the folded term's value is
their product. -/
def FoldKeepsMeaning : Prop :=
  ∀ (σ : RelSetting) (D : Derivation σ) (C : CertSetting σ D) (st : D.State) (f : RelFrame σ)
    (m : String) (e e' : Term) (z v : Int),
    FoldSound C → D.models st f → scaleTerm C st m e = .ok e' →
    evalInt σ f (.name m) = some z → evalInt σ f e = some v → evalInt σ f e' = some (z * v)

/-- The derivation that judges obligations with certificates is sound, given
a derivation sound for the obligations without one, sound folds, sound held
instances and typed values; no obligation with a certificate is among the hypotheses. -/
def CertifiedTargetHolds : Prop :=
  ∀ (σ : RelSetting) (D : Derivation σ) (C : CertSetting σ D) (sc : D.State → Scope σ),
    BareSound σ D → FoldSound C → HeldSound C → ValuesTyped D sc → DerivationSound σ (certified C sc)

/-- A certificate adds to the state its target, and nothing else. -/
def OnlyTargetEnters : Prop :=
  ∀ (σ : RelSetting) (D : Derivation σ) (C : CertSetting σ D) (sc : Scope σ) (st : D.State)
    (steps : List ProofUse) (target s : Stated),
    s ∈ factsAfter C sc st steps target → s = target

/-- A certificate is redundant exactly when its steps form, it is judged as
its body is written, it has steps and the basis decides its target: at a
concrete instance of a generic body none is. Whether it is reads the basis's verdict `b`
and no other part of the derivation, so a derivation made stronger with the
same basis finds no more certificates redundant. Stated over the steps'
judgment both kinds of certificate reach, a local invariant's with its
target's basis and a separation certificate's with its obligation's. -/
def RedundancyReadsOnlyBasis : Prop :=
  ∀ (σ : RelSetting) (D : Derivation σ) (C : CertSetting σ D) (sc : Scope σ) (st : D.State)
    (b : Bool) (steps : List ProofUse),
    (∃ r, judgeProofSteps (StepJudge.at C sc st) b steps = .error r ∧ r.condition = .redundant) ↔
      ((∃ formed, formSteps C sc steps = .ok formed) ∧ sc.concrete = none ∧ steps ≠ [] ∧ b = true)

/-- A range fact that the lexical lookup finds gives, at written values that
have integer values there, an instance that holds wherever the fact holds.
The premises are the rules' own: the fact is a range requirement or a loop
header's range invariant, which PRF-2's lexical lookup reads, formed there
[REL-5], in a setting whose integer types have no parts [TYPE-12], its bound
variables having distinct names [TYPE-6]. Without them it is false
(`research/investigations/spec-redesign/LEAN-L10.md`, "NamedInstanceSound"):
a read with a step from a bound variable, or a variant atom of one, has no
value in the clause and may have one at a written value; an entry former of a
bound variable, which a postcondition forms, is no read in the clause; and a
row over a bound variable takes the bound variable's type in the clause and
the written value's in the instance. -/
def NamedInstanceSound : Prop :=
  ∀ (σ : RelSetting) (f : RelFrame σ) (ctx : PlaceCtx σ) (k : PlaceKind) (c : RangeClause)
    (vals : List Term),
    (k = .requirement ∨ k = .headerInvariant) →
    rangeFailure σ ctx k [] c = none →
    σ.IntsHaveNoParts →
    (c.binders.map (·.var)).Nodup →
    vals.length = c.binders.length →
    (∀ v ∈ vals, ∃ z, evalInt σ f v = some z) →
    holdsRange σ f c → Holds σ f (rangeInstance c [] vals)

/-- Substitution into a formed range, including a carried type range
whose receiver has already been replaced with its captured name. A
postcondition may distinguish the entry version and is excluded. -/
def FormedRangeInstanceSound : Prop :=
  ∀ (σ : RelSetting) (f : RelFrame σ) (ctx : PlaceCtx σ) (k : PlaceKind) (c : RangeClause)
    (vals : List Term),
    k ≠ .postcondition →
    rangeFailure σ ctx k [] c = none →
    σ.IntsHaveNoParts →
    (c.binders.map (·.var)).Nodup →
    vals.length = c.binders.length →
    (∀ v ∈ vals, ∃ z, evalInt σ f v = some z) →
    holdsRange σ f c → Holds σ f (rangeInstance c [] vals)

/-! ## Proofs -/

section Proofs

variable {σ : RelSetting} {f : RelFrame σ}

theorem evalVal_of_evalInt {t : Term} {x : Int} (h : evalInt σ f t = some x) :
    evalVal σ f t = some (.int x) := by
  unfold evalInt at h
  cases hv : evalVal σ f t with
  | none => rw [hv] at h; simp at h
  | some v =>
    rw [hv] at h
    cases v with
    | int z =>
      simp [Option.bind, Val.asInt] at h
      subst h
      rfl
    | other w => simp [Option.bind, Val.asInt] at h

theorem evalInt_lit {b : Nat} {s : Bool} {z : Int} : evalInt σ f (.lit b s z) = some z := by
  unfold evalInt
  simp only [evalVal]
  rfl

theorem evalInt_add {a b : Term} {x y : Int} (ha : evalInt σ f a = some x)
    (hb : evalInt σ f b = some y) : evalInt σ f (.add a b) = some (x + y) := by
  unfold evalInt at ha hb ⊢
  simp only [evalVal, ha, hb]
  rfl

theorem evalInt_sub {a b : Term} {x y : Int} (ha : evalInt σ f a = some x)
    (hb : evalInt σ f b = some y) : evalInt σ f (.sub a b) = some (x - y) := by
  unfold evalInt at ha hb ⊢
  simp only [evalVal, ha, hb]
  rfl

theorem evalInt_mul {a b : Term} {x y : Int} (ha : evalInt σ f a = some x)
    (hb : evalInt σ f b = some y) : evalInt σ f (.mul a b) = some (x * y) := by
  unfold evalInt at ha hb ⊢
  simp only [evalVal, ha, hb]
  rfl

/-- A comparison of two integer values holds exactly when it holds of the
integers. -/
theorem holds_cmp_ints {op : Cmp} {a b : Term} {x y : Int} (ha : evalInt σ f a = some x)
    (hb : evalInt σ f b = some y) : Holds σ f (.rel (.cmp op a b)) ↔ op.eval x y = true := by
  have ha' := evalVal_of_evalInt ha
  have hb' := evalVal_of_evalInt hb
  simp only [Holds, evalRel, ha', hb']
  simp

theorem mul_nonpos_of_nonneg {z e : Int} (hz : 0 ≤ z) (he : e ≤ 0) : z * e ≤ 0 := by
  have h := Int.mul_nonneg hz (show 0 ≤ -e by omega)
  rw [Int.mul_neg] at h
  omega

end Proofs

theorem stepRelHoldsWhereWritten : StepRelHoldsWhereWritten := by
  intro σ f op a b x y ha hb hh
  refine ⟨?_, ?_⟩
  · intro s hs
    simp only [ProofUse.unfolded, Option.some.injEq] at hs
    subst hs
    exact hh
  · intro m z hm hz s hs
    have hxy := (holds_cmp_ints ha hb).mp hh
    cases op with
    | ne => simp [ProofUse.unfolded, scaledRel, Cmp.written] at hs
    | lt =>
      simp [ProofUse.unfolded, scaledRel, Cmp.written] at hs
      subst hs
      rw [holds_cmp_ints (evalInt_mul hm (evalInt_add (evalInt_sub ha hb) evalInt_lit)) evalInt_lit]
      simp only [Cmp.eval, decide_eq_true_eq] at hxy ⊢
      exact mul_nonpos_of_nonneg hz (by omega)
    | le =>
      simp [ProofUse.unfolded, scaledRel, Cmp.written] at hs
      subst hs
      rw [holds_cmp_ints (evalInt_mul hm (evalInt_sub ha hb)) evalInt_lit]
      simp only [Cmp.eval, decide_eq_true_eq] at hxy ⊢
      exact mul_nonpos_of_nonneg hz (by omega)
    | gt =>
      simp [ProofUse.unfolded, scaledRel, Cmp.written] at hs
      subst hs
      rw [holds_cmp_ints (evalInt_mul hm (evalInt_add (evalInt_sub hb ha) evalInt_lit)) evalInt_lit]
      simp only [Cmp.eval, decide_eq_true_eq] at hxy ⊢
      exact mul_nonpos_of_nonneg hz (by omega)
    | ge =>
      simp [ProofUse.unfolded, scaledRel, Cmp.written] at hs
      subst hs
      rw [holds_cmp_ints (evalInt_mul hm (evalInt_sub hb ha)) evalInt_lit]
      simp only [Cmp.eval, decide_eq_true_eq] at hxy ⊢
      exact mul_nonpos_of_nonneg hz (by omega)
    | eq =>
      simp [ProofUse.unfolded, scaledRel, Cmp.written] at hs
      subst hs
      rw [holds_cmp_ints (evalInt_mul hm (evalInt_sub ha hb)) evalInt_lit]
      simp only [Cmp.eval, decide_eq_true_eq] at hxy ⊢
      subst hxy
      simp

theorem onlyTargetEnters : OnlyTargetEnters := by
  intro σ D C sc st steps target s hs
  unfold factsAfter at hs
  split at hs
  · split at hs
    · simpa using hs
    · simp at hs
  · simp at hs

end Kernel
