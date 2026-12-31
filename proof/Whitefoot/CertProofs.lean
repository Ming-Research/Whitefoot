module

public import Whitefoot.CertStatements
public import Whitefoot.RelProofs

/-!
# The proofs of part L10

The statements of `CertStatements.lean` that its own file leaves open:
a scaled step's fold keeps its meaning, every relation an accepted
certificate's steps give holds in the entering state, the derivation that
judges a certificate is sound, redundancy reads only the basis, and a named
step's instance of a range fact holds where the fact does. The last rests on
a substitution lemma: binding a range clause's variables to integers gives
each guard, conclusion and range end the meaning of the same relation with
the written values in their place, for what formation admits at the places
the lexical and type lookups read (`cert_subst_term`, `cert_formed_rel`).
`research/investigations/spec-redesign/LEAN-L10.md` records the premises.
-/

@[expose] public section


namespace Kernel

/-! ## Lists, options and `Except` -/

theorem cert_bind_ok {ε α β : Type} {x : Except ε α} {g : α → Except ε β} {b : β}
    (h : (x >>= g) = .ok b) : ∃ a, x = .ok a ∧ g a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem cert_bind_error {ε α β : Type} {x : Except ε α} {g : α → Except ε β} {e : ε}
    (h : (x >>= g) = .error e) : x = .error e ∨ ∃ a, x = .ok a ∧ g a = .error e := by
  cases x with
  | error e' =>
    cases h
    exact Or.inl rfl
  | ok a => exact Or.inr ⟨a, rfl, h⟩

theorem cert_mapM_ok {α β ε : Type} {g : α → Except ε β} :
    ∀ {l : List α} {rs : List β}, l.mapM g = .ok rs → ∀ r ∈ rs, ∃ a ∈ l, g a = .ok r
  | [], _, h, r, hr => by
    simp only [List.mapM_nil] at h
    cases h
    simp at hr
  | a :: l, _, h, r, hr => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := cert_bind_ok h
    obtain ⟨bs, hbs, h⟩ := cert_bind_ok h
    cases h
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨a, List.mem_cons.2 (Or.inl rfl), hb⟩
    · obtain ⟨a', ha', h'⟩ := cert_mapM_ok hbs r hr
      exact ⟨a', List.mem_cons.2 (Or.inr ha'), h'⟩

theorem cert_mapM_error {α β ε : Type} {g : α → Except ε β} :
    ∀ {l : List α} {e : ε}, l.mapM g = .error e → ∃ a ∈ l, g a = .error e
  | [], _, h => by
    simp only [List.mapM_nil] at h
    cases h
  | a :: l, _, h => by
    rw [List.mapM_cons] at h
    rcases cert_bind_error h with h1 | ⟨b, _, h⟩
    · exact ⟨a, List.mem_cons.2 (Or.inl rfl), h1⟩
    · rcases cert_bind_error h with h2 | ⟨bs, _, h⟩
      · obtain ⟨a', ha', h'⟩ := cert_mapM_error h2
        exact ⟨a', List.mem_cons.2 (Or.inr ha'), h'⟩
      · cases h

theorem cert_firstOf_none {α : Type} {stage : α → Modules.Stage} :
    ∀ {l : List α}, firstOfEarliestStage stage l = none → l = []
  | [], _ => rfl
  | a :: l, h => by
    simp only [firstOfEarliestStage] at h
    split at h
    · split at h <;> cases h
    · cases h

theorem cert_firstOf_mem {α : Type} {stage : α → Modules.Stage} :
    ∀ {l : List α} {x : α}, firstOfEarliestStage stage l = some x → x ∈ l
  | [], _, h => by simp [firstOfEarliestStage] at h
  | a :: l, x, h => by
    simp only [firstOfEarliestStage] at h
    split at h
    · rename_i b hb
      split at h
      · cases h
        exact List.mem_cons.2 (Or.inr (cert_firstOf_mem hb))
      · cases h
        exact List.mem_cons.2 (Or.inl rfl)
    · cases h
      exact List.mem_cons.2 (Or.inl rfl)

theorem cert_lookup_append_none {β : Type} {x : String} {l₂ : List (String × β)} :
    ∀ {l₁ : List (String × β)}, List.lookup x l₁ = none → List.lookup x (l₁ ++ l₂) = List.lookup x l₂
  | [], _ => rfl
  | (y, v) :: l₁, h => by
    cases hxy : x == y with
    | true =>
      first
      | (simp only [List.lookup, hxy] at h; cases h)
      | simp [List.lookup, hxy] at h
    | false =>
      simp only [List.lookup, hxy] at h
      simp only [List.cons_append, List.lookup, hxy]
      exact cert_lookup_append_none h

theorem cert_lookup_append_some {β : Type} {x : String} {l₂ : List (String × β)} {v : β} :
    ∀ {l₁ : List (String × β)}, List.lookup x l₁ = some v → List.lookup x (l₁ ++ l₂) = some v
  | [], h => by simp at h
  | (y, w) :: l₁, h => by
    cases hxy : x == y with
    | true =>
      simp only [List.lookup, hxy] at h
      simp only [List.cons_append, List.lookup, hxy]
      exact h
    | false =>
      simp only [List.lookup, hxy] at h
      simp only [List.cons_append, List.lookup, hxy]
      exact cert_lookup_append_some h

theorem cert_contains_iff {B : List String} {x : String} : B.contains x = true ↔ x ∈ B := by
  first
  | exact List.contains_iff_mem
  | exact List.elem_iff
  | simp

/-! ## FoldKeepsMeaning -/

section Fold

variable {σ : RelSetting} {f : RelFrame σ}

theorem cert_evalInt_of_val {g : RelFrame σ} {t : Term} {z : Int} (h : evalVal σ g t = some (.int z)) :
    evalInt σ g t = some z := by
  unfold evalInt
  rw [h]
  try rfl

theorem cert_evalInt_add_inv {a b : Term} {v : Int} (h : evalInt σ f (.add a b) = some v) :
    ∃ x y, evalInt σ f a = some x ∧ evalInt σ f b = some y ∧ v = x + y := by
  unfold evalInt at h ⊢
  cases ha : (evalVal σ f a).bind Val.asInt with
  | none => simp [evalVal, ha] at h
  | some x =>
    cases hb : (evalVal σ f b).bind Val.asInt with
    | none => simp [evalVal, ha, hb] at h
    | some y =>
      simp only [evalVal, ha, hb] at h
      exact ⟨x, y, rfl, rfl, by simpa [Val.asInt] using h.symm⟩

theorem cert_evalInt_sub_inv {a b : Term} {v : Int} (h : evalInt σ f (.sub a b) = some v) :
    ∃ x y, evalInt σ f a = some x ∧ evalInt σ f b = some y ∧ v = x - y := by
  unfold evalInt at h ⊢
  cases ha : (evalVal σ f a).bind Val.asInt with
  | none => simp [evalVal, ha] at h
  | some x =>
    cases hb : (evalVal σ f b).bind Val.asInt with
    | none => simp [evalVal, ha, hb] at h
    | some y =>
      simp only [evalVal, ha, hb] at h
      exact ⟨x, y, rfl, rfl, by simpa [Val.asInt] using h.symm⟩

theorem cert_evalInt_mul_inv {a b : Term} {v : Int} (h : evalInt σ f (.mul a b) = some v) :
    ∃ x y, evalInt σ f a = some x ∧ evalInt σ f b = some y ∧ v = x * y := by
  unfold evalInt at h ⊢
  cases ha : (evalVal σ f a).bind Val.asInt with
  | none => simp [evalVal, ha] at h
  | some x =>
    cases hb : (evalVal σ f b).bind Val.asInt with
    | none => simp [evalVal, ha, hb] at h
    | some y =>
      simp only [evalVal, ha, hb] at h
      exact ⟨x, y, rfl, rfl, by simpa [Val.asInt] using h.symm⟩

variable {D : Derivation σ} {C : CertSetting σ D} {st : D.State} {m : String}

/-- A product the state folds has the product of its operands' values. -/
theorem cert_fold_value {w r : Term} {z v : Int} (hF : FoldAt C st f)
    (h : foldValue C st m w = some r) (hz : evalInt σ f (.name m) = some z)
    (hv : evalInt σ f w = some v) : evalInt σ f r = some (z * v) := by
  unfold foldValue at h
  obtain ⟨⟨x, y, r'⟩, hmem, hg⟩ := List.exists_of_findSome?_eq_some h
  have hprod := hF.1 x y r' hmem
  have hsame := hF.2
  dsimp only at hg
  split at hg
  · rename_i hc
    cases hg
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ex : evalInt σ f x = some z := by
        unfold evalInt
        rw [hsame x (.name m) h1]
        exact hz
      have ey : evalInt σ f y = some v := by
        unfold evalInt
        rw [hsame y w h2]
        exact hv
      exact hprod z v ex ey
    · have ex : evalInt σ f x = some v := by
        unfold evalInt
        rw [hsame x w h1]
        exact hv
      have ey : evalInt σ f y = some z := by
        unfold evalInt
        rw [hsame y (.name m) h2]
        exact hz
      rw [Int.mul_comm z v]
      exact hprod v z ex ey
  · cases hg

/-- Leaves where scaleTerm consults the state's product table. -/
def FoldLeaf (σ : RelSetting) : Term → Term → Prop
  | .add a b, t | .sub a b, t => FoldLeaf σ a t ∨ FoldLeaf σ b t
  | .mul a b, t =>
    if ((Term.mul a b).foldConst σ).isSome then False
    else if (a.foldConst σ).isSome then FoldLeaf σ b t
    else if (b.foldConst σ).isSome then FoldLeaf σ a t
    else t = .mul a b
  | e, t => t = e ∧ (e.foldConst σ).isSome = false

/-- Only the written operands and the returned product need frame values.
An internal name used to match a node need not be a frame root. -/
def ProductAt (C : CertSetting σ D) (st : D.State) (f : RelFrame σ) (m : String) (t : Term) : Prop :=
  ∀ r, foldValue C st m t = some r → ∀ z v, evalInt σ f (.name m) = some z →
    evalInt σ f t = some v → evalInt σ f r = some (z * v)

def FoldInputs (C : CertSetting σ D) (st : D.State) (f : RelFrame σ) (m : String) (e : Term) : Prop :=
  ∀ t, FoldLeaf σ e t → ProductAt C st f m t

theorem FoldAt.inputs (all : FoldAt C st f) (m : String) (e : Term) : FoldInputs C st f m e :=
  fun _ _ _ found _ _ hz hv => cert_fold_value all found hz hv

theorem cert_foldOrFail {t e' : Term} {z v : Int} (hF : ProductAt C st f m t)
    (h : foldOrFail C st m t = .ok e') (hz : evalInt σ f (.name m) = some z)
    (hv : evalInt σ f t = some v) : evalInt σ f e' = some (z * v) := by
  unfold foldOrFail at h
  cases hfv : foldValue C st m t with
  | none =>
    rw [hfv] at h
    cases h
  | some r =>
    rw [hfv] at h
    cases h
    exact hF _ hfv _ _ hz hv

/-- A value of `e` that is no sum, difference or product scales to its
constant times the multiplicity, or to the result its product folds to. -/
theorem cert_scale_leaf {t e' : Term} {z v : Int}
    (hF : (t.foldConst σ).isSome = false → ProductAt C st f m t)
    (h : (if (t.foldConst σ).isSome then (.ok (.mul t (.name m)) : Except Term Term)
      else foldOrFail C st m t) = .ok e')
    (hz : evalInt σ f (.name m) = some z) (hv : evalInt σ f t = some v) :
    evalInt σ f e' = some (z * v) := by
  split at h
  · cases h
    rw [evalInt_mul hv hz, Int.mul_comm v z]
  · rename_i nc
    exact cert_foldOrFail (hF (by simpa using nc)) h hz hv

theorem cert_fold_keeps {z : Int}
    (hz : evalInt σ f (.name m) = some z) :
    ∀ (e e' : Term) (v : Int), FoldInputs C st f m e →
      scaleTerm C st m e = .ok e' → evalInt σ f e = some v →
      evalInt σ f e' = some (z * v)
  | .add a b, e', v, hF, hs, hv => by
    obtain ⟨x, y, hx, hy, rfl⟩ := cert_evalInt_add_inv hv
    cases ha : scaleTerm C st m a with
    | error w => simp [scaleTerm, ha] at hs
    | ok a' =>
      cases hb : scaleTerm C st m b with
      | error w => simp [scaleTerm, ha, hb] at hs
      | ok b' =>
        simp only [scaleTerm, ha, hb] at hs
        cases hs
        rw [evalInt_add (cert_fold_keeps hz a a' x (fun t ht => hF t (.inl ht)) ha hx)
          (cert_fold_keeps hz b b' y (fun t ht => hF t (.inr ht)) hb hy), Int.mul_add]
  | .sub a b, e', v, hF, hs, hv => by
    obtain ⟨x, y, hx, hy, rfl⟩ := cert_evalInt_sub_inv hv
    cases ha : scaleTerm C st m a with
    | error w => simp [scaleTerm, ha] at hs
    | ok a' =>
      cases hb : scaleTerm C st m b with
      | error w => simp [scaleTerm, ha, hb] at hs
      | ok b' =>
        simp only [scaleTerm, ha, hb] at hs
        cases hs
        rw [evalInt_sub (cert_fold_keeps hz a a' x (fun t ht => hF t (.inl ht)) ha hx)
          (cert_fold_keeps hz b b' y (fun t ht => hF t (.inr ht)) hb hy), Int.mul_sub]
  | .mul a b, e', v, hF, hs, hv => by
    obtain ⟨x, y, hx, hy, rfl⟩ := cert_evalInt_mul_inv hv
    simp only [scaleTerm] at hs
    split at hs
    · cases hs
      rw [evalInt_mul (evalInt_mul hx hy) hz, Int.mul_comm (x * y) z]
    · rename_i nc
      split at hs
      · rename_i ca
        have right : FoldInputs C st f m b := fun t ht => hF t (by
          simpa only [FoldLeaf, ite_eq_right nc, ite_eq_left ca] using ht)
        cases hb : scaleTerm C st m b with
        | error w => simp [hb] at hs
        | ok b' =>
          simp only [hb] at hs
          cases hs
          rw [evalInt_mul hx (cert_fold_keeps hz b b' y right hb hy), Int.mul_left_comm]
      · rename_i na
        split at hs
        · rename_i cb
          have left : FoldInputs C st f m a := fun t ht => hF t (by
            simpa only [FoldLeaf, ite_eq_right nc, ite_eq_right na, ite_eq_left cb] using ht)
          cases ha : scaleTerm C st m a with
          | error w => simp [ha] at hs
          | ok a' =>
            simp only [ha] at hs
            cases hs
            rw [evalInt_mul (cert_fold_keeps hz a a' x left ha hx) hy, Int.mul_assoc]
        · rename_i nb
          have leaf : FoldLeaf σ (.mul a b) (.mul a b) := by
            simp only [FoldLeaf, ite_eq_right nc, ite_eq_right na, ite_eq_right nb]
          exact cert_foldOrFail (hF _ leaf) hs hz (evalInt_mul hx hy)
  | .lit b s k, _, _, hF, hs, hv => cert_scale_leaf (fun nc => hF _ ⟨rfl, nc⟩) hs hz hv
  | .flt b p, _, _, hF, hs, hv => cert_scale_leaf (fun nc => hF _ ⟨rfl, nc⟩) hs hz hv
  | .name x, _, _, hF, hs, hv => cert_scale_leaf (fun nc => hF _ ⟨rfl, nc⟩) hs hz hv
  | .entry t, _, _, hF, hs, hv => cert_scale_leaf (fun nc => hF _ ⟨rfl, nc⟩) hs hz hv
  | .field t fl, _, _, hF, hs, hv => cert_scale_leaf (fun nc => hF _ ⟨rfl, nc⟩) hs hz hv
  | .payload t vr fl, _, _, hF, hs, hv => cert_scale_leaf (fun nc => hF _ ⟨rfl, nc⟩) hs hz hv
  | .deref t, _, _, hF, hs, hv => cert_scale_leaf (fun nc => hF _ ⟨rfl, nc⟩) hs hz hv
  | .index t i, _, _, hF, hs, hv => cert_scale_leaf (fun nc => hF _ ⟨rfl, nc⟩) hs hz hv
  | .measure t k, _, _, hF, hs, hv => cert_scale_leaf (fun nc => hF _ ⟨rfl, nc⟩) hs hz hv
  | .row r tys args, _, _, hF, hs, hv => cert_scale_leaf (fun nc => hF _ ⟨rfl, nc⟩) hs hz hv

end Fold

theorem foldKeepsMeaning : FoldKeepsMeaning := by
  intro σ D C st f m e e' z v hF hM hs hz hv
  exact cert_fold_keeps hz e e' v ((hF st f hM).inputs m e) hs hv

/-! ## StepsHoldInEnteringState -/

section Steps

variable {σ : RelSetting} {D : Derivation σ}

theorem cert_formStep_scaled (C : CertSetting σ D) (sc : Scope σ) (i : Nat) (m : String) (op : Cmp)
    (a b : Term) :
    formStep C sc i (.scaled m op a b) =
      match firstOfEarliestStage PrfRejection.stage (certScaledFails sc i m op a b) with
      | some r => .error r
      | none => .ok (.of i (.rel (.cmp op a b)) (some (m, (Cmp.written op a b).1, (Cmp.written op a b).2))) := by
  rfl

theorem cert_scaled_ok {C : CertSetting σ D} {sc : Scope σ} {i : Nat} {m : String} {op : Cmp}
    {a b : Term} {s : FormedStep} (h : formStep C sc i (.scaled m op a b) = .ok s) :
    s = FormedStep.of i (.rel (.cmp op a b)) (some (m, (Cmp.written op a b).1, (Cmp.written op a b).2)) ∧
      certScaledFails sc i m op a b = [] := by
  rw [cert_formStep_scaled] at h
  cases hf : firstOfEarliestStage PrfRejection.stage (certScaledFails sc i m op a b) with
  | some r =>
    rw [hf] at h
    cases h
  | none =>
    rw [hf] at h
    cases h
    exact ⟨rfl, cert_firstOf_none hf⟩

theorem cert_scaledFails_nil {sc : Scope σ} {i : Nat} {m : String} {op : Cmp} {a b : Term}
    (h : certScaledFails sc i m op a b = []) :
    (∃ ty, multiplicityType sc m = some ty ∧ σ.unsigned ty = true) ∧ op ≠ .ne ∧
      integerSides sc a b = true := by
  refine ⟨?_, ?_, ?_⟩
  · cases hmt : multiplicityType sc m with
    | none => simp [certScaledFails, hmt] at h
    | some ty =>
      cases hu : σ.unsigned ty with
      | false =>
        cases hp : pendingFailure sc.ctx .localInvariant [] m <;>
          simp [certScaledFails, hmt, hp, hu] at h
      | true => exact ⟨ty, rfl, hu⟩
  · intro hop
    subst hop
    cases hr : relFailure σ sc.ctx .localInvariant [] (.cmp .ne a b) <;>
      simp [certScaledFails, hr] at h
  · cases hi : integerSides sc a b with
    | true => rfl
    | false =>
      cases hr : relFailure σ sc.ctx .localInvariant [] (.cmp op a b) <;>
        simp [certScaledFails, hr, hi] at h

/-- A formed step with a multiplicity is a scaled step. -/
theorem cert_formStep_some_scaled {C : CertSetting σ D} {sc : Scope σ} {i : Nat} {u : ProofUse}
    {s : FormedStep} {m : String} {e : Term} {k : CmpForm} (h : formStep C sc i u = .ok s)
    (hs : s.scaled = some (m, e, k)) : ∃ op a b, u = .scaled m op a b := by
  cases u with
  | cmp op a b =>
    cases hr : relFailure σ sc.ctx .localInvariant [] (.cmp op a b) with
    | some e' => simp [formStep, hr] at h
    | none =>
      simp only [formStep, hr] at h
      cases h
      simp [FormedStep.of] at hs
  | named name args =>
    cases hfs : args.findSome? (termFailure σ sc.ctx .localInvariant []) with
    | some e' => simp [formStep, hfs] at h
    | none =>
      cases hl : lookupNamed C sc name args with
      | error nf => simp [formStep, hfs, hl] at h
      | ok s' =>
        cases hb : boundValueFailure sc name args with
        | some e' => simp [formStep, hfs, hl, hb] at h
        | none =>
          simp only [formStep, hfs, hl, hb] at h
          cases h
          simp [FormedStep.of] at hs
  | scaled m' op a b =>
    obtain ⟨hs', -⟩ := cert_scaled_ok h
    subst hs'
    have h1 : (some (m', (Cmp.written op a b).1, (Cmp.written op a b).2) : Option (String × Term × CmpForm)) =
        some (m, e, k) := hs
    cases Option.some.inj h1
    exact ⟨op, a, b, rfl⟩

theorem cert_formSteps_mem {C : CertSetting σ D} {sc : Scope σ} {steps : List ProofUse}
    {formed : List FormedStep} (h : formSteps C sc steps = .ok formed) :
    ∀ s ∈ formed, ∃ i u, formStep C sc i u = .ok s := by
  intro s hs
  simp only [formSteps] at h
  split at h
  · cases h
  · cases h
    obtain ⟨res, hres, hsome⟩ := List.mem_filterMap.1 hs
    obtain ⟨⟨u, i⟩, -, rfl⟩ := List.mem_map.1 hres
    refine ⟨i, u, ?_⟩
    cases hfs : formStep C sc i u with
    | error e => simp [hfs] at hsome
    | ok s' =>
      simp [hfs] at hsome
      subst hsome
      rfl

theorem cert_judge_ok {S : StepJudge} {bd : Bool} {steps : List ProofUse} {rels : List Stated}
    (h : judgeProofSteps S bd steps = .ok rels) :
    ∃ formed, S.form steps = .ok formed ∧ S.derive formed = .ok rels := by
  unfold judgeProofSteps at h
  split at h
  · cases h
  · rename_i formed hf
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · exact ⟨formed, hf, h⟩

variable {f : RelFrame σ}

/-- The two sides of a comparison that holds have values. -/
theorem cert_cmp_vals {op : Cmp} {a b : Term} (h : evalRel σ f (.cmp op a b) = some true) :
    ∃ va vb, evalVal σ f a = some va ∧ evalVal σ f b = some vb := by
  cases ha : evalVal σ f a with
  | none => simp [evalRel, ha] at h
  | some va =>
    cases hb : evalVal σ f b with
    | none => simp [evalRel, ha, hb] at h
    | some vb => exact ⟨va, vb, rfl, rfl⟩

theorem cert_written_int {op : Cmp} {a b : Term} {x y : Int} (hx : evalInt σ f a = some x)
    (hy : evalInt σ f b = some y) : ∃ w, evalInt σ f (Cmp.written op a b).1 = some w := by
  cases op <;>
    first
    | exact ⟨_, evalInt_sub hx hy⟩
    | exact ⟨_, evalInt_sub hy hx⟩
    | exact ⟨_, evalInt_add (evalInt_sub hx hy) evalInt_lit⟩
    | exact ⟨_, evalInt_add (evalInt_sub hy hx) evalInt_lit⟩

theorem cert_unfolded_scaled {m : String} {op : Cmp} {a b : Term} (hne : op ≠ .ne) :
    ProofUse.unfolded (.scaled m op a b) =
      some (.rel (.cmp (Cmp.written op a b).2.cmp (.mul (.name m) (Cmp.written op a b).1) (.lit 64 true 0))) := by
  cases op <;> first | exact absurd rfl hne | rfl

def ScaleInputs (sc : Scope σ) (f : RelFrame σ) (s : FormedStep) (m : String) : Prop :=
  (∀ ty, multiplicityType sc m = some ty → σ.unsigned ty = true →
    ∃ z, evalInt σ f (.name m) = some z ∧ 0 ≤ z) ∧
  ∀ op a b, s.derived = .rel (.cmp op a b) → ∀ t, t = a ∨ t = b → ∀ ty v,
    typeOf σ (sc.ctx.rootTy .localInvariant []) t = some ty → σ.isInteger ty = true →
    evalVal σ f t = some v → ∃ z, v = .int z

/-- A scaled step's relation, `n * e` with its products folded against `0`,
holds where its comparison does. -/
theorem cert_scaled_holds {C : CertSetting σ D} {sc : Scope σ} {st : D.State}
    {steps : List ProofUse} {formed : List FormedStep} {s : FormedStep} {m : String} {e e' : Term}
    {k : CmpForm} (hF : FoldInputs C st f m e) (hV : ScaleInputs sc f s m)
    (hform : formSteps C sc steps = .ok formed) (hs : s ∈ formed) (hsc : s.scaled = some (m, e, k))
    (hheld : Holds σ f s.derived) (hse : scaleTerm C st m e = .ok e') :
    Holds σ f (.rel (.cmp k.cmp e' (.lit 64 true 0))) := by
  obtain ⟨i, u, hfs⟩ := cert_formSteps_mem hform s hs
  obtain ⟨op, a, b, rfl⟩ := cert_formStep_some_scaled hfs hsc
  obtain ⟨hseq, hnil⟩ := cert_scaled_ok hfs
  obtain ⟨⟨ty, hty, hun⟩, hne, hint⟩ := cert_scaledFails_nil hnil
  subst hseq
  have h1 : (some (m, (Cmp.written op a b).1, (Cmp.written op a b).2) : Option (String × Term × CmpForm)) =
      some (m, e, k) := hsc
  cases Option.some.inj h1
  have hheld' : Holds σ f (.rel (.cmp op a b)) := hheld
  obtain ⟨hVm, hVt⟩ := hV
  obtain ⟨va, vb, hva, hvb⟩ := cert_cmp_vals hheld'
  unfold integerSides at hint
  cases hta : typeOf σ (sc.ctx.rootTy .localInvariant []) a with
  | none => simp [hta] at hint
  | some ta =>
    cases htb : typeOf σ (sc.ctx.rootTy .localInvariant []) b with
    | none => simp [hta, htb] at hint
    | some tb =>
      simp only [hta, htb, Bool.and_eq_true] at hint
      obtain ⟨x, rfl⟩ := hVt op a b rfl a (.inl rfl) ta va hta hint.1 hva
      obtain ⟨y, rfl⟩ := hVt op a b rfl b (.inr rfl) tb vb htb hint.2 hvb
      have hx : evalInt σ f a = some x := cert_evalInt_of_val hva
      have hy : evalInt σ f b = some y := cert_evalInt_of_val hvb
      obtain ⟨z, hz, hz0⟩ := hVm ty hty hun
      obtain ⟨w, hw⟩ := cert_written_int (op := op) hx hy
      have hs1 := (stepRelHoldsWhereWritten σ f op a b x y hx hy hheld').2 m z hz hz0 _
        (cert_unfolded_scaled hne)
      have hmw : evalInt σ f (.mul (.name m) (Cmp.written op a b).1) = some (z * w) := evalInt_mul hz hw
      have hev := (holds_cmp_ints hmw evalInt_lit).1 hs1
      have he' : evalInt σ f e' = some (z * w) := cert_fold_keeps hz _ _ w hF hse hw
      exact (holds_cmp_ints he' evalInt_lit).2 hev

end Steps

/-- Only operations used by this active step need justification in this frame. -/
structure CertStepAt {σ : RelSetting} {D : Derivation σ} (C : CertSetting σ D)
    (sc : Scope σ) (st : D.State) (f : RelFrame σ) (s : FormedStep) : Prop where
  held : ∀ fact vals r, s.named = some (fact, vals) → C.held st fact vals = some r → Holds σ f r
  derived : s.heldInstance C st = none →
    D.derives st (.holds .localInvariant 0 s.derived none) = true → Holds σ f s.derived
  scaled : ∀ m e k, s.scaled = some (m, e, k) → FoldInputs C st f m e ∧ ScaleInputs sc f s m

/-- Formation covers all steps. Only the active ones reach derivation. -/
theorem cert_steps_of_subset {σ : RelSetting} {D : Derivation σ} (C : CertSetting σ D)
    (sc : Scope σ) (st : D.State) (f : RelFrame σ)
    {steps : List ProofUse} {formed active : List FormedStep} {rels : List Stated}
    (hform : formSteps C sc steps = .ok formed) (subset : ∀ s ∈ active, s ∈ formed)
    (hder : deriveSteps C st active = .ok rels)
    (inputs : ∀ s ∈ active, CertStepAt C sc st f s) : ∀ r ∈ rels, Holds σ f r := by
  intro r hr
  unfold deriveSteps at hder
  obtain ⟨s, hs, hg⟩ := cert_mapM_ok hder r hr
  obtain ⟨heldAt, derivedAt, scaledAt⟩ := inputs s hs
  dsimp only at hg
  split at hg
  · cases hg
  split at hg
  · rename_i held hheld
    cases hg
    cases hn : s.named with
    | none => simp [FormedStep.heldInstance, hn] at hheld
    | some n =>
      obtain ⟨fact, vals⟩ := n
      exact heldAt fact vals _ hn (by simpa [FormedStep.heldInstance, hn] using hheld)
  rename_i missing
  split at hg
  · cases hg
  · rename_i hd
    have hd' : D.derives st (.holds .localInvariant 0 s.derived none) = true := by simpa using hd
    have hheld := derivedAt missing hd'
    cases hsc : s.scaled with
    | none =>
      simp only [hsc] at hg
      cases hg
      exact hheld
    | some p =>
      obtain ⟨m, e, k⟩ := p
      simp only [hsc] at hg
      cases hse : scaleTerm C st m e with
      | error w => simp [hse] at hg
      | ok e' =>
        simp only [hse] at hg
        cases hg
        obtain ⟨folds, typed⟩ := scaledAt m e k hsc
        exact cert_scaled_holds folds typed hform (subset s hs) hsc hheld hse

theorem stepsHoldInEnteringState : StepsHoldInEnteringState := by
  intro σ D C sc st b steps rels f hB hF hH hV hM h r hr
  obtain ⟨formed, hform, hder⟩ := cert_judge_ok h
  have hform' : formSteps C (sc st) steps = .ok formed := hform
  have hder' : deriveSteps C st formed = .ok rels := hder
  refine cert_steps_of_subset C (sc st) st f hform' (fun _ h => h) hder' ?_ r hr
  intro s _
  refine ⟨fun fact vals q _ => hH st f fact vals q hM, ?_, ?_⟩
  · exact fun _ hd => hB st (.holds .localInvariant 0 s.derived none) f rfl hd hM
  · intro m e _ _
    obtain ⟨mul, integer⟩ := hV st f hM
    exact ⟨(hF st f hM).inputs m e, mul m, fun _ _ _ _ t _ => integer t⟩

/-! ## CertifiedTargetHolds -/

theorem certifiedTargetHolds : CertifiedTargetHolds := by
  intro σ D C sc hB hF hH hV st o f h hM
  have hM' : D.models st f := hM
  cases o with
  | holds pl cl s cert =>
    cases cert with
    | none => exact hB st (.holds pl cl s none) f rfl h hM'
    | some steps =>
      cases hc : checkCertificate C (sc st) st steps s with
      | error e => simp [certified, hc] at h
      | ok rels =>
        have h' : D.derives st (.entails rels s) = true := by simpa [certified, hc] using h
        have hent : ObligationHolds σ f (.entails rels s) := hB st (.entails rels s) f rfl h' hM'
        exact hent (fun q hq => stepsHoldInEnteringState σ D C sc st (C.basis st s) steps rels f
          hB hF hH hV hM' hc q hq)
  | defined pl cl t => exact hB st (.defined pl cl t) f rfl h hM'
  | scopedDefined pl cl bs t => exact hB st (.scopedDefined pl cl bs t) f rfl h hM'
  | routed cl n s => exact hB st (.routed cl n s) f rfl h hM'
  | entails ps g => exact hB st (.entails ps g) f rfl h hM'

/-! ## RedundancyReadsOnlyBasis -/

section Redundancy

variable {σ : RelSetting} {D : Derivation σ}

theorem cert_scaledFails_cond {sc : Scope σ} {i : Nat} {m : String} {op : Cmp} {a b : Term}
    {x : PrfRejection} (hx : x ∈ certScaledFails sc i m op a b) : x.condition ≠ .redundant := by
  unfold certScaledFails at hx
  rcases List.mem_append.1 hx with hx | hx
  · split at hx
    · rw [List.mem_singleton] at hx
      subst hx
      intro hc
      cases hc
    · split at hx
      · rw [List.mem_singleton] at hx
        subst hx
        intro hc
        cases hc
      · split at hx
        · cases hx
        · rw [List.mem_singleton] at hx
          subst hx
          intro hc
          cases hc
  · split at hx
    · rw [List.mem_singleton] at hx
      subst hx
      intro hc
      cases hc
    · split at hx
      · rw [List.mem_singleton] at hx
        subst hx
        intro hc
        cases hc
      · cases hx

theorem cert_formStep_error_cond {C : CertSetting σ D} {sc : Scope σ} {i : Nat} {u : ProofUse}
    {r : PrfRejection} (h : formStep C sc i u = .error r) : r.condition ≠ .redundant := by
  cases u with
  | cmp op a b =>
    cases hr : relFailure σ sc.ctx .localInvariant [] (.cmp op a b) with
    | none => simp [formStep, hr] at h
    | some e =>
      simp only [formStep, hr] at h
      cases h
      intro hc
      cases hc
  | named name args =>
    cases hfs : args.findSome? (termFailure σ sc.ctx .localInvariant []) with
    | some e =>
      simp only [formStep, hfs] at h
      cases h
      intro hc
      cases hc
    | none =>
      cases hl : lookupNamed C sc name args with
      | error nf =>
        simp only [formStep, hfs, hl] at h
        cases h
        intro hc
        cases hc
      | ok s =>
        cases hb : boundValueFailure sc name args with
        | none => simp [formStep, hfs, hl, hb] at h
        | some e =>
          simp only [formStep, hfs, hl, hb] at h
          cases h
          intro hc
          cases hc
  | scaled m op a b =>
    rw [cert_formStep_scaled] at h
    cases hf : firstOfEarliestStage PrfRejection.stage (certScaledFails sc i m op a b) with
    | none =>
      rw [hf] at h
      cases h
    | some x =>
      rw [hf] at h
      cases h
      exact cert_scaledFails_cond (cert_firstOf_mem hf)

theorem cert_formSteps_error_cond {C : CertSetting σ D} {sc : Scope σ} {steps : List ProofUse}
    {r : PrfRejection} (h : formSteps C sc steps = .error r) : r.condition ≠ .redundant := by
  simp only [formSteps] at h
  split at h
  · rename_i x hx
    cases h
    obtain ⟨res, hres, hsome⟩ := List.mem_filterMap.1 (cert_firstOf_mem hx)
    obtain ⟨⟨u, i⟩, -, rfl⟩ := List.mem_map.1 hres
    cases hfs : formStep C sc i u with
    | error e =>
      simp [hfs] at hsome
      subst hsome
      exact cert_formStep_error_cond hfs
    | ok s => simp [hfs] at hsome
  · cases h

theorem cert_deriveSteps_error_cond {C : CertSetting σ D} {st : D.State} {formed : List FormedStep}
    {r : PrfRejection} (h : deriveSteps C st formed = .error r) : r.condition ≠ .redundant := by
  unfold deriveSteps at h
  obtain ⟨s, -, hg⟩ := cert_mapM_error h
  dsimp only at hg
  split at hg
  · cases hg
    intro hc
    cases hc
  split at hg
  · cases hg
  split at hg
  · cases hg
    intro hc
    cases hc
  · split at hg
    · cases hg
    · split at hg
      · cases hg
      · cases hg
        intro hc
        cases hc

/-- Steps that form reject as redundant only where the basis decides the
target of a certificate that has steps, judged as its body is written: no
later rejection names that condition. -/
theorem cert_judge_redundant {S : StepJudge} {b : Bool} {steps : List ProofUse}
    {formed : List FormedStep} {r : PrfRejection} (hf : S.form steps = .ok formed)
    (hd : ∀ e, S.derive formed = .error e → e.condition ≠ .redundant)
    (hr : judgeProofSteps S b steps = .error r) (hc : r.condition = .redundant) :
    (S.written && (!steps.isEmpty && b)) = true := by
  cases h : (S.written && (!steps.isEmpty && b)) with
  | true => rfl
  | false =>
    exfalso
    unfold judgeProofSteps at hr
    simp only [hf, h, Bool.false_eq_true, ↓reduceIte] at hr
    by_cases hlen : steps.length > maxSteps
    · simp only [hlen, ↓reduceIte] at hr
      cases hr
      cases hc
    · simp only [hlen, ↓reduceIte] at hr
      cases hrep : S.repeated formed with
      | some p =>
        obtain ⟨i, j⟩ := p
        simp only [hrep] at hr
        cases hr
        cases hc
      | none =>
        simp only [hrep] at hr
        exact hd r hr hc

end Redundancy

theorem redundancyReadsOnlyBasis : RedundancyReadsOnlyBasis := by
  intro σ D C sc st b steps
  constructor
  · rintro ⟨r, hr, hc⟩
    cases hfs : formSteps C sc steps with
    | error e =>
      exfalso
      have he : judgeProofSteps (StepJudge.at C sc st) b steps = .error e := by
        unfold judgeProofSteps
        simp only [StepJudge.at, hfs]
      rw [he] at hr
      cases hr
      exact cert_formSteps_error_cond hfs hc
    | ok formed =>
      refine ⟨⟨formed, rfl⟩, ?_⟩
      have hcond : (sc.concrete.isNone && (!steps.isEmpty && b)) = true :=
        cert_judge_redundant (S := StepJudge.at C sc st) hfs
          (fun e he => cert_deriveSteps_error_cond he) hr hc
      cases steps with
      | nil => simp at hcond
      | cons u us =>
        have h : sc.concrete = none ∧ b = true := by simpa using hcond
        exact ⟨h.1, List.cons_ne_nil u us, h.2⟩
  · rintro ⟨⟨formed, hfs⟩, hw, hne, rfl⟩
    refine ⟨{ rule := "PRF-1", node := .certificate, condition := .redundant,
              disposition := some .redundant, deletesSteps := true }, ?_, rfl⟩
    cases steps with
    | nil => exact absurd rfl hne
    | cons u us => simp [judgeProofSteps, StepJudge.at, hfs, hw]

/-! ## NamedInstanceSound: substitution -/

/-- Whether a term is a bound variable of `B`. -/
def Term.isBoundIn (B : List String) : Term → Prop
  | .name x => x ∈ B
  | _ => False

mutual
/-- A term whose type reads no bound variable of `B`: `typeOf` follows a
read's base, a sum's left side and a row's operands. -/
def CertTyOk (B : List String) : Term → Prop
  | .lit .. => True
  | .flt .. => True
  | .name x => x ∉ B
  | .entry t => CertTyOk B t
  | .field t _ => CertTyOk B t
  | .payload t _ _ => CertTyOk B t
  | .deref t => CertTyOk B t
  | .index t _ => CertTyOk B t
  | .measure t _ => CertTyOk B t
  | .row _ _ args => CertTysOk B args
  | .add a _ => CertTyOk B a
  | .sub a _ => CertTyOk B a
  | .mul a _ => CertTyOk B a

/-- The same of each operand. -/
def CertTysOk (B : List String) : Terms → Prop
  | .nil => True
  | .cons t r => CertTyOk B t ∧ CertTysOk B r
end

mutual
/-- What an instance substitutes into: a term with no entry former, no read
with a step whose root is a bound variable of `B`, and the same of a row's
operands, whose types read no bound variable. -/
def CertSubstOk (B : List String) : Term → Prop
  | .lit .. => True
  | .flt .. => True
  | .name _ => True
  | .entry _ => False
  | .field t _ => CertSubstOk B t ∧ ¬ t.isBoundIn B
  | .payload t _ _ => CertSubstOk B t ∧ ¬ t.isBoundIn B
  | .deref t => CertSubstOk B t ∧ ¬ t.isBoundIn B
  | .index t i => CertSubstOk B t ∧ ¬ t.isBoundIn B ∧ CertSubstOk B i
  | .measure t _ => CertSubstOk B t ∧ ¬ t.isBoundIn B
  | .row _ _ args => CertSubstsOk B args ∧ CertTysOk B args
  | .add a b => CertSubstOk B a ∧ CertSubstOk B b
  | .sub a b => CertSubstOk B a ∧ CertSubstOk B b
  | .mul a b => CertSubstOk B a ∧ CertSubstOk B b

/-- The same of each operand. -/
def CertSubstsOk (B : List String) : Terms → Prop
  | .nil => True
  | .cons t r => CertSubstOk B t ∧ CertSubstsOk B r
end

/-- A relation an instance substitutes into: its terms as `CertSubstOk`
says, a domain atom's operands typed apart from `B`, a variant atom's operand
no bound variable, and no `unchanged`. -/
def CertRelOk (B : List String) : Rel → Prop
  | .truth1 _ a => CertRelOk B a
  | .truth2 _ a b => CertRelOk B a ∧ CertRelOk B b
  | .cmp _ a b => CertSubstOk B a ∧ CertSubstOk B b
  | .defined _ a b => CertSubstOk B a ∧ CertSubstOk B b ∧ CertTyOk B a ∧ CertTyOk B b
  | .isV t _ _ => CertSubstOk B t ∧ ¬ t.isBoundIn B
  | .paired .. => False
  | .unchanged _ => False
  | .bare (.row _ _ args) => CertSubstsOk B args ∧ CertTysOk B args
  | .bare _ => False

/-- A frame with a range clause's variables bound to integers first. -/
def certFrame {σ : RelSetting} (f : RelFrame σ) (pre : List (String × Int)) : RelFrame σ :=
  { f with bound := pre ++ f.bound }

/-- The bound variables `B` are bound in `pre` and replaced in `m` by terms
whose values are those integers, and no other name is either. -/
def CertAgree (σ : RelSetting) (f : RelFrame σ) (B : List String) (pre : List (String × Int))
    (m : List (String × Term)) : Prop :=
  ∀ x, (x ∉ B → List.lookup x pre = none ∧ List.lookup x m = none) ∧
    (x ∈ B → ∃ z u, List.lookup x pre = some z ∧ List.lookup x m = some u ∧ evalVal σ f u = some (.int z))

section Subst

variable {σ : RelSetting} {f : RelFrame σ} {B : List String} {pre : List (String × Int)}
  {m : List (String × Term)}

theorem cert_frame_out {x : String} (h : List.lookup x pre = none) :
    List.lookup x (certFrame f pre).bound = List.lookup x f.bound :=
  cert_lookup_append_none h

theorem cert_readAt_name_out {x : String} (a : Bool) (h : List.lookup x pre = none) :
    readAt σ (certFrame f pre) a (.name x) = readAt σ f a (.name x) := by
  have hb := cert_frame_out (f := f) h
  simp only [readAt, hb]
  try rfl

theorem cert_evalVal_name_out {x : String} (h : List.lookup x pre = none) :
    evalVal σ (certFrame f pre) (.name x) = evalVal σ f (.name x) := by
  have hb := cert_frame_out (f := f) h
  simp only [evalVal, hb]
  try rfl

theorem cert_evalVal_name_in {x : String} {z : Int} (h : List.lookup x pre = some z) :
    evalVal σ (certFrame f pre) (.name x) = some (.int z) := by
  have hb : List.lookup x (certFrame f pre).bound = some z := cert_lookup_append_some h
  simp only [evalVal, hb]

theorem cert_tyOf_out {x : String} (h : List.lookup x pre = none) :
    (certFrame f pre).tyOf x = f.tyOf x := by
  have hb := cert_frame_out (f := f) h
  simp only [RelFrame.tyOf, hb]
  try rfl

theorem cert_stepDeref (a : Bool) : stepDeref σ (certFrame f pre) a = stepDeref σ f a :=
  funext fun _ => rfl

theorem cert_name_subst (hA : CertAgree σ f B pre m) (x : String) (hx : x ∉ B) :
    (Term.name x).substMany m = .name x := by
  have h := ((hA x).1 hx).2
  simp only [Term.substMany, h]

theorem cert_name_subst_in (hA : CertAgree σ f B pre m) (x : String) (hx : x ∈ B) :
    ∃ z u, List.lookup x pre = some z ∧ (Term.name x).substMany m = u ∧ evalVal σ f u = some (.int z) := by
  obtain ⟨z, u, hp, hm, hv⟩ := (hA x).2 hx
  exact ⟨z, u, hp, by simp only [Term.substMany, hm], hv⟩

theorem cert_index_agree {g₁ g₂ : RelFrame σ} {a : Bool} {t t' i i' : Term}
    (hi : evalVal σ g₁ i = evalVal σ g₂ i') (ht : readAt σ g₁ a t = readAt σ g₂ a t') :
    readAt σ g₁ a (.index t i) = readAt σ g₂ a (.index t' i') := by
  cases hz : (evalVal σ g₂ i').bind Val.asInt with
  | none =>
    have hz' : (evalVal σ g₁ i).bind Val.asInt = none := by rw [hi]; exact hz
    rw [rel_readAt_index_none σ g₁ hz', rel_readAt_index_none σ g₂ hz]
  | some z =>
    have hz' : (evalVal σ g₁ i).bind Val.asInt = some z := by rw [hi]; exact hz
    rw [rel_readAt_index_some σ g₁ hz', rel_readAt_index_some σ g₂ hz, ht]

mutual
/-- A term whose type reads no bound variable has the type of the term with
the written values in their place. -/
theorem cert_subst_ty (hA : CertAgree σ f B pre m) :
    ∀ (t : Term), CertTyOk B t → typeOf σ (certFrame f pre).tyOf t = typeOf σ f.tyOf (t.substMany m)
  | .lit _ _ _, _ => rfl
  | .flt _ _, _ => rfl
  | .name x, h => by
    have hx : x ∉ B := h
    rw [cert_name_subst hA x hx]
    exact cert_tyOf_out ((hA x).1 hx).1
  | .entry t, h => by
    have ih := cert_subst_ty hA t h
    show typeOf σ (certFrame f pre).tyOf (.entry t) = typeOf σ f.tyOf (.entry (t.substMany m))
    simp only [typeOf, ih]
  | .field t fl, h => by
    have ih := cert_subst_ty hA t h
    show typeOf σ (certFrame f pre).tyOf (.field t fl) = typeOf σ f.tyOf (.field (t.substMany m) fl)
    simp only [typeOf, ih]
  | .payload t vr fl, h => by
    have ih := cert_subst_ty hA t h
    show typeOf σ (certFrame f pre).tyOf (.payload t vr fl) =
      typeOf σ f.tyOf (.payload (t.substMany m) vr fl)
    simp only [typeOf, ih]
  | .deref t, h => by
    have ih := cert_subst_ty hA t h
    show typeOf σ (certFrame f pre).tyOf (.deref t) = typeOf σ f.tyOf (.deref (t.substMany m))
    simp only [typeOf, ih]
  | .index t i, h => by
    have ih := cert_subst_ty hA t h
    show typeOf σ (certFrame f pre).tyOf (.index t i) =
      typeOf σ f.tyOf (.index (t.substMany m) (i.substMany m))
    simp only [typeOf, ih]
  | .measure t k, h => by
    have ih := cert_subst_ty hA t h
    show typeOf σ (certFrame f pre).tyOf (.measure t k) = typeOf σ f.tyOf (.measure (t.substMany m) k)
    simp only [typeOf, ih]
  | .row r tys args, h => by
    have hs := cert_subst_tys hA args h
    show typeOf σ (certFrame f pre).tyOf (.row r tys args) =
      typeOf σ f.tyOf (.row r tys (Terms.substMany m args))
    simp only [typeOf, hs]
  | .add x y, h => by
    have ih := cert_subst_ty hA x h
    show typeOf σ (certFrame f pre).tyOf (.add x y) = typeOf σ f.tyOf (.add (x.substMany m) (y.substMany m))
    simp only [typeOf, ih]
  | .sub x y, h => by
    have ih := cert_subst_ty hA x h
    show typeOf σ (certFrame f pre).tyOf (.sub x y) = typeOf σ f.tyOf (.sub (x.substMany m) (y.substMany m))
    simp only [typeOf, ih]
  | .mul x y, h => by
    have ih := cert_subst_ty hA x h
    show typeOf σ (certFrame f pre).tyOf (.mul x y) = typeOf σ f.tyOf (.mul (x.substMany m) (y.substMany m))
    simp only [typeOf, ih]

/-- The same for a row's operands. -/
theorem cert_subst_tys (hA : CertAgree σ f B pre m) :
    ∀ (ts : Terms), CertTysOk B ts →
      typesOf σ (certFrame f pre).tyOf ts = typesOf σ f.tyOf (Terms.substMany m ts)
  | .nil, _ => rfl
  | .cons t r, h => by
    have h' : CertTyOk B t ∧ CertTysOk B r := h
    show typesOf σ (certFrame f pre).tyOf (.cons t r) =
      typesOf σ f.tyOf (.cons (t.substMany m) (Terms.substMany m r))
    simp only [typesOf, cert_subst_ty hA t h'.1, cert_subst_tys hA r h'.2]
end

mutual
/-- REL-3's substitution for a clause's bound variables: in the frame with
them bound, a term has the value, and a read the read so far, of the term
with the written values in their place. -/
theorem cert_subst_term (hA : CertAgree σ f B pre m) :
    ∀ (t : Term), CertSubstOk B t →
      evalVal σ (certFrame f pre) t = evalVal σ f (t.substMany m) ∧
      (¬ t.isBoundIn B → ∀ a, readAt σ (certFrame f pre) a t = readAt σ f a (t.substMany m))
  | .lit b s z, _ => ⟨rfl, fun _ a => by
      show readAt σ (certFrame f pre) a (.lit b s z) = readAt σ f a (.lit b s z)
      rw [rel_readAt_lit, rel_readAt_lit]⟩
  | .flt b p, _ => ⟨rfl, fun _ a => by
      show readAt σ (certFrame f pre) a (.flt b p) = readAt σ f a (.flt b p)
      rw [rel_readAt_flt, rel_readAt_flt]⟩
  | .name x, _ => by
    refine ⟨?_, fun hb a => ?_⟩
    · by_cases hx : x ∈ B
      · obtain ⟨z, u, hp, hs, hv⟩ := cert_name_subst_in hA x hx
        rw [hs, hv]
        exact cert_evalVal_name_in hp
      · rw [cert_name_subst hA x hx]
        exact cert_evalVal_name_out ((hA x).1 hx).1
    · have hx : x ∉ B := hb
      rw [cert_name_subst hA x hx]
      exact cert_readAt_name_out a ((hA x).1 hx).1
  | .entry _, h => (h : False).elim
  | .field t fl, h => by
    have h' : CertSubstOk B t ∧ ¬ t.isBoundIn B := h
    have ih := (cert_subst_term hA t h'.1).2 h'.2
    have hr : ∀ a, readAt σ (certFrame f pre) a (.field t fl) =
        readAt σ f a (.field (t.substMany m) fl) := by
      intro a
      rw [rel_readAt_field, rel_readAt_field, ih a]
    refine ⟨?_, fun _ a => hr a⟩
    show evalVal σ (certFrame f pre) (.field t fl) = evalVal σ f (.field (t.substMany m) fl)
    rw [rel_evalVal_field, rel_evalVal_field, hr false]
  | .payload t vr fl, h => by
    have h' : CertSubstOk B t ∧ ¬ t.isBoundIn B := h
    have ih := (cert_subst_term hA t h'.1).2 h'.2
    have hr : ∀ a, readAt σ (certFrame f pre) a (.payload t vr fl) =
        readAt σ f a (.payload (t.substMany m) vr fl) := by
      intro a
      rw [rel_readAt_payload, rel_readAt_payload, ih a]
    refine ⟨?_, fun _ a => hr a⟩
    show evalVal σ (certFrame f pre) (.payload t vr fl) = evalVal σ f (.payload (t.substMany m) vr fl)
    rw [rel_evalVal_payload, rel_evalVal_payload, hr false]
  | .deref t, h => by
    have h' : CertSubstOk B t ∧ ¬ t.isBoundIn B := h
    have ih := (cert_subst_term hA t h'.1).2 h'.2
    have hr : ∀ a, readAt σ (certFrame f pre) a (.deref t) = readAt σ f a (.deref (t.substMany m)) := by
      intro a
      rw [rel_readAt_deref, rel_readAt_deref, ih a, cert_stepDeref]
    refine ⟨?_, fun _ a => hr a⟩
    show evalVal σ (certFrame f pre) (.deref t) = evalVal σ f (.deref (t.substMany m))
    rw [rel_evalVal_deref, rel_evalVal_deref, hr false]
  | .index t i, h => by
    have h' : CertSubstOk B t ∧ ¬ t.isBoundIn B ∧ CertSubstOk B i := h
    have ih := (cert_subst_term hA t h'.1).2 h'.2.1
    have hi := (cert_subst_term hA i h'.2.2).1
    have hr : ∀ a, readAt σ (certFrame f pre) a (.index t i) =
        readAt σ f a (.index (t.substMany m) (i.substMany m)) :=
      fun a => cert_index_agree hi (ih a)
    refine ⟨?_, fun _ a => hr a⟩
    show evalVal σ (certFrame f pre) (.index t i) = evalVal σ f (.index (t.substMany m) (i.substMany m))
    rw [rel_evalVal_index, rel_evalVal_index, hr false]
  | .measure t k, h => by
    have h' : CertSubstOk B t ∧ ¬ t.isBoundIn B := h
    have ih := (cert_subst_term hA t h'.1).2 h'.2
    refine ⟨?_, fun _ a => ?_⟩
    · show evalVal σ (certFrame f pre) (.measure t k) = evalVal σ f (.measure (t.substMany m) k)
      rw [rel_evalVal_measure, rel_evalVal_measure, ih false]
    · show readAt σ (certFrame f pre) a (.measure t k) = readAt σ f a (.measure (t.substMany m) k)
      rw [rel_readAt_measure, rel_readAt_measure]
  | .row r tys args, h => by
    have h' : CertSubstsOk B args ∧ CertTysOk B args := h
    have hs := cert_subst_terms hA args h'.1
    have ht := cert_subst_tys hA args h'.2
    refine ⟨?_, fun _ a => ?_⟩
    · show evalVal σ (certFrame f pre) (.row r tys args) = evalVal σ f (.row r tys (Terms.substMany m args))
      simp only [evalVal, hs, ht]
    · show readAt σ (certFrame f pre) a (.row r tys args) = readAt σ f a (.row r tys (Terms.substMany m args))
      rw [rel_readAt_row, rel_readAt_row]
  | .add x y, h => by
    have h' : CertSubstOk B x ∧ CertSubstOk B y := h
    have hx := (cert_subst_term hA x h'.1).1
    have hy := (cert_subst_term hA y h'.2).1
    refine ⟨?_, fun _ a => ?_⟩
    · show evalVal σ (certFrame f pre) (.add x y) = evalVal σ f (.add (x.substMany m) (y.substMany m))
      simp only [evalVal, hx, hy]
    · show readAt σ (certFrame f pre) a (.add x y) = readAt σ f a (.add (x.substMany m) (y.substMany m))
      rw [rel_readAt_add, rel_readAt_add]
  | .sub x y, h => by
    have h' : CertSubstOk B x ∧ CertSubstOk B y := h
    have hx := (cert_subst_term hA x h'.1).1
    have hy := (cert_subst_term hA y h'.2).1
    refine ⟨?_, fun _ a => ?_⟩
    · show evalVal σ (certFrame f pre) (.sub x y) = evalVal σ f (.sub (x.substMany m) (y.substMany m))
      simp only [evalVal, hx, hy]
    · show readAt σ (certFrame f pre) a (.sub x y) = readAt σ f a (.sub (x.substMany m) (y.substMany m))
      rw [rel_readAt_sub, rel_readAt_sub]
  | .mul x y, h => by
    have h' : CertSubstOk B x ∧ CertSubstOk B y := h
    have hx := (cert_subst_term hA x h'.1).1
    have hy := (cert_subst_term hA y h'.2).1
    refine ⟨?_, fun _ a => ?_⟩
    · show evalVal σ (certFrame f pre) (.mul x y) = evalVal σ f (.mul (x.substMany m) (y.substMany m))
      simp only [evalVal, hx, hy]
    · show readAt σ (certFrame f pre) a (.mul x y) = readAt σ f a (.mul (x.substMany m) (y.substMany m))
      rw [rel_readAt_mul, rel_readAt_mul]

/-- The same for a row's operands. -/
theorem cert_subst_terms (hA : CertAgree σ f B pre m) :
    ∀ (ts : Terms), CertSubstsOk B ts →
      evalVals σ (certFrame f pre) ts = evalVals σ f (Terms.substMany m ts)
  | .nil, _ => rfl
  | .cons t r, h => by
    have h' : CertSubstOk B t ∧ CertSubstsOk B r := h
    have ht := (cert_subst_term hA t h'.1).1
    have hr := cert_subst_terms hA r h'.2
    show evalVals σ (certFrame f pre) (.cons t r) = evalVals σ f (.cons (t.substMany m) (Terms.substMany m r))
    simp only [evalVals, ht, hr]
end

/-- A relation has, in the frame with the bound variables bound, the truth
value of the relation with the written values in their place. -/
theorem cert_subst_rel (hA : CertAgree σ f B pre m) :
    ∀ (r : Rel), CertRelOk B r → evalRel σ (certFrame f pre) r = evalRel σ f (r.substMany m)
  | .truth1 k a, h => by
    have ih := cert_subst_rel hA a h
    cases k with
    | bnot => simp only [Rel.substMany, evalRel, ih]
    | _ => rfl
  | .truth2 k a b, h => by
    have h' : CertRelOk B a ∧ CertRelOk B b := h
    have iha := cert_subst_rel hA a h'.1
    have ihb := cert_subst_rel hA b h'.2
    cases k with
    | bnot => rfl
    | _ => simp only [Rel.substMany, evalRel, iha, ihb]
  | .cmp op a b, h => by
    have h' : CertSubstOk B a ∧ CertSubstOk B b := h
    have ha := (cert_subst_term hA a h'.1).1
    have hb := (cert_subst_term hA b h'.2).1
    simp only [Rel.substMany, evalRel, ha, hb]
  | .defined q a b, h => by
    have h' : CertSubstOk B a ∧ CertSubstOk B b ∧ CertTyOk B a ∧ CertTyOk B b := h
    have ha := (cert_subst_term hA a h'.1).1
    have hb := (cert_subst_term hA b h'.2.1).1
    have ht := cert_subst_ty hA a h'.2.2.1
    have htb := cert_subst_ty hA b h'.2.2.2
    simp only [Rel.substMany, evalRel, evalQuery, evalVals, typesOf, ha, hb, ht, htb]
  | .isV t neg v, h => by
    have h' : CertSubstOk B t ∧ ¬ t.isBoundIn B := h
    obtain ⟨hv, hread⟩ := cert_subst_term hA t h'.1
    have hr := hread h'.2 false
    simp only [Rel.substMany, evalRel]
    cases t with
    | row q tys args =>
      have hty := cert_subst_ty hA (.row q tys args) h'.1.2
      have ho : variantOperand σ (certFrame f pre) (.row q tys args) =
          variantOperand σ f ((Term.row q tys args).substMany m) := variantOperand_congr rfl hty hv hr
      rw [ho]
    | name x =>
      have hn := cert_name_subst hA x h'.2
      rw [hn] at hr ⊢
      rw [variantOperand_read hr rfl rfl]
    | _ => rw [variantOperand_read hr rfl rfl]
  | .paired _ _, h => (h : False).elim
  | .unchanged _, h => (h : False).elim
  | .bare t, h => by
    cases t with
    | row q tys args =>
      have h' : CertSubstsOk B args ∧ CertTysOk B args := h
      have hs := cert_subst_terms hA args h'.1
      have ht := cert_subst_tys hA args h'.2
      simp only [Rel.substMany, Term.substMany, evalRel, evalQuery, hs, ht]
    | _ => exact (h : False).elim

/-! ### The reads a range fact's instance owes -/

/-- The written values in the form formation gives them. -/
def certNormMap (m : List (String × Term)) : List (String × Term) :=
  m.map fun p => (p.1, p.2.normAt false)

theorem cert_lookup_norm (x : String) :
    ∀ (m : List (String × Term)), List.lookup x (certNormMap m) = (List.lookup x m).map (·.normAt false)
  | [] => rfl
  | (y, u) :: m => by
    cases hxy : x == y with
    | true =>
      simp only [certNormMap, List.map_cons, List.lookup, hxy]
      try rfl
    | false =>
      simp only [certNormMap, List.map_cons, List.lookup, hxy]
      exact cert_lookup_norm x m

theorem cert_agree_norm (hA : CertAgree σ f B pre m) : CertAgree σ f B pre (certNormMap m) := by
  intro x
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨h1, h2⟩ := (hA x).1 hx
    refine ⟨h1, ?_⟩
    rw [cert_lookup_norm, h2]
    try rfl
  · obtain ⟨z, u, h1, h2, h3⟩ := (hA x).2 hx
    refine ⟨z, u.normAt false, h1, ?_, rel_evalVal_norm f u _ h3⟩
    rw [cert_lookup_norm, h2]
    try rfl

mutual
theorem cert_norm_self : ∀ (t : Term), CertSubstOk B t → t.normAt false = t
  | .lit _ _ _, _ => rfl
  | .flt _ _, _ => rfl
  | .name _, _ => rfl
  | .entry _, h => (h : False).elim
  | .field t fl, h => by
    have h' : CertSubstOk B t ∧ ¬ t.isBoundIn B := h
    show Term.field (t.normAt false) fl = .field t fl
    rw [cert_norm_self t h'.1]
  | .payload t vr fl, h => by
    have h' : CertSubstOk B t ∧ ¬ t.isBoundIn B := h
    show Term.payload (t.normAt false) vr fl = .payload t vr fl
    rw [cert_norm_self t h'.1]
  | .deref t, h => by
    have h' : CertSubstOk B t ∧ ¬ t.isBoundIn B := h
    show Term.deref (t.normAt false) = .deref t
    rw [cert_norm_self t h'.1]
  | .index t i, h => by
    have h' : CertSubstOk B t ∧ ¬ t.isBoundIn B ∧ CertSubstOk B i := h
    show Term.index (t.normAt false) (i.normAt false) = .index t i
    rw [cert_norm_self t h'.1, cert_norm_self i h'.2.2]
  | .measure t k, h => by
    have h' : CertSubstOk B t ∧ ¬ t.isBoundIn B := h
    show Term.measure (t.normAt false) k = .measure t k
    rw [cert_norm_self t h'.1]
  | .row r tys args, h => by
    have h' : CertSubstsOk B args ∧ CertTysOk B args := h
    show Term.row r tys (Terms.normAt args) = .row r tys args
    rw [cert_norms_self args h'.1]
  | .add x y, h => by
    have h' : CertSubstOk B x ∧ CertSubstOk B y := h
    show Term.add (x.normAt false) (y.normAt false) = .add x y
    rw [cert_norm_self x h'.1, cert_norm_self y h'.2]
  | .sub x y, h => by
    have h' : CertSubstOk B x ∧ CertSubstOk B y := h
    show Term.sub (x.normAt false) (y.normAt false) = .sub x y
    rw [cert_norm_self x h'.1, cert_norm_self y h'.2]
  | .mul x y, h => by
    have h' : CertSubstOk B x ∧ CertSubstOk B y := h
    show Term.mul (x.normAt false) (y.normAt false) = .mul x y
    rw [cert_norm_self x h'.1, cert_norm_self y h'.2]

theorem cert_norms_self : ∀ (ts : Terms), CertSubstsOk B ts → Terms.normAt ts = ts
  | .nil, _ => rfl
  | .cons t r, h => by
    have h' : CertSubstOk B t ∧ CertSubstsOk B r := h
    show Terms.cons (t.normAt false) (Terms.normAt r) = .cons t r
    rw [cert_norm_self t h'.1, cert_norms_self r h'.2]
end

mutual
/-- A substituted term in the form formation gives it is the term with the
written values in that form in their place. -/
theorem cert_norm_subst (m : List (String × Term)) :
    ∀ (t : Term), CertSubstOk B t → (t.substMany m).normAt false = t.substMany (certNormMap m)
  | .lit _ _ _, _ => rfl
  | .flt _ _, _ => rfl
  | .name x, _ => by
    have hl := cert_lookup_norm x m
    cases hx : List.lookup x m with
    | none =>
      have hx' : List.lookup x (certNormMap m) = none := by
        rw [hl, hx]
        try rfl
      have e1 : (Term.name x).substMany m = .name x := by simp only [Term.substMany, hx]
      have e2 : (Term.name x).substMany (certNormMap m) = .name x := by simp only [Term.substMany, hx']
      rw [e1, e2]
      try rfl
    | some u =>
      have hx' : List.lookup x (certNormMap m) = some (u.normAt false) := by
        rw [hl, hx]
        try rfl
      have e1 : (Term.name x).substMany m = u := by simp only [Term.substMany, hx]
      have e2 : (Term.name x).substMany (certNormMap m) = u.normAt false := by
        simp only [Term.substMany, hx']
      rw [e1, e2]
  | .entry _, h => (h : False).elim
  | .field t fl, h => by
    have h' : CertSubstOk B t ∧ ¬ t.isBoundIn B := h
    show Term.field ((t.substMany m).normAt false) fl = .field (t.substMany (certNormMap m)) fl
    rw [cert_norm_subst m t h'.1]
  | .payload t vr fl, h => by
    have h' : CertSubstOk B t ∧ ¬ t.isBoundIn B := h
    show Term.payload ((t.substMany m).normAt false) vr fl = .payload (t.substMany (certNormMap m)) vr fl
    rw [cert_norm_subst m t h'.1]
  | .deref t, h => by
    have h' : CertSubstOk B t ∧ ¬ t.isBoundIn B := h
    show Term.deref ((t.substMany m).normAt false) = .deref (t.substMany (certNormMap m))
    rw [cert_norm_subst m t h'.1]
  | .index t i, h => by
    have h' : CertSubstOk B t ∧ ¬ t.isBoundIn B ∧ CertSubstOk B i := h
    show Term.index ((t.substMany m).normAt false) ((i.substMany m).normAt false) =
      .index (t.substMany (certNormMap m)) (i.substMany (certNormMap m))
    rw [cert_norm_subst m t h'.1, cert_norm_subst m i h'.2.2]
  | .measure t k, h => by
    have h' : CertSubstOk B t ∧ ¬ t.isBoundIn B := h
    show Term.measure ((t.substMany m).normAt false) k = .measure (t.substMany (certNormMap m)) k
    rw [cert_norm_subst m t h'.1]
  | .row r tys args, h => by
    have h' : CertSubstsOk B args ∧ CertTysOk B args := h
    show Term.row r tys (Terms.normAt (Terms.substMany m args)) =
      .row r tys (Terms.substMany (certNormMap m) args)
    rw [cert_norms_subst m args h'.1]
  | .add x y, h => by
    have h' : CertSubstOk B x ∧ CertSubstOk B y := h
    show Term.add ((x.substMany m).normAt false) ((y.substMany m).normAt false) =
      .add (x.substMany (certNormMap m)) (y.substMany (certNormMap m))
    rw [cert_norm_subst m x h'.1, cert_norm_subst m y h'.2]
  | .sub x y, h => by
    have h' : CertSubstOk B x ∧ CertSubstOk B y := h
    show Term.sub ((x.substMany m).normAt false) ((y.substMany m).normAt false) =
      .sub (x.substMany (certNormMap m)) (y.substMany (certNormMap m))
    rw [cert_norm_subst m x h'.1, cert_norm_subst m y h'.2]
  | .mul x y, h => by
    have h' : CertSubstOk B x ∧ CertSubstOk B y := h
    show Term.mul ((x.substMany m).normAt false) ((y.substMany m).normAt false) =
      .mul (x.substMany (certNormMap m)) (y.substMany (certNormMap m))
    rw [cert_norm_subst m x h'.1, cert_norm_subst m y h'.2]

theorem cert_norms_subst (m : List (String × Term)) :
    ∀ (ts : Terms), CertSubstsOk B ts → Terms.normAt (Terms.substMany m ts) = Terms.substMany (certNormMap m) ts
  | .nil, _ => rfl
  | .cons t r, h => by
    have h' : CertSubstOk B t ∧ CertSubstsOk B r := h
    show Terms.cons ((t.substMany m).normAt false) (Terms.normAt (Terms.substMany m r)) =
      .cons (t.substMany (certNormMap m)) (Terms.substMany (certNormMap m) r)
    rw [cert_norm_subst m t h'.1, cert_norms_subst m r h'.2]
end

mutual
/-- Each read a term forms is a term an instance substitutes into, and, with
a step, has its substituted form among the substituted term's reads. -/
theorem cert_reads_subst (m' : List (String × Term)) :
    ∀ (t : Term), CertSubstOk B t → ∀ w ∈ t.formedReads,
      CertSubstOk B w ∧ (w.hasStep = true → w.substMany m' ∈ (t.substMany m').formedReads)
  | .lit _ _ _, _, w, hw => by simp [Term.formedReads] at hw
  | .flt _ _, _, w, hw => by simp [Term.formedReads] at hw
  | .name x, _, w, hw => by
    have hw' : w = .name x := by simpa [Term.formedReads] using hw
    subst hw'
    exact ⟨trivial, fun hs => by simp [Term.hasStep] at hs⟩
  | .entry _, h, _, _ => (h : False).elim
  | .field t fl, h, w, hw => by
    have h' : CertSubstOk B t ∧ ¬ t.isBoundIn B := h
    have hw' : w ∈ t.formedReads ++ [.field t fl] := hw
    rcases List.mem_append.1 hw' with hw | hw
    · obtain ⟨ok, hs⟩ := cert_reads_subst m' t h'.1 w hw
      refine ⟨ok, fun hst => ?_⟩
      show w.substMany m' ∈ (t.substMany m').formedReads ++ [.field (t.substMany m') fl]
      exact List.mem_append.2 (Or.inl (hs hst))
    · have he : w = .field t fl := List.mem_singleton.1 hw
      subst he
      refine ⟨h, fun _ => ?_⟩
      show Term.field (t.substMany m') fl ∈ (t.substMany m').formedReads ++ [.field (t.substMany m') fl]
      exact List.mem_append.2 (Or.inr (List.mem_singleton.2 rfl))
  | .payload t vr fl, h, w, hw => by
    have h' : CertSubstOk B t ∧ ¬ t.isBoundIn B := h
    have hw' : w ∈ t.formedReads ++ [.payload t vr fl] := hw
    rcases List.mem_append.1 hw' with hw | hw
    · obtain ⟨ok, hs⟩ := cert_reads_subst m' t h'.1 w hw
      refine ⟨ok, fun hst => ?_⟩
      show w.substMany m' ∈ (t.substMany m').formedReads ++ [.payload (t.substMany m') vr fl]
      exact List.mem_append.2 (Or.inl (hs hst))
    · have he : w = .payload t vr fl := List.mem_singleton.1 hw
      subst he
      refine ⟨h, fun _ => ?_⟩
      show Term.payload (t.substMany m') vr fl ∈
        (t.substMany m').formedReads ++ [.payload (t.substMany m') vr fl]
      exact List.mem_append.2 (Or.inr (List.mem_singleton.2 rfl))
  | .deref t, h, w, hw => by
    have h' : CertSubstOk B t ∧ ¬ t.isBoundIn B := h
    have hw' : w ∈ t.formedReads ++ [.deref t] := hw
    rcases List.mem_append.1 hw' with hw | hw
    · obtain ⟨ok, hs⟩ := cert_reads_subst m' t h'.1 w hw
      refine ⟨ok, fun hst => ?_⟩
      show w.substMany m' ∈ (t.substMany m').formedReads ++ [.deref (t.substMany m')]
      exact List.mem_append.2 (Or.inl (hs hst))
    · have he : w = .deref t := List.mem_singleton.1 hw
      subst he
      refine ⟨h, fun _ => ?_⟩
      show Term.deref (t.substMany m') ∈ (t.substMany m').formedReads ++ [.deref (t.substMany m')]
      exact List.mem_append.2 (Or.inr (List.mem_singleton.2 rfl))
  | .index t i, h, w, hw => by
    have h' : CertSubstOk B t ∧ ¬ t.isBoundIn B ∧ CertSubstOk B i := h
    have hw' : w ∈ t.formedReads ++ i.formedReads ++ [.index t i] := hw
    rcases List.mem_append.1 hw' with hw | hw
    · rcases List.mem_append.1 hw with hw | hw
      · obtain ⟨ok, hs⟩ := cert_reads_subst m' t h'.1 w hw
        refine ⟨ok, fun hst => ?_⟩
        show w.substMany m' ∈ (t.substMany m').formedReads ++ (i.substMany m').formedReads ++
          [.index (t.substMany m') (i.substMany m')]
        exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (hs hst))))
      · obtain ⟨ok, hs⟩ := cert_reads_subst m' i h'.2.2 w hw
        refine ⟨ok, fun hst => ?_⟩
        show w.substMany m' ∈ (t.substMany m').formedReads ++ (i.substMany m').formedReads ++
          [.index (t.substMany m') (i.substMany m')]
        exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr (hs hst))))
    · have he : w = .index t i := List.mem_singleton.1 hw
      subst he
      refine ⟨h, fun _ => ?_⟩
      show Term.index (t.substMany m') (i.substMany m') ∈ (t.substMany m').formedReads ++
        (i.substMany m').formedReads ++ [.index (t.substMany m') (i.substMany m')]
      exact List.mem_append.2 (Or.inr (List.mem_singleton.2 rfl))
  | .measure t k, h, w, hw => by
    have h' : CertSubstOk B t ∧ ¬ t.isBoundIn B := h
    have hw' : w ∈ t.formedReads ++ [.measure t k] := hw
    rcases List.mem_append.1 hw' with hw | hw
    · obtain ⟨ok, hs⟩ := cert_reads_subst m' t h'.1 w hw
      refine ⟨ok, fun hst => ?_⟩
      show w.substMany m' ∈ (t.substMany m').formedReads ++ [.measure (t.substMany m') k]
      exact List.mem_append.2 (Or.inl (hs hst))
    · have he : w = .measure t k := List.mem_singleton.1 hw
      subst he
      refine ⟨h, fun _ => ?_⟩
      show Term.measure (t.substMany m') k ∈ (t.substMany m').formedReads ++ [.measure (t.substMany m') k]
      exact List.mem_append.2 (Or.inr (List.mem_singleton.2 rfl))
  | .row r tys args, h, w, hw => cert_reads_substs m' args h.1 w hw
  | .add x y, h, w, hw => by
    have h' : CertSubstOk B x ∧ CertSubstOk B y := h
    have hw' : w ∈ x.formedReads ++ y.formedReads := hw
    rcases List.mem_append.1 hw' with hw | hw
    · obtain ⟨ok, hs⟩ := cert_reads_subst m' x h'.1 w hw
      exact ⟨ok, fun hst => List.mem_append.2 (Or.inl (hs hst))⟩
    · obtain ⟨ok, hs⟩ := cert_reads_subst m' y h'.2 w hw
      exact ⟨ok, fun hst => List.mem_append.2 (Or.inr (hs hst))⟩
  | .sub x y, h, w, hw => by
    have h' : CertSubstOk B x ∧ CertSubstOk B y := h
    have hw' : w ∈ x.formedReads ++ y.formedReads := hw
    rcases List.mem_append.1 hw' with hw | hw
    · obtain ⟨ok, hs⟩ := cert_reads_subst m' x h'.1 w hw
      exact ⟨ok, fun hst => List.mem_append.2 (Or.inl (hs hst))⟩
    · obtain ⟨ok, hs⟩ := cert_reads_subst m' y h'.2 w hw
      exact ⟨ok, fun hst => List.mem_append.2 (Or.inr (hs hst))⟩
  | .mul x y, h, w, hw => by
    have h' : CertSubstOk B x ∧ CertSubstOk B y := h
    have hw' : w ∈ x.formedReads ++ y.formedReads := hw
    rcases List.mem_append.1 hw' with hw | hw
    · obtain ⟨ok, hs⟩ := cert_reads_subst m' x h'.1 w hw
      exact ⟨ok, fun hst => List.mem_append.2 (Or.inl (hs hst))⟩
    · obtain ⟨ok, hs⟩ := cert_reads_subst m' y h'.2 w hw
      exact ⟨ok, fun hst => List.mem_append.2 (Or.inr (hs hst))⟩

theorem cert_reads_substs (m' : List (String × Term)) :
    ∀ (ts : Terms), CertSubstsOk B ts → ∀ w ∈ Terms.formedReads ts,
      CertSubstOk B w ∧ (w.hasStep = true → w.substMany m' ∈ Terms.formedReads (Terms.substMany m' ts))
  | .nil, _, w, hw => by simp [Terms.formedReads] at hw
  | .cons t r, h, w, hw => by
    have h' : CertSubstOk B t ∧ CertSubstsOk B r := h
    have hw' : w ∈ t.formedReads ++ Terms.formedReads r := hw
    rcases List.mem_append.1 hw' with hw | hw
    · obtain ⟨ok, hs⟩ := cert_reads_subst m' t h'.1 w hw
      exact ⟨ok, fun hst => List.mem_append.2 (Or.inl (hs hst))⟩
    · obtain ⟨ok, hs⟩ := cert_reads_substs m' r h'.2 w hw
      exact ⟨ok, fun hst => List.mem_append.2 (Or.inr (hs hst))⟩
end

theorem cert_definedIn_read {t : Term} (g : RelFrame σ) (h1 : t.hasStep = true)
    (h2 : t.endsInMeasure = false) : t.definedIn σ g = (readAt σ g false t).isSome := by
  simp [Term.definedIn, h1, h2]

theorem cert_definedIn_measure {t : Term} (g : RelFrame σ) (h1 : t.hasStep = true)
    (h2 : t.endsInMeasure = true) : t.definedIn σ g = (evalVal σ g t).isSome := by
  simp [Term.definedIn, h1, h2]

/-- A read with a step defined at the written values is defined in the frame
with the bound variables bound. -/
theorem cert_defined_step (hA : CertAgree σ f B pre m) {w : Term} (hok : CertSubstOk B w)
    (hst : w.hasStep = true) (hd : (w.substMany m).definedIn σ f = true) :
    w.definedIn σ (certFrame f pre) = true := by
  cases w with
  | lit _ _ _ => simp [Term.hasStep] at hst
  | flt _ _ => simp [Term.hasStep] at hst
  | name _ => simp [Term.hasStep] at hst
  | entry _ => exact (hok : False).elim
  | row _ _ _ => simp [Term.hasStep] at hst
  | add _ _ => simp [Term.hasStep] at hst
  | sub _ _ => simp [Term.hasStep] at hst
  | mul _ _ => simp [Term.hasStep] at hst
  | field t fl =>
    have hr := (cert_subst_term hA (.field t fl) hok).2 (fun hb => hb) false
    change Term.definedIn σ f (.field (t.substMany m) fl) = true at hd
    rw [cert_definedIn_read (t := .field (t.substMany m) fl) f rfl rfl] at hd
    rw [cert_definedIn_read (t := .field t fl) (certFrame f pre) rfl rfl, hr]
    exact hd
  | payload t vr fl =>
    have hr := (cert_subst_term hA (.payload t vr fl) hok).2 (fun hb => hb) false
    change Term.definedIn σ f (.payload (t.substMany m) vr fl) = true at hd
    rw [cert_definedIn_read (t := .payload (t.substMany m) vr fl) f rfl rfl] at hd
    rw [cert_definedIn_read (t := .payload t vr fl) (certFrame f pre) rfl rfl, hr]
    exact hd
  | deref t =>
    have hr := (cert_subst_term hA (.deref t) hok).2 (fun hb => hb) false
    change Term.definedIn σ f (.deref (t.substMany m)) = true at hd
    rw [cert_definedIn_read (t := .deref (t.substMany m)) f rfl rfl] at hd
    rw [cert_definedIn_read (t := .deref t) (certFrame f pre) rfl rfl, hr]
    exact hd
  | index t i =>
    have hr := (cert_subst_term hA (.index t i) hok).2 (fun hb => hb) false
    change Term.definedIn σ f (.index (t.substMany m) (i.substMany m)) = true at hd
    rw [cert_definedIn_read (t := .index (t.substMany m) (i.substMany m)) f rfl rfl] at hd
    rw [cert_definedIn_read (t := .index t i) (certFrame f pre) rfl rfl, hr]
    exact hd
  | measure t k =>
    have hv := (cert_subst_term hA (.measure t k) hok).1
    change Term.definedIn σ f (.measure (t.substMany m) k) = true at hd
    rw [cert_definedIn_measure (t := .measure (t.substMany m) k) f rfl rfl] at hd
    rw [cert_definedIn_measure (t := .measure t k) (certFrame f pre) rfl rfl, hv]
    exact hd

/-- Each read a term forms is defined in the frame with the bound variables
bound wherever each read its instance forms is defined at the written values. -/
theorem cert_defined_term (hA : CertAgree σ f B pre m) {t : Term} (hok : CertSubstOk B t)
    (hd : ∀ w ∈ (t.substMany m).reads, w.definedIn σ f = true) :
    ∀ w ∈ t.reads, w.definedIn σ (certFrame f pre) = true := by
  intro w hw
  have hw' : w ∈ t.formedReads := by
    have e : t.reads = t.formedReads := by
      show (t.normAt false).formedReads = t.formedReads
      rw [cert_norm_self t hok]
    rw [e] at hw
    exact hw
  obtain ⟨wok, hs⟩ := cert_reads_subst (certNormMap m) t hok w hw'
  cases hst : w.hasStep with
  | false => simp [Term.definedIn, hst]
  | true =>
    have hmem := hs hst
    have e2 : (t.substMany m).reads = (t.substMany (certNormMap m)).formedReads := by
      show ((t.substMany m).normAt false).formedReads = _
      rw [cert_norm_subst m t hok]
    rw [← e2] at hmem
    exact cert_defined_step (cert_agree_norm hA) wok hst (hd _ hmem)

theorem cert_defined_rel (hA : CertAgree σ f B pre m) :
    ∀ (r : Rel), CertRelOk B r → (∀ w ∈ (r.substMany m).reads, w.definedIn σ f = true) →
      ∀ w ∈ r.reads, w.definedIn σ (certFrame f pre) = true
  | .truth1 _ a, h, hd => cert_defined_rel hA a h hd
  | .truth2 _ a b, h, hd => by
    have h' : CertRelOk B a ∧ CertRelOk B b := h
    intro w hw
    have hw' : w ∈ a.reads ++ b.reads := hw
    rcases List.mem_append.1 hw' with hw | hw
    · exact cert_defined_rel hA a h'.1 (fun w hw => hd w (List.mem_append.2 (Or.inl hw))) w hw
    · exact cert_defined_rel hA b h'.2 (fun w hw => hd w (List.mem_append.2 (Or.inr hw))) w hw
  | .cmp _ a b, h, hd => by
    have h' : CertSubstOk B a ∧ CertSubstOk B b := h
    intro w hw
    have hw' : w ∈ a.reads ++ b.reads := hw
    rcases List.mem_append.1 hw' with hw | hw
    · exact cert_defined_term hA h'.1 (fun w hw => hd w (List.mem_append.2 (Or.inl hw))) w hw
    · exact cert_defined_term hA h'.2 (fun w hw => hd w (List.mem_append.2 (Or.inr hw))) w hw
  | .defined _ a b, h, hd => by
    have h' : CertSubstOk B a ∧ CertSubstOk B b ∧ CertTyOk B a ∧ CertTyOk B b := h
    intro w hw
    have hw' : w ∈ a.reads ++ b.reads := hw
    rcases List.mem_append.1 hw' with hw | hw
    · exact cert_defined_term hA h'.1 (fun w hw => hd w (List.mem_append.2 (Or.inl hw))) w hw
    · exact cert_defined_term hA h'.2.1 (fun w hw => hd w (List.mem_append.2 (Or.inr hw))) w hw
  | .isV t _ _, h, hd => by
    have h' : CertSubstOk B t ∧ ¬ t.isBoundIn B := h
    exact cert_defined_term hA h'.1 hd
  | .paired _ _, h, _ => (h : False).elim
  | .unchanged _, h, _ => (h : False).elim
  | .bare t, h, hd => by
    cases t with
    | row q tys args => exact cert_defined_term (t := .row q tys args) hA h hd
    | _ => exact (h : False).elim

end Subst

/-! ### What formation admits at a lexical place -/

section Formed

variable {σ : RelSetting} {ctx : PlaceCtx σ} {k : PlaceKind} {B : List String}

theorem cert_bound_ty {x : String} (hx : x ∈ B) :
    typeOf σ (ctx.rootTy k B) (.name x) = some (σ.int 64 true) := by
  have hc : B.contains x = true := cert_contains_iff.mpr hx
  show ctx.rootTy k B x = some (σ.int 64 true)
  unfold PlaceCtx.rootTy
  rw [ite_eq_left hc]

theorem cert_entry_fails (hk : k ≠ .postcondition) (t : Term) : termFailure σ ctx k B (.entry t) ≠ none := by
  intro h
  have hne : (k != PlaceKind.postcondition) = true := by
    first
    | exact bne_iff_ne.mpr hk
    | simp [hk]
  simp only [termFailure] at h
  split at h
  · cases h
  · rename_i hc
    exact hc hne

mutual
/-- A formed term's type reads no bound variable, or the term is a bound
variable or an affine expression over one, of the bound variable's type. -/
theorem cert_formed_ty (hk : k ≠ .postcondition) (hP : σ.IntsHaveNoParts) :
    ∀ (t : Term), termFailure σ ctx k B t = none →
      CertTyOk B t ∨ (t.boundAffine B = true ∧ typeOf σ (ctx.rootTy k B) t = some (σ.int 64 true))
  | .lit _ _ _, _ => Or.inl trivial
  | .flt _ _, _ => Or.inl trivial
  | .name x, _ => by
    by_cases hx : x ∈ B
    · exact Or.inr ⟨cert_contains_iff.mpr hx, cert_bound_ty hx⟩
    · exact Or.inl hx
  | .entry t, h => absurd h (cert_entry_fails hk t)
  | .field t fl, h => by
    obtain ⟨hF, -, -, -, -, -⟩ := hP 64 true
    simp only [termFailure] at h
    cases ht : termFailure σ ctx k B t with
    | some e => simp [ht, Option.orElse] at h
    | none =>
      rcases cert_formed_ty hk hP t ht with hty | ⟨_, hty⟩
      · exact Or.inl hty
      · cases hr : readRootFailure ctx k B t with
        | some e => simp [ht, hr, Option.orElse] at h
        | none => simp [ht, hr, Option.orElse, hty, hF] at h
  | .payload t vr fl, h => by
    obtain ⟨-, hPF, -, -, -, -⟩ := hP 64 true
    simp only [termFailure] at h
    cases ht : termFailure σ ctx k B t with
    | some e => simp [ht, Option.orElse] at h
    | none =>
      rcases cert_formed_ty hk hP t ht with hty | ⟨_, hty⟩
      · exact Or.inl hty
      · cases hr : readRootFailure ctx k B t with
        | some e => simp [ht, hr, Option.orElse] at h
        | none => simp [ht, hr, Option.orElse, hty, hPF] at h
  | .deref t, h => by
    obtain ⟨-, -, -, hR, -, -⟩ := hP 64 true
    simp only [termFailure] at h
    cases ht : termFailure σ ctx k B t with
    | some e => simp [ht, Option.orElse] at h
    | none =>
      rcases cert_formed_ty hk hP t ht with hty | ⟨_, hty⟩
      · exact Or.inl hty
      · cases hr : readRootFailure ctx k B t with
        | some e => simp [ht, hr, Option.orElse] at h
        | none => simp [ht, hr, Option.orElse, hty, hR] at h
  | .index t i, h => by
    obtain ⟨-, -, -, -, hE, -⟩ := hP 64 true
    simp only [termFailure] at h
    cases ht : termFailure σ ctx k B t with
    | some e => simp [ht, Option.orElse] at h
    | none =>
      rcases cert_formed_ty hk hP t ht with hty | ⟨_, hty⟩
      · exact Or.inl hty
      · cases hi : termFailure σ ctx k B i with
        | some e =>
          cases hr : readRootFailure ctx k B t <;> simp [ht, hi, hr, Option.orElse] at h
        | none =>
          cases hr : readRootFailure ctx k B t with
          | some e => simp [ht, hi, hr, Option.orElse] at h
          | none => simp [ht, hi, hr, Option.orElse, hty, hE] at h
  | .measure t mm, h => by
    obtain ⟨-, -, -, -, -, hM⟩ := hP 64 true
    simp only [termFailure] at h
    cases ht : termFailure σ ctx k B t with
    | some e => simp [ht, Option.orElse] at h
    | none =>
      rcases cert_formed_ty hk hP t ht with hty | ⟨_, hty⟩
      · exact Or.inl hty
      · cases hr : readRootFailure ctx k B t with
        | some e => simp [ht, hr, Option.orElse] at h
        | none => simp [ht, hr, Option.orElse, hty, hM] at h
  | .row r tys args, h => by
    simp only [termFailure] at h
    cases hs : termsFailure σ ctx k B args with
    | some e => simp [hs] at h
    | none =>
      rcases cert_formed_tys hk hP args hs with hty | ⟨a, ha, hab⟩
      · exact Or.inl hty
      · have hany : args.toList.any (Term.boundAffine B) = true := List.any_eq_true.2 ⟨a, ha, hab⟩
        cases hq : σ.rowQuery r <;> simp [hs, hq, hany, rowFailure] at h
  | .add x y, h => by
    simp only [termFailure] at h
    cases hx : termFailure σ ctx k B x with
    | some e => simp [hx, affineFailure] at h
    | none =>
      rcases cert_formed_ty hk hP x hx with hty | ⟨h1, h2⟩
      · exact Or.inl hty
      · refine Or.inr ⟨?_, h2⟩
        show (x.boundAffine B || y.boundAffine B) = true
        simp [h1]
  | .sub x y, h => by
    simp only [termFailure] at h
    cases hx : termFailure σ ctx k B x with
    | some e => simp [hx, affineFailure] at h
    | none =>
      rcases cert_formed_ty hk hP x hx with hty | ⟨h1, h2⟩
      · exact Or.inl hty
      · refine Or.inr ⟨?_, h2⟩
        show (x.boundAffine B || y.boundAffine B) = true
        simp [h1]
  | .mul x y, h => by
    simp only [termFailure] at h
    cases hx : termFailure σ ctx k B x with
    | some e => simp [hx, affineFailure] at h
    | none =>
      rcases cert_formed_ty hk hP x hx with hty | ⟨h1, h2⟩
      · exact Or.inl hty
      · refine Or.inr ⟨?_, h2⟩
        show (x.boundAffine B || y.boundAffine B) = true
        simp [h1]

theorem cert_formed_tys (hk : k ≠ .postcondition) (hP : σ.IntsHaveNoParts) :
    ∀ (ts : Terms), termsFailure σ ctx k B ts = none →
      CertTysOk B ts ∨ ∃ a ∈ ts.toList, a.boundAffine B = true
  | .nil, _ => Or.inl trivial
  | .cons t r, h => by
    simp only [termsFailure] at h
    cases ht : termFailure σ ctx k B t with
    | some e => simp [ht] at h
    | none =>
      simp only [ht] at h
      rcases cert_formed_ty hk hP t ht with h1 | ⟨h1, _⟩
      · rcases cert_formed_tys hk hP r h with h2 | ⟨a, ha, hab⟩
        · exact Or.inl (And.intro h1 h2)
        · exact Or.inr ⟨a, List.mem_cons.2 (Or.inr ha), hab⟩
      · exact Or.inr ⟨t, List.mem_cons.2 (Or.inl rfl), h1⟩
end

mutual
/-- A term formed at a place other than a postcondition, in a setting whose
integer types have no parts, is one an instance substitutes into. -/
theorem cert_formed_subst (hk : k ≠ .postcondition) (hP : σ.IntsHaveNoParts) :
    ∀ (t : Term), termFailure σ ctx k B t = none → CertSubstOk B t
  | .lit _ _ _, _ => trivial
  | .flt _ _, _ => trivial
  | .name _, _ => trivial
  | .entry t, h => absurd h (cert_entry_fails hk t)
  | .field t fl, h => by
    obtain ⟨hF, -, -, -, -, -⟩ := hP 64 true
    simp only [termFailure] at h
    cases ht : termFailure σ ctx k B t with
    | some e => simp [ht, Option.orElse] at h
    | none =>
      refine And.intro (cert_formed_subst hk hP t ht) ?_
      intro hb
      cases t with
      | name x =>
        have hx : x ∈ B := hb
        cases hr : readRootFailure ctx k B (.name x) with
        | some e => simp [ht, hr, Option.orElse] at h
        | none => simp [ht, hr, Option.orElse, cert_bound_ty hx, hF] at h
      | _ => exact hb
  | .payload t vr fl, h => by
    obtain ⟨-, hPF, -, -, -, -⟩ := hP 64 true
    simp only [termFailure] at h
    cases ht : termFailure σ ctx k B t with
    | some e => simp [ht, Option.orElse] at h
    | none =>
      refine And.intro (cert_formed_subst hk hP t ht) ?_
      intro hb
      cases t with
      | name x =>
        have hx : x ∈ B := hb
        cases hr : readRootFailure ctx k B (.name x) with
        | some e => simp [ht, hr, Option.orElse] at h
        | none => simp [ht, hr, Option.orElse, cert_bound_ty hx, hPF] at h
      | _ => exact hb
  | .deref t, h => by
    obtain ⟨-, -, -, hR, -, -⟩ := hP 64 true
    simp only [termFailure] at h
    cases ht : termFailure σ ctx k B t with
    | some e => simp [ht, Option.orElse] at h
    | none =>
      refine And.intro (cert_formed_subst hk hP t ht) ?_
      intro hb
      cases t with
      | name x =>
        have hx : x ∈ B := hb
        cases hr : readRootFailure ctx k B (.name x) with
        | some e => simp [ht, hr, Option.orElse] at h
        | none => simp [ht, hr, Option.orElse, cert_bound_ty hx, hR] at h
      | _ => exact hb
  | .index t i, h => by
    obtain ⟨-, -, -, -, hE, -⟩ := hP 64 true
    simp only [termFailure] at h
    cases ht : termFailure σ ctx k B t with
    | some e => simp [ht, Option.orElse] at h
    | none =>
      cases hi : termFailure σ ctx k B i with
      | some e =>
        cases hr : readRootFailure ctx k B t <;> simp [ht, hi, hr, Option.orElse] at h
      | none =>
        refine And.intro (cert_formed_subst hk hP t ht) (And.intro ?_ (cert_formed_subst hk hP i hi))
        intro hb
        cases t with
        | name x =>
          have hx : x ∈ B := hb
          cases hr : readRootFailure ctx k B (.name x) with
          | some e => simp [ht, hi, hr, Option.orElse] at h
          | none => simp [ht, hi, hr, Option.orElse, cert_bound_ty hx, hE] at h
        | _ => exact hb
  | .measure t mm, h => by
    obtain ⟨-, -, -, -, -, hM⟩ := hP 64 true
    simp only [termFailure] at h
    cases ht : termFailure σ ctx k B t with
    | some e => simp [ht, Option.orElse] at h
    | none =>
      refine And.intro (cert_formed_subst hk hP t ht) ?_
      intro hb
      cases t with
      | name x =>
        have hx : x ∈ B := hb
        cases hr : readRootFailure ctx k B (.name x) with
        | some e => simp [ht, hr, Option.orElse] at h
        | none => simp [ht, hr, Option.orElse, cert_bound_ty hx, hM] at h
      | _ => exact hb
  | .row r tys args, h => by
    simp only [termFailure] at h
    cases hs : termsFailure σ ctx k B args with
    | some e => simp [hs] at h
    | none =>
      refine ⟨cert_formed_substs hk hP args hs, ?_⟩
      rcases cert_formed_tys hk hP args hs with hty | ⟨a, ha, hab⟩
      · exact hty
      · have hany : args.toList.any (Term.boundAffine B) = true := List.any_eq_true.2 ⟨a, ha, hab⟩
        cases hq : σ.rowQuery r <;> simp [hs, hq, hany, rowFailure] at h
  | .add x y, h => by
    simp only [termFailure] at h
    cases hx : termFailure σ ctx k B x with
    | some e => simp [hx, affineFailure] at h
    | none =>
      cases hy : termFailure σ ctx k B y with
      | some e => simp [hx, hy, affineFailure] at h
      | none => exact And.intro (cert_formed_subst hk hP x hx) (cert_formed_subst hk hP y hy)
  | .sub x y, h => by
    simp only [termFailure] at h
    cases hx : termFailure σ ctx k B x with
    | some e => simp [hx, affineFailure] at h
    | none =>
      cases hy : termFailure σ ctx k B y with
      | some e => simp [hx, hy, affineFailure] at h
      | none => exact And.intro (cert_formed_subst hk hP x hx) (cert_formed_subst hk hP y hy)
  | .mul x y, h => by
    simp only [termFailure] at h
    cases hx : termFailure σ ctx k B x with
    | some e => simp [hx, affineFailure] at h
    | none =>
      cases hy : termFailure σ ctx k B y with
      | some e => simp [hx, hy, affineFailure] at h
      | none => exact And.intro (cert_formed_subst hk hP x hx) (cert_formed_subst hk hP y hy)

theorem cert_formed_substs (hk : k ≠ .postcondition) (hP : σ.IntsHaveNoParts) :
    ∀ (ts : Terms), termsFailure σ ctx k B ts = none → CertSubstsOk B ts
  | .nil, _ => trivial
  | .cons t r, h => by
    simp only [termsFailure] at h
    cases ht : termFailure σ ctx k B t with
    | some e => simp [ht] at h
    | none =>
      simp only [ht] at h
      exact And.intro (cert_formed_subst hk hP t ht) (cert_formed_substs hk hP r h)
end

/-- A relation formed at a place other than a postcondition, in a setting
whose integer types have no parts, is one an instance substitutes into. -/
theorem cert_formed_rel (hk : k ≠ .postcondition) (hP : σ.IntsHaveNoParts) :
    ∀ (r : Rel), relFailure σ ctx k B r = none → CertRelOk B r
  | .truth1 t a, h => by
    simp only [relFailure] at h
    split at h
    · cases h
    · exact cert_formed_rel hk hP a h
  | .truth2 t a b, h => by
    simp only [relFailure] at h
    split at h
    · cases h
    · cases ha : relFailure σ ctx k B a with
      | some e => simp [ha] at h
      | none =>
        simp only [ha] at h
        exact And.intro (cert_formed_rel hk hP a ha) (cert_formed_rel hk hP b h)
  | .cmp op a b, h => by
    simp only [relFailure] at h
    cases ha : termFailure σ ctx k B a with
    | some e => simp [ha] at h
    | none =>
      cases hb : termFailure σ ctx k B b with
      | some e => simp [ha, hb] at h
      | none => exact And.intro (cert_formed_subst hk hP a ha) (cert_formed_subst hk hP b hb)
  | .defined q a b, h => by
    simp only [relFailure] at h
    split at h
    · cases h
    · cases ha : termFailure σ ctx k B a with
      | some e => simp [ha] at h
      | none =>
        cases hb : termFailure σ ctx k B b with
        | some e => simp [ha, hb] at h
        | none =>
          cases hab : a.boundAffine B with
          | true => simp [ha, hb, hab] at h
          | false =>
            cases hbb : b.boundAffine B with
            | true => simp [ha, hb, hab, hbb] at h
            | false =>
              have tya : CertTyOk B a := by
                rcases cert_formed_ty hk hP a ha with hty | ⟨h1, _⟩
                · exact hty
                · rw [hab] at h1
                  cases h1
              have tyb : CertTyOk B b := by
                rcases cert_formed_ty hk hP b hb with hty | ⟨h1, _⟩
                · exact hty
                · rw [hbb] at h1
                  cases h1
              exact ⟨cert_formed_subst hk hP a ha, cert_formed_subst hk hP b hb, tya, tyb⟩
  | .isV t neg v, h => by
    obtain ⟨-, -, hV, -, -, -⟩ := hP 64 true
    simp only [relFailure] at h
    cases ht : termFailure σ ctx k B t with
    | some e => simp [ht] at h
    | none =>
      refine And.intro (cert_formed_subst hk hP t ht) ?_
      intro hb
      cases t with
      | name x =>
        have hx : x ∈ B := hb
        simp [ht, cert_bound_ty hx, hV] at h
      | _ => exact hb
  | .paired _ _, h => by simp [relFailure] at h
  | .unchanged t, h => by
    have hne : (k != PlaceKind.postcondition) = true := by
      first
      | exact bne_iff_ne.mpr hk
      | simp [hk]
    simp only [relFailure] at h
    split at h
    · cases h
    · rename_i hc
      exact absurd hne hc
  | .bare t, h => by
    cases t with
    | row q tys args =>
      simp only [relFailure] at h
      split at h
      · cases hs : termsFailure σ ctx k B args with
        | some e => simp [hs] at h
        | none =>
          refine ⟨cert_formed_substs hk hP args hs, ?_⟩
          rcases cert_formed_tys hk hP args hs with hty | ⟨a, ha, hab⟩
          · exact hty
          · have hany : args.toList.any (Term.boundAffine B) = true := List.any_eq_true.2 ⟨a, ha, hab⟩
            simp [hs, hany, rowFailure] at h
      · cases h
    | _ => simp [relFailure] at h

end Formed

/-! ### The ranges of an instance -/

section Ranges

variable {σ : RelSetting} {f : RelFrame σ}

theorem cert_cmp_left {op : Cmp} {a b : Term} {y : Int} (h : evalRel σ f (.cmp op a b) = some true)
    (hb : evalVal σ f b = some (.int y)) : ∃ x, evalVal σ f a = some (.int x) ∧ op.eval x y = true := by
  cases ha : evalVal σ f a with
  | none => simp [evalRel, ha, hb] at h
  | some w =>
    cases w with
    | int x =>
      simp only [evalRel, ha, hb, Option.some.injEq] at h
      exact ⟨x, rfl, h⟩
    | other w => simp [evalRel, ha, hb] at h

theorem cert_cmp_right {op : Cmp} {a b : Term} {x : Int} (h : evalRel σ f (.cmp op a b) = some true)
    (ha : evalVal σ f a = some (.int x)) : ∃ y, evalVal σ f b = some (.int y) ∧ op.eval x y = true := by
  cases hb : evalVal σ f b with
  | none => simp [evalRel, ha, hb] at h
  | some w =>
    cases w with
    | int y =>
      simp only [evalRel, ha, hb, Option.some.injEq] at h
      exact ⟨y, rfl, h⟩
    | other w => simp [evalRel, ha, hb] at h

theorem cert_agree_nil : CertAgree σ f [] [] [] := by
  intro x
  exact ⟨fun _ => ⟨rfl, rfl⟩, fun hx => absurd hx (List.not_mem_nil)⟩

theorem cert_agree_members {B B' : List String} {pre : List (String × Int)} {m : List (String × Term)}
    (hA : CertAgree σ f B pre m) (hB : ∀ x, x ∈ B ↔ x ∈ B') : CertAgree σ f B' pre m := by
  intro x
  exact ⟨fun hx => (hA x).1 (fun h => hx ((hB x).1 h)), fun hx => (hA x).2 ((hB x).2 hx)⟩

theorem cert_agree_cons {B : List String} {pre : List (String × Int)} {m : List (String × Term)}
    (hA : CertAgree σ f B pre m) {x : String} {v : Term} {z : Int} (hx : x ∉ B)
    (hv : evalVal σ f v = some (.int z)) :
    CertAgree σ f (x :: B) ((x, z) :: pre) (m ++ [(x, v)]) := by
  intro y
  by_cases hyx : y = x
  · subst hyx
    have hm : List.lookup y m = none := ((hA y).1 hx).2
    have e1 : List.lookup y ((y, z) :: pre) = some z := by simp [List.lookup]
    have e2 : List.lookup y (m ++ [(y, v)]) = some v := by
      rw [cert_lookup_append_none hm]
      simp [List.lookup]
    exact ⟨fun h => absurd (List.mem_cons.2 (Or.inl rfl)) h, fun _ => ⟨z, v, e1, e2, hv⟩⟩
  · have e1 : List.lookup y ((x, z) :: pre) = List.lookup y pre := by
      rw [List.lookup_cons]
      cases hb : y == x
      · rfl
      · exact absurd (beq_iff_eq.1 hb) hyx
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · have hyB : y ∉ B := fun h => hy (List.mem_cons.2 (Or.inr h))
      obtain ⟨h1, h2⟩ := (hA y).1 hyB
      refine ⟨by rw [e1, h1], ?_⟩
      rw [cert_lookup_append_none h2, List.lookup_cons]
      cases hb : y == x
      · rfl
      · exact absurd (beq_iff_eq.1 hb) hyx
    · have hyB : y ∈ B := by
        rcases List.mem_cons.1 hy with h | h
        · exact absurd h hyx
        · exact h
      obtain ⟨z', u, h1, h2, h3⟩ := (hA y).2 hyB
      exact ⟨z', u, by rw [e1, h1], cert_lookup_append_some h2, h3⟩

/-- The descent through a range clause's binders: where the instance's range
guards hold at the written values, those values lie in the ranges the clause
reads with the bound variables before each bound, so the clause's
conclusions hold in the frame with every bound variable bound to its value. -/
theorem cert_descend {ctx : PlaceCtx σ} {k : PlaceKind} (hk : k ≠ .postcondition)
    (hP : σ.IntsHaveNoParts) (c : RangeClause) :
    ∀ (bs : List Binder) (vs : List Term) (B : List String) (pre : List (String × Int))
      (m : List (String × Term)),
      bs.length = vs.length →
      rangesFailure σ ctx k B bs = none →
      (bs.map (·.var)).Nodup → (∀ x ∈ bs.map (·.var), x ∉ B) →
      (∀ v ∈ vs, ∃ z, evalInt σ f v = some z) →
      CertAgree σ f B pre m →
      holdsFrom σ c (certFrame f pre) bs →
      (∀ g ∈ rangeGuards m bs vs, evalRel σ f g = some true) →
      ∃ pre', CertAgree σ f (bs.map (·.var) ++ B) pre' (m ++ (bs.map (·.var)).zip vs) ∧
        holdsFrom σ c (certFrame f pre') []
  | [], vs, B, pre, m, _, _, _, _, _, hA, hh, _ => by
    refine ⟨pre, ?_, hh⟩
    first
    | simpa using hA
    | (simp only [List.map_nil, List.nil_append, List.zip_nil_left, List.append_nil]; exact hA)
  | _ :: _, [], _, _, _, hlen, _, _, _, _, _, _, _ => by simp at hlen
  | b :: bs, v :: vs, B, pre, m, hlen, hr, hnd, hdis, hvs, hA, hh, hg => by
    obtain ⟨hlo, hhi, hrest⟩ := rangesFailure_cons hr
    have hnd' := List.nodup_cons.1 hnd
    have hbB : b.var ∉ B := hdis b.var (List.mem_cons.2 (Or.inl rfl))
    obtain ⟨zv, hzv⟩ := hvs v (List.mem_cons.2 (Or.inl rfl))
    have hvv : evalVal σ f v = some (.int zv) := evalVal_of_evalInt hzv
    have g1 : evalRel σ f (.cmp .le (b.lo.substMany m) v) = some true :=
      hg _ (List.mem_cons.2 (Or.inl rfl))
    have g2 : evalRel σ f (.cmp .lt v (b.hi.substMany m)) = some true :=
      hg _ (List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inl rfl))))
    have grest : ∀ g ∈ rangeGuards (m ++ [(b.var, v)]) bs vs, evalRel σ f g = some true :=
      fun g hg' => hg g (List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inr hg'))))
    obtain ⟨lo, hlo', hle⟩ := cert_cmp_left g1 hvv
    obtain ⟨hi, hhi', hlt⟩ := cert_cmp_right g2 hvv
    have hloS := (cert_subst_term hA b.lo (cert_formed_subst hk hP b.lo hlo)).1
    have hhiS := (cert_subst_term hA b.hi (cert_formed_subst hk hP b.hi hhi)).1
    have hl1 : evalInt σ (certFrame f pre) b.lo = some lo :=
      cert_evalInt_of_val (by rw [hloS]; exact hlo')
    have hh1 : evalInt σ (certFrame f pre) b.hi = some hi :=
      cert_evalInt_of_val (by rw [hhiS]; exact hhi')
    obtain ⟨lo0, hi0, hl0, hh0, hall⟩ := hh
    rw [hl1] at hl0
    rw [hh1] at hh0
    cases hl0
    cases hh0
    have hz : holdsFrom σ c ((certFrame f pre).bind b.var zv) bs :=
      hall zv (by simpa [Cmp.eval] using hle) (by simpa [Cmp.eval] using hlt)
    have hz' : holdsFrom σ c (certFrame f ((b.var, zv) :: pre)) bs := hz
    have hA' : CertAgree σ f (b.var :: B) ((b.var, zv) :: pre) (m ++ [(b.var, v)]) :=
      cert_agree_cons hA hbB hvv
    have hdis' : ∀ x ∈ bs.map (·.var), x ∉ b.var :: B := by
      intro x hx hxB
      rcases List.mem_cons.1 hxB with rfl | hxB
      · exact hnd'.1 hx
      · exact hdis x (List.mem_cons.2 (Or.inr hx)) hxB
    obtain ⟨pre', hA'', hfin⟩ := cert_descend hk hP c bs vs (b.var :: B) ((b.var, zv) :: pre)
      (m ++ [(b.var, v)]) (by simpa using hlen) hrest hnd'.2 hdis'
      (fun u hu => hvs u (List.mem_cons.2 (Or.inr hu))) hA' hz' grest
    refine ⟨pre', ?_, hfin⟩
    have em : m ++ [(b.var, v)] ++ (bs.map (·.var)).zip vs = m ++ ((b :: bs).map (·.var)).zip (v :: vs) := by
      simp [List.append_assoc]
    rw [em] at hA''
    refine cert_agree_members hA'' (fun x => ?_)
    simp only [List.mem_append, List.mem_cons, List.map_cons]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · rintro ((h | h) | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

end Ranges

theorem formedRangeInstanceSound : FormedRangeInstanceSound := by
  intro σ f ctx k c vals hk' hform hP hnd hlen hvals hholds
  obtain ⟨hranges, hrels⟩ := rangeFailure_none hform
  have hok : ∀ x ∈ c.guards ++ c.concl, CertRelOk (c.binders.map (·.var) ++ []) x :=
    fun x hx => cert_formed_rel hk' hP x (hrels x hx)
  intro r' hr' hdef hguards
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
  have hg1 : ∀ g ∈ rangeGuards [] c.binders vals, evalRel σ f g = some true :=
    fun g hg => hguards g (List.mem_append.2 (Or.inl hg))
  obtain ⟨pre', hA, hfin⟩ := cert_descend hk' hP c c.binders vals [] [] [] hlen.symm hranges hnd
    (fun _ _ h => by cases h) hvals cert_agree_nil hholds hg1
  have hconc := hfin r hr
  have hr_ok := hok r (List.mem_append.2 (Or.inr hr))
  have hD : ∀ t ∈ c.guards.flatMap Rel.reads ++ r.reads, t.definedIn σ (certFrame f pre') = true := by
    intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨gd, hgd, ht⟩ := List.mem_flatMap.1 ht
      exact cert_defined_rel hA gd (hok gd (List.mem_append.2 (Or.inl hgd)))
        (fun w hw => hdef w (List.mem_append.2 (Or.inl (List.mem_flatMap.2
          ⟨gd.substMany _, List.mem_append.2 (Or.inr (List.mem_map.2 ⟨gd, hgd, rfl⟩)), hw⟩)))) t ht
    · exact cert_defined_rel hA r hr_ok (fun w hw => hdef w (List.mem_append.2 (Or.inr hw))) t ht
  have hG : ∀ gd ∈ c.guards, evalRel σ (certFrame f pre') gd = some true := by
    intro gd hgd
    rw [cert_subst_rel hA gd (hok gd (List.mem_append.2 (Or.inl hgd)))]
    exact hguards _ (List.mem_append.2 (Or.inr (List.mem_map.2 ⟨gd, hgd, rfl⟩)))
  have hres : evalRel σ (certFrame f pre') r = some true := hconc hD hG
  rw [cert_subst_rel hA r hr_ok] at hres
  exact hres

theorem namedInstanceSound : NamedInstanceSound := by
  intro σ f ctx k c vals hk
  exact formedRangeInstanceSound σ f ctx k c vals (by rcases hk with rfl | rfl <;> intro h <;> cases h)

end Kernel
