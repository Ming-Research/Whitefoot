import Whitefoot.OpProof.FactsExact

/-!
# A row's facts at operands of one value [OP-17]

Where every operand's interval is one value, the operands are those values, so
the row's integer result is its value at them (`ScalarRow.singleFacts`). The
proof reads no row: it holds of any row whose value does not read the NaN rule.
-/

namespace Kernel

theorem FactCtx.itv_of_constInt? {c : FactCtx} {i : Nat} {z : Int} (h : c.constInt? i = some z) :
    c.itv i = ⟨z, z⟩ := by
  unfold FactCtx.constInt? at h
  split at h
  · rename_i lo hi he
    split at h
    · rename_i eq
      have same : lo = hi := beq_iff_eq.mp eq
      have low : lo = z := Option.some.inj h
      subst same
      subst low
      simp [FactCtx.itv, he]
    · cases h
  · cases h

private theorem int_release {inv : Inventory} (b : Nat) (s : Bool) :
    (rowOf inv (.int b s)).release ≠ .handle := by
  unfold rowOf
  split <;> simp_all [Rows.i8, Rows.i16, Rows.i32, Rows.i64]

/-- Operands of the operand types, within the step's intervals, are the values
`singlesFrom` gives. -/
theorem singlesFrom_eq {inv : Inventory} {c : FactCtx} (tys : List Ty) :
    ∀ (i : Nat) (vs ws : List Owned), c.singlesFrom i tys = some ws → tys.length = vs.length →
      (∀ p ∈ tys.zip vs, HasType inv p.1 p.2) →
      (∀ (j b : Nat) (s : Bool) (z : Int), vs[j]? = some (.int b s z) → (c.itv (i + j)).mem z = true) →
      ws = vs := by
  induction tys with
  | nil =>
    intro i vs ws h len _ _
    cases vs with
    | nil => exact (Option.some.inj h).symm
    | cons => cases len
  | cons ty tys ih =>
    intro i vs ws h len typed within
    cases vs with
    | nil => cases len
    | cons v vs =>
      cases ty with
      | int b s =>
        simp only [FactCtx.singlesFrom] at h
        split at h
        · rename_i z us hz hu
          have here : HasType inv (.int b s) v := typed (.int b s, v) (by simp)
          have rest : us = vs := by
            apply ih (i + 1) vs us hu (Nat.succ.inj len)
            · intro p hp
              exact typed p (by simp only [List.zip_cons_cons, List.mem_cons]; exact .inr hp)
            · intro j b' s' z' hj
              have hm := within (j + 1) b' s' z' (by simpa using hj)
              rwa [show i + (j + 1) = i + 1 + j by omega] at hm
          cases here with
          | int _ _ x _ =>
            have hm := within 0 b s x (by simp)
            rw [Nat.add_zero, FactCtx.itv_of_constInt? hz] at hm
            obtain ⟨le, ge⟩ := Itv.mem_iff.mp hm
            have eq : x = z := Int.le_antisymm ge le
            rw [← Option.some.inj h, rest, eq]
          | handle _ _ hr => exact absurd hr (int_release b s)
        · cases h
      | _ => simp [FactCtx.singlesFrom] at h

/-- A row whose value does not read the NaN rule has one value under all of
them. -/
theorem ScalarRow.eval_fixed {row : ScalarRow} (h : row.readsNanRule = false) (n m : NanRule) (o : Op)
    (targs : List Ty) (vs : List Owned) : row.eval n o targs vs = row.eval m o targs vs := by
  have value : ∀ d, row.valueAt n o d = row.valueAt m o d := by
    intro d
    unfold ScalarRow.readsNanRule at h
    unfold ScalarRow.valueAt
    split at h
    · rfl
    · cases h
  simp only [ScalarRow.eval, value]

variable {inv : Inventory} {n : NanRule} {lay : Layouts}

theorem valueFacts_hold {env : FactEnv} {w : Owned} (hr : envInt env "r" = (Val.ofOwned w).asInt) :
    ∀ f ∈ valueFacts w, f.Holds inv [] n lay env := by
  intro f hf
  unfold valueFacts at hf
  split at hf
  · split at hf
    · split at hf
      · rename_i hz
        exact itvFacts_holds (hr.trans rfl) hz (Int.le_refl _) (Int.le_refl _) f hf
      · cases hf
    · cases hf
  · cases hf

theorem resultFacts_hold (tys : List Ty) (vs : List Owned) (rt : Ty) (v : Owned) :
    ∀ f ∈ resultFacts v, f.Holds inv [] n lay (appEnv tys vs rt v) := by
  intro f hf
  unfold resultFacts at hf
  split at hf
  · rename_i z
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    apply FactsExact.onOk_holds (FactsExact.lookup_r tys vs rt _)
    intro w hw
    have eq : z = w := by simpa [okValue] using hw
    subst eq
    exact valueFacts_hold (envInt_cons_self "r" z _ _) g hg
  · exact valueFacts_hold (envInt_cons_self "r" v _ _) f hf

/-- The facts a row publishes at operands of one value hold of its value
there. -/
theorem singleFacts_sound (row : ScalarRow) {o : Op} {targs tys : List Ty} {rt : Ty} {c : FactCtx}
    {vs : List Owned} {v : Owned} (ht : c.tys = tys) (hg : c.targs = targs) (ha : c.Admits vs)
    (hv : OperandsTyped inv tys vs) (he : row.eval n o targs vs = some v) :
    ∀ f ∈ row.singleFacts o c, f.Holds inv [] n lay (appEnv tys vs rt v) := by
  intro f hf
  unfold ScalarRow.singleFacts at hf
  split at hf
  · cases hf
  rename_i fixed
  split at hf
  · rename_i ws hw
    rw [ht] at hw
    have eq : ws = vs := singlesFrom_eq tys 0 vs ws hw hv.1 hv.2 (by
      intro j b s z hj
      rw [Nat.zero_add]
      exact ha j b s z hj)
    rw [eq, hg, ScalarRow.eval_fixed (by simpa using fixed) .canonical n, he] at hf
    exact resultFacts_hold tys vs rt v f hf
  · cases hf

end Kernel
