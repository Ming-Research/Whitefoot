module

public import Whitefoot.StateAnswers
public import Whitefoot.ObligationProblem.DerivesProof
public import Whitefoot.StateProof.Bounds.Contents
public import Whitefoot.CertStatements

/-!
# Answers about the identities of loop heads: proofs (OWN-7, OP-4, parts L8 and L9)

A clause over a state's values that the one derivation derives holds under
every valuation by which the state covers an arrival (`localValuesSound`),
and makes the question it stands for hold where the question's symbols have
the integers of their values (`headAnswersAgree`).
-/

@[expose] public section


namespace Kernel.StateProof.Identities

variable {σ : StateSetting} {T : Type}

theorem symValue_isVal {heads : Nat → Option String} {b : Body T} {j : Nat} {st : State σ} {i : Sym} {x : String}
    (h : symValue heads b j st i = some x) : st.isVal x = true := by
  cases i with
  | «at» n =>
    simp only [symValue] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; assumption)
  | header l g root path e =>
    have h' : identityIn heads st (.header l g root path e) = some x := h
    simp only [identityIn] at h'
    repeat' split at h'
    all_goals first
      | (cases h'; done)
      | (cases h'; assumption)

theorem extentOf_isVal {st : State σ} (hw : st.WellFormed = true) {x y : String} (h : st.extentOf x = some y) :
    st.isVal y = true := by
  unfold State.extentOf at h
  dsimp only at h
  split at h
  · next n hf =>
    cases h
    have hm := List.mem_of_find?_eq_some hf
    have hk := List.find?_some hf
    cases hkind : n.kind with
    | ver _ => simp [hkind] at hk
    | val sv => exact isVal_of_node (wf_parts hw).1 hm hkind
  · obtain ⟨n, hf, rfl⟩ := Option.map_eq_some_iff.1 h
    have hm := List.mem_of_find?_eq_some hf
    have hk := List.find?_some hf
    cases hkind : n.kind with
    | ver _ => simp [hkind] at hk
    | val sv => exact isVal_of_node (wf_parts hw).1 hm hkind

theorem rangeLength_isVal {heads : Nat → Option String} {st : State σ} (hw : st.WellFormed = true) {p : RPlace T}
    {x : String} (h : rangeLength heads st p = some x) : st.isVal x = true := by
  unfold rangeLength at h
  split at h
  · split at h
    · split at h
      · cases h
      · split at h
        · split at h
          · exact extentOf_isVal hw h
          · cases h
        · cases h
    · cases h
  · cases h

/-- A value's name has, in the frame of the state's values, the integer the
valuation gives it. -/
theorem evalInt_value {st : State σ} (hw : st.WellFormed = true) {v : SValuation} {x : String}
    (hx : st.isVal x = true) {z : Int} (hz : contentIndex (evalAll σ v st) x = some z) (entry now : Store)
    (hist : σ.History) :
    evalInt σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now hist) (.name x) = some z := by
  obtain ⟨n, hn, rfl, sv, hk⟩ := isVal_mem hx
  cases hc : contentIn (evalAll σ v st) n.name with
  | none => simp [contentIndex, contentValue, hc] at hz
  | some held =>
    obtain ⟨en, hen, he⟩ := Bounds.frame_entry v hw entry now hist hn hk hc
    unfold evalInt
    rw [Bounds.evalVal_name rfl hen, he]
    cases held with
    | owned w => cases w <;> simp_all [contentIndex, contentValue, Val.ofOwned, Val.asInt]
    | ref _ _ => simp [contentIndex, contentValue, hc] at hz
    | range _ _ _ => simp [contentIndex, contentValue, hc] at hz

theorem cmpValues_some {op : Cmp} {a b : Option String} {s : Stated} (h : cmpValues op a b = some s) :
    ∃ x y, a = some x ∧ b = some y ∧ s = .rel (.cmp op (.name x) (.name y)) := by
  cases a with
  | none => cases h
  | some x =>
    cases b with
    | none => cases h
    | some y =>
      cases h
      exact ⟨x, y, rfl, rfl, rfl⟩

theorem headAnswersAgree : HeadAnswersAgree := by
  intro σ T _ tc heads b j st v entry now hist val act q s hw hq hsym hlen hs
  have two : ∀ (op : Cmp) (x y : Sym), q.compared.1 = [x, y] →
      cmpValues op (symValue heads b j st x) (symValue heads b j st y) = some s →
      ∃ m n : Nat, val x = m ∧ val y = n ∧ op.eval (Int.ofNat m) (Int.ofNat n) = true := by
    intro op x y hc h
    obtain ⟨x', y', hx, hy, rfl⟩ := cmpValues_some h
    obtain ⟨z, hz, h0, hv⟩ := hsym x (by rw [hc]; simp) x' hx
    obtain ⟨u, hu, h1, hv'⟩ := hsym y (by rw [hc]; simp) y' hy
    have h2 := (holds_cmp_ints (evalInt_value hw (symValue_isVal hx) hz entry now hist)
      (evalInt_value hw (symValue_isVal hy) hu entry now hist)).1 hs
    refine ⟨z.toNat, u.toNat, hv, hv', ?_⟩
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h1]
    exact h2
  have one : ∀ (op : Cmp) (x : Sym) (p : RPlace T), q.compared = ([x], some p) →
      cmpValues op (symValue heads b j st x) (rangeLength heads st p) = some s →
      ∃ m n : Nat, val x = m ∧ lenOf tc val now act p = some n ∧ op.eval (Int.ofNat m) (Int.ofNat n) = true := by
    intro op x p hc h
    obtain ⟨x', y', hx, hy, rfl⟩ := cmpValues_some h
    obtain ⟨z, hz, h0, hv⟩ := hsym x (by rw [hc]; simp) x' hx
    obtain ⟨u, hu, h1, hv'⟩ := hlen p (by rw [hc]) y' hy
    have h2 := (holds_cmp_ints (evalInt_value hw (symValue_isVal hx) hz entry now hist)
      (evalInt_value hw (rangeLength_isVal hw hy) hu entry now hist)).1 hs
    refine ⟨z.toNat, u.toNat, hv, hv', ?_⟩
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h1]
    exact h2
  cases q with
  | ne x y =>
    obtain ⟨m, n, h1, h2, h3⟩ := two _ x y rfl hq
    simp only [Cmp.eval, ne_eq, decide_eq_true_eq] at h3
    simp only [Query.holds, h1, h2, bne_iff_ne, ne_eq]
    intro h
    exact h3 (by rw [h])
  | lt x y =>
    obtain ⟨m, n, h1, h2, h3⟩ := two _ x y rfl hq
    simp only [Cmp.eval, decide_eq_true_eq] at h3
    simp only [Query.holds, h1, h2, decide_eq_true_eq]
    exact Int.ofNat_lt.1 h3
  | le x y =>
    obtain ⟨m, n, h1, h2, h3⟩ := two _ x y rfl hq
    simp only [Cmp.eval, decide_eq_true_eq] at h3
    simp only [Query.holds, h1, h2, decide_eq_true_eq]
    exact Int.ofNat_le.1 h3
  | ltLen i p =>
    obtain ⟨m, n, h1, h2, h3⟩ := one _ i p rfl hq
    simp only [Cmp.eval, decide_eq_true_eq] at h3
    simp only [Query.holds, h1, h2, decide_eq_true_eq]
    exact Int.ofNat_lt.1 h3
  | leLen i p =>
    obtain ⟨m, n, h1, h2, h3⟩ := one _ i p rfl hq
    simp only [Cmp.eval, decide_eq_true_eq] at h3
    simp only [Query.holds, h1, h2, decide_eq_true_eq]
    exact Int.ofNat_le.1 h3
  | _ => cases hq

/-- `LocalValuesSound` of a run whose arrivals' states are well formed and
whose stores hold the named constants. -/
theorem localValuesSound {C P : Type} [Code C P] [BEq P] [PointReading P] (laws : StateLaws σ) (r : ArrivalReading σ P) (c : C)
    (env : Env) (nodeOf : P → Option (Nat × Nat)) (stAt : Nat → Nat → Option (State σ))
    (heads : Nat → Nat → Option String) (prog : OwnProgram T) (pr : Nat → Nat → Query T → Bool)
    (formed : AtRunningArrivals r c env nodeOf stAt fun _ _ _ _ st _ => st.WellFormed = true)
    (constants : AtRunningArrivals r c env nodeOf stAt fun _ _ _ _ st a => ∀ v, CoversUnder σ st a v →
      ConstantsInStore σ.toRelSetting (frameOf σ st (evalAll σ v st) a.entry a.store a.history)) :
    LocalValuesSound r c env nodeOf stAt heads prog pr := by
  intro m s strand f run prior ex fn j st a ha b q goal _ _ _ _ hd v hv
  exact valueDerivationSound σ st [] [] [] [] goal v a.entry a.store a.history laws hd
    (formed m s strand f run prior ex fn j st a ha) hv.2.2.1 hv.2.2.2.2
    (constants m s strand f run prior ex fn j st a ha v hv) (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ h => by cases h) (fun _ h => by cases h)

end Kernel.StateProof.Identities
