module

public import Whitefoot.StateProof.Basics

/-!
# A run's stores hold the named constants as the setting folds them

The statements of part L8 that ask the derivation for a truth at an arrival
take that the arrival's two stores hold each named constant as the setting
folds it (`StoresFold`). The entry of a function gives it (`EntryArrival`),
and each act, call and step of another source keeps the constants, so every
arrival of a run has it (`storesFold_of_run`).
-/

@[expose] public section


namespace Kernel.StateProof

variable {σ : StateSetting}

/-- An act keeps the store at the function's entry and the named constants. -/
theorem act_keepsConstants {st : State σ} {v : SValuation} {a a' : ArrivalAt σ} {act : Act σ}
    (h : ActTaken σ st v a a' act) :
    a'.entry = a.entry ∧ ConstantsKept σ.toRelSetting a.store a'.store := by
  have same : a' = a → a'.entry = a.entry ∧ ConstantsKept σ.toRelSetting a.store a'.store := by
    rintro rfl
    exact ⟨rfl, fun _ _ _ _ => rfl⟩
  cases act with
  | write =>
    obtain ⟨_, _, _, _, _, _, hs, _⟩ := h
    exact ⟨hs.1, hs.2.2.2⟩
  | through =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hs, _⟩ := h
    exact ⟨hs.1, hs.2.2.2⟩
  | declare =>
    obtain ⟨_, _, _, he, _, _, hk, _⟩ := h
    exact ⟨he, hk⟩
  | atomic =>
    obtain ⟨_, _, _, he, _, _, _, hk, _⟩ := h
    exact ⟨he, hk⟩
  | branch => exact same h.2.2
  | leave =>
    obtain ⟨left, _⟩ := h
    rw [left]
    exact ⟨rfl, fun _ _ _ _ => rfl⟩
  | _ => exact same h.1

private theorem cut_constants {a b : ExchangeOrigin.Cut σ} {acts : List (Act σ)}
    (run : ActsTaken.At a acts b) {w : SValuation} (hw : b.admits w) :
    (∃ v, a.admits v) ∧ b.arrival.entry = a.arrival.entry ∧
      ConstantsKept σ.toRelSetting a.arrival.store b.arrival.store := by
  induction acts generalizing a with
  | nil =>
    cases run.empty
    exact ⟨⟨_, hw⟩, rfl, fun _ _ _ _ => rfl⟩
  | cons act acts ih =>
    obtain ⟨op, mid, _, step, tail⟩ := run.uncons
    obtain ⟨⟨u, hu⟩, he, hk⟩ := ih tail
    obtain ⟨v, _, hv, _, _, taken, _⟩ := step.from_one hu
    have one : mid.arrival.entry = a.arrival.entry ∧
        ConstantsKept σ.toRelSetting a.arrival.store mid.arrival.store := by
      cases op with
      | act action =>
        simp only [ExchangeOrigin.Instruction.taken] at taken
        exact act_keepsConstants taken
      | finish site =>
        simp only [ExchangeOrigin.Instruction.taken] at taken
        exact ⟨taken.kept.1, taken.kept.2.2.2⟩
    exact ⟨⟨v, hv⟩, he.trans one.1, fun x ty k hx => (one.2 x ty k hx).trans (hk x ty k hx)⟩

theorem edge_keepConstants {st : State σ} {acts : List (Act σ)} {a a' : ArrivalAt σ}
    {prior out : SValuation → Prop} (h : ActsTaken.Edge σ st acts a a' prior out) :
    ∀ {w : SValuation}, out w → (∃ v, prior v) ∧ a'.entry = a.entry ∧
      ConstantsKept σ.toRelSetting a.store a'.store :=
  fun hw => cut_constants h hw

/-- So do the acts of an edge, where a valuation meets the constraint they
leave: that valuation came from one that meets the constraint before them. -/
theorem acts_keepConstants {st : State σ} {acts : List (Act σ)} {a a' : ArrivalAt σ}
    {prior out : SValuation → Prop} (h : ActsTaken σ st acts a a' prior out) :
    ∀ {w : SValuation}, out w → (∃ v, prior v) ∧ a'.entry = a.entry ∧
      ConstantsKept σ.toRelSetting a.store a'.store := by
  exact fun hw => edge_keepConstants h.edge hw

/-- At every arrival of a run that some valuation reaches, the stores hold the
named constants as the setting folds them, where each arrival of a run with
that agreement is covered by its point's state. -/
theorem storesFold_of_run {C P : Type} [BEq P] [SymCode C P σ] {c : C} {derives : State σ → Obligation → Bool}
    {good : P → ArrivalAt σ → (SValuation → Prop) → Prop}
    (covered : ∀ q b inputs, SymRun σ c derives good q b inputs → StoresFold b → (∃ v, inputs v) →
      ∃ st v, stateAt c derives q = some st ∧ inputs v ∧ CoversUnder σ st b v)
    {p : P} {a : ArrivalAt σ} {inputs : SValuation → Prop} (h : SymRun σ c derives good p a inputs) :
    (∃ v, inputs v) → StoresFold a := by
  induction h with
  | entry p sig a _ he => exact fun _ => constantsInStore_stores he.2.2.2.2.1 rfl rfl
  | step p q acts st a a' prior out _ _ _ ht ih =>
    rintro ⟨w, hw⟩
    obtain ⟨hv, he, hk⟩ := edge_keepConstants ht hw
    exact storesFold_kept (ih hv) he hk
  | join q j fork ins i p acts st a a' prior out _ _ _ _ ht ih =>
    rintro ⟨_, w, hw, _⟩
    obtain ⟨hv, he, hk⟩ := edge_keepConstants ht hw
    exact storesFold_kept (a := a) (ih hv) he hk
  | headerEnter q p acts h st a a' prior out _ _ _ ht _ _ _ _ _ _ _ _ ih =>
    rintro ⟨_, w, hw, _⟩
    obtain ⟨hv, he, hk⟩ := edge_keepConstants ht hw
    exact storesFold_kept (ih hv) he hk
  | headerNext q p e acts eacts h st est prev a a' last prior out _ _ _ _ _ _ ht _ _ _ _ _ _ _ _ _ _ ih =>
    rintro ⟨_, w, hw, _⟩
    obtain ⟨hv, he, hk⟩ := edge_keepConstants ht hw
    exact storesFold_kept (ih hv) he hk
  | continuation q p before after info st a a1 a2 a' prior args out params result _ _ _ hb hcall _ _ _ hafter ih =>
    rintro ⟨w, hw⟩
    obtain ⟨⟨_, ⟨v, hv, hc, _⟩, _⟩, he, hk⟩ := edge_keepConstants hafter hw
    obtain ⟨hsame, _⟩ := (hcall v hv hc).1
    obtain ⟨hu, he', hk'⟩ := edge_keepConstants hb hv
    exact storesFold_kept (storesFold_kept (storesFold_kept (ih hu) he' hk') hsame.1 hsame.2.2.2) he hk
  | invariant q p acts inv site st a a' prior out _ _ _ ht _ _ _ _ ih =>
    rintro ⟨_, w, hw, _⟩
    obtain ⟨hv, he, hk⟩ := edge_keepConstants ht hw
    exact storesFold_kept (ih hv) he hk
  | others p a a' inputs hrun he _ _ hun ih =>
    intro hv
    obtain ⟨st, v, hst, hi, hc⟩ := covered p a inputs hrun (ih hv) hv
    exact storesFold_kept (ih hv) he (hun st hst v hi hc).2

end Kernel.StateProof
