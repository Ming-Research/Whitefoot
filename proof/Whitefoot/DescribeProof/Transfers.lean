import Whitefoot.DescribeProof.Formed
import Whitefoot.StateProof.Edges
import Whitefoot.StateProof.RunConstants
import Whitefoot.StateProof.Values
import Whitefoot.StateProof.ValuesFor
import Whitefoot.StateProof.Writes

/-!
# The acts of an accepted program's transfers

Each list of acts a judgment walks over (`SrcCode.transfers`) is formed in the
state it starts from (`transfers_formed`), and a prefix of it that is taken
from a covered arrival leaves a covered arrival (`taken_covers`), as does one
from an arrival of a run (`transfer_covers`).
-/

namespace Kernel.DescribeProof

open _root_.Kernel.DescribeProof.Formed StateProof StateProof.ValueActs

variable {σ : StateSetting}

theorem lookup_entry {β : Type} {p : SPt} {b : β} : ∀ l : List (SPt × β), (l.map (·.1)).Nodup → (p, b) ∈ l →
    l.lookup p = some b
  | [], _, h => by cases h
  | (q, c) :: l, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 h with e | h
    · cases e
      simp [List.lookup]
    · have hne : (p == q) = false := by
        simpa using fun e : p = q => hn.1 (e ▸ List.mem_map.2 ⟨(p, b), h, rfl⟩)
      simp only [List.lookup, hne]
      exact lookup_entry l hn.2 h

/-- Each transfer's acts are formed in the state before them. -/
theorem transfers_formed (R : Reader) (src : SourceProgram) (accepts : R.Accepts src) (reads : R.Reads src) :
    ∀ p st acts, (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) → st.actsFormed acts = true := by
  have nodup := table_nodup R src reads
  have fed := table_fed R src accepts reads
  have nexts := nexts_listed R src reads
  have codeFormed := acceptedCodeFormed R src accepts reads
  have calls := accepts.complete.2.2.1
  have order : (R.symbolic src).order = topo (R.symbolic src).table := rfl
  generalize R.symbolic src = c at nodup fed nexts codeFormed calls order ⊢
  generalize R.derives src = derives at codeFormed calls ⊢
  have listed : ∀ x ∈ c.table, x.1 ∈ c.order := fun x hx => by
    rw [order]
    exact (topo_spec c.table nodup).2.2.2 x hx fun d hd => order ▸ fed x hx d hd
  intro p st acts h
  unfold SrcCode.transfers at h
  dsimp only at h
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨⟨q, into⟩, hx, hm⟩ := List.mem_flatMap.1 h
      have here := codeFormed.2 q (listed _ hx)
      unfold SymCode.formedAt at here
      dsimp only at here
      rw [into_entry nodup hx, Bool.and_eq_true] at here
      have formed := here.2
      cases into with
      | entry sig => cases hm
      | step p0 acts0 =>
        simp only [List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨rfl, hs, rfl⟩ := hm
        have hs' : stateAt c derives p = some st := hs.symm
        simpa only [Into.formedIn, hs', Option.map_some, Option.getD_some] using formed
      | header p0 acts0 h0 =>
        simp only [List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨rfl, hs, rfl⟩ := hm
        have hs' : stateAt c derives p = some st := hs.symm
        simp only [Into.formedIn, hs', Option.map_some, Option.getD_some, Bool.and_eq_true] at formed
        exact formed.1.1.1
      | invariant p0 acts0 inv site =>
        simp only [List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨rfl, hs, rfl⟩ := hm
        have hs' : stateAt c derives p = some st := hs.symm
        simp only [Into.formedIn, hs', Option.map_some, Option.getD_some, Bool.and_eq_true] at formed
        exact formed.1.1
      | join j f ins =>
        obtain ⟨⟨p0, acts0⟩, hi, e⟩ := List.mem_map.1 hm
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, hs, rfl⟩ := e
        have hs' : stateAt c derives p0 = some st := hs
        simp only [Into.formedIn, Bool.and_eq_true] at formed
        have one := List.all_eq_true.1 formed.1 _ hi
        simpa only [hs', Option.map_some, Option.getD_some] using one
      | continuation p0 before info after =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, hs, rfl⟩ | ⟨rfl, hs, rfl⟩
        · have hs' : stateAt c derives p = some st := hs.symm
          simp only [Into.formedIn, hs', Option.map_some, Option.getD_some, Bool.and_eq_true] at formed
          exact formed.1.1
        · obtain ⟨st0, hs0, rfl⟩ := Option.map_eq_some_iff.1 hs.symm
          have hs' : stateAt c derives p = some st0 := hs0
          simp only [Into.formedIn, hs', Option.map_some, Option.getD_some, Bool.and_eq_true] at formed
          exact formed.2
    · obtain ⟨⟨q, inputs⟩, hx, hm⟩ := List.mem_flatMap.1 h
      obtain ⟨⟨p0, acts0⟩, hi, e⟩ := List.mem_map.1 hm
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, hs, rfl⟩ := e
      obtain ⟨y, hy, hq⟩ := List.mem_map.1 (nexts.subset (List.mem_map.2 ⟨_, hx, rfl⟩))
      have hq' : y.1 = q := hq
      have here := codeFormed.2 q (hq' ▸ listed y hy)
      unfold SymCode.formedAt at here
      dsimp only at here
      have found : SymCode.nextInputs c q = inputs := by
        change (c.nexts.lookup q).getD [] = inputs
        rw [lookup_entry c.nexts (nexts.nodup nodup) hx]
        rfl
      rw [found, Bool.and_eq_true] at here
      have one := List.all_eq_true.1 here.1 _ hi
      have hs' : stateAt c derives p0 = some st := hs
      simpa only [hs', Option.all_some] using one
  · obtain ⟨⟨p0, before, info⟩, hx, e⟩ := List.mem_map.1 h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, hs, rfl⟩ := e
    have hs' : (statesOf c derives).lookup p0 = some st := hs
    have none' := List.filterMap_eq_nil_iff.1 calls _ (List.mem_append_right _ hx)
    simp only [hs', Option.any_some] at none'
    split at none'
    · rename_i formed
      simp only [Bool.and_eq_true] at formed
      exact formed.1.1
    · cases none'

/-! ## Acts taken from a covered arrival -/

/-- An act taken from a covered arrival leaves a covered one. -/
theorem perform_covers (hl : StateLaws σ) {st : State σ} {act : Act σ} {a a' : ArrivalAt σ} {v : SValuation}
    (hw : st.WellFormed = true) (hf : act.formedIn st = true) (hc : CoversUnder σ st a v)
    (ht : ActTaken σ st v a a' act) :
    ∃ w, CoversUnder σ (st.perform act) a' w ∧ ActOutput st act v w := by
  by_cases h1 : ∃ root place w ver, act = .write root place w ver
  · obtain ⟨_, _, _, _, rfl⟩ := h1
    exact (writeKeepsCovered σ st a a' v _ _ _ _ hl hw hc).1 hf ht
  by_cases h2 : ∃ ref place w ver, act = .through ref place w ver
  · obtain ⟨_, _, _, _, rfl⟩ := h2
    exact (writeKeepsCovered σ st a a' v _ _ _ _ hl hw hc).2 hf ht
  exact sourceFactsHold_of_pieces (valueActsCovered transfersExtend)
    (edgeActsCovered_of transfersExtend valuesForCovered) σ st a a' v act hl hw hf hc
    (fun r p w ver e => h1 ⟨r, p, w, ver, e⟩) (fun r p w ver e => h2 ⟨r, p, w, ver, e⟩) ht

/-- Acts taken from a covered arrival leave a covered one, under a valuation
the acts admit, in a well-formed state. -/
theorem taken_covers (hl : StateLaws σ) {st : State σ} {acts : List (Act σ)} {a a' : ArrivalAt σ}
    {prior out : SValuation → Prop} (taken : ActsTaken σ st acts a a' prior out) :
    st.WellFormed = true → st.actsFormed acts = true → ∀ v, prior v → CoversUnder σ st a v →
      (st.applyAll acts).WellFormed = true ∧ ∃ w, out w ∧ CoversUnder σ (st.applyAll acts) a' w := by
  induction taken with
  | nil st a prior => exact fun hw _ v hp hc => ⟨hw, v, hp, hc⟩
  | cons st act acts a a1 a2 prior out here _ ih =>
    intro hw hf v hp hc
    simp only [State.actsFormed, Bool.and_eq_true] at hf
    obtain ⟨batch, fresh, ht⟩ := here v hp hc
    obtain ⟨w, hcw, ho⟩ := perform_covers hl hw hf.1 (coversUnder_supply batch fresh hc) ht
    exact ih ((transfersExtend σ (fun _ _ => false) hl).2.1 st act hw hf.1).2 hf.2 w
      ⟨v, batch, hp, hc, fresh, ht, ho⟩ hcw

theorem actsFormed_append {st : State σ} : ∀ {pre post : List (Act σ)}, st.actsFormed (pre ++ post) = true →
    st.actsFormed pre = true := by
  intro pre
  induction pre generalizing st with
  | nil => intro _ _; rfl
  | cons a pre ih =>
    intro post h
    simp only [List.cons_append, State.actsFormed, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih h.2⟩

/-- The arrival a run reaches by the first acts of a transfer is covered, under
a valuation those acts admit, by the state they give, and its stores hold the
named constants as the setting folds them. -/
theorem transfer_covers (covered : StepStaysCovered) (R : Reader) (src : SourceProgram) (accepts : R.Accepts src)
    (reads : R.Reads src) (laws : StateLaws (R.setting src)) (sound : DerivesSound (R.setting src) (R.derives src))
    {p : SPt} {st : State (R.setting src)} {pre post : List (Act (R.setting src))}
    {a a' : ArrivalAt (R.setting src)} {prior out : SValuation → Prop}
    (transfer : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (state : R.stateAt src p = some st) (run : R.Run src p a prior)
    (taken : ActsTaken (R.setting src) st pre a a' prior out) :
    (st.applyAll pre).WellFormed = true ∧
      StoresFold a' ∧ ∃ v, out v ∧ CoversUnder (R.setting src) (st.applyAll pre) a' v := by
  have formed := acceptedCodeFormed R src accepts reads
  obtain ⟨st0, v, h0, hp, hc, _⟩ := covered (R.setting src) (R.symbolic src) (R.derives src) p a prior laws sound
    accepts.headers formed run
  have folds : StoresFold a := storesFold_of_run (c := R.symbolic src) (derives := R.derives src)
    (fun q b inputs reached _ _ => by
      obtain ⟨s, w, h1, h2, h3, _⟩ := covered (R.setting src) (R.symbolic src) (R.derives src) q b inputs laws sound
        accepts.headers formed reached
      exact ⟨s, w, h1, h2, h3⟩) run ⟨v, hp⟩
  have same : stateAt (R.symbolic src) (R.derives src) p = some st := state
  rw [same] at h0
  cases h0
  obtain ⟨wf, w, hw, hcw⟩ := taken_covers laws taken (accepted_wellFormed R src accepts reads laws p st same)
    (actsFormed_append (transfers_formed R src accepts reads p st _ transfer)) v hp hc
  obtain ⟨_, he, hk⟩ := acts_keepConstants taken hw
  exact ⟨wf, storesFold_kept folds he hk, w, hw, hcw⟩

end Kernel.DescribeProof
