module

public import Whitefoot.DescribeProof.Formed
public import Whitefoot.DescribeProof.Forms.Held
public import Whitefoot.StateProof.RunConstants

/-!
# The acts of an accepted program's transfers

Each list of acts a judgment walks over (`SrcCode.transfers`) is formed in the
state it starts from (`transfers_formed`), so a prefix of it that is taken from
an arrival of a run leaves a covered arrival (`transfer_covers`).
-/

@[expose] public section


namespace Kernel.DescribeProof

open _root_.Kernel.DescribeProof.Formed StateProof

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

/-- The only temporary an edge can start with is a call result. Keep the
state that produced it, since the two transfers share a source point. -/
def TransferStart (c : SrcCode σ) (derives : State σ → Obligation → Bool) (p : SPt)
    (st : State σ) (acts : List (Act σ)) : Prop :=
  (stateAt c derives p = some st ∧ st.temporariesKept [] acts = true) ∨
    ∃ (S : State σ) (before : List (Act σ)) (info : CallInfo σ), stateAt c derives p = some S ∧ S.actsFormed before = true ∧
      info.formedIn (S.applyAll before) = true ∧ st = callContinuation σ (S.applyAll before) info ∧
      st.temporariesKept [st.canon info.result] acts = true

theorem transfers_start (R : Reader) (src : SourceProgram) (accepts : R.Accepts src) (reads : R.Reads src) :
    ∀ p st acts, (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) →
      st.actsFormed acts = true ∧ TransferStart (R.symbolic src) (R.derives src) p st acts := by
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
  have ordinary : ∀ q ∈ c.order, (p, acts) ∈ (SymCode.into c q : Into (R.setting src) SPt).edges ++ SymCode.nextInputs c q →
      stateAt c derives p = some st → TransferStart c derives p st acts := by
    intro q hq mem at_
    have here := codeFormed.2 q hq
    simp only [SymCode.formedAt, SymCode.temporariesKept, Bool.and_eq_true] at here
    have one := List.all_eq_true.1 here.1.2.1.1 (p, acts) mem
    change (stateAt c derives p).all (·.temporariesKept [] acts) = true at one
    rw [at_] at one
    exact .inl ⟨at_, one⟩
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
      have plain : (p, acts) ∈ into.edges → stateAt c derives p = some st → TransferStart c derives p st acts :=
        fun mem => ordinary q (listed _ hx) (List.mem_append_left _ (by rw [into_entry nodup hx]; exact mem))
      cases into with
      | entry sig => cases hm
      | step p0 acts0 =>
        simp only [List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨rfl, hs, rfl⟩ := hm
        have hs' : stateAt c derives p = some st := hs.symm
        refine ⟨?_, plain List.mem_cons_self hs'⟩
        simpa only [Into.formedIn, hs', Option.map_some, Option.getD_some] using formed
      | header p0 acts0 h0 =>
        simp only [List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨rfl, hs, rfl⟩ := hm
        have hs' : stateAt c derives p = some st := hs.symm
        refine ⟨?_, plain List.mem_cons_self hs'⟩
        simp only [Into.formedIn, hs', Option.map_some, Option.getD_some, Bool.and_eq_true] at formed
        exact formed.1.1.1
      | invariant p0 acts0 inv site =>
        simp only [List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨rfl, hs, rfl⟩ := hm
        have hs' : stateAt c derives p = some st := hs.symm
        refine ⟨?_, plain List.mem_cons_self hs'⟩
        simp only [Into.formedIn, hs', Option.map_some, Option.getD_some, Bool.and_eq_true] at formed
        exact formed.1.1
      | join j f ins =>
        obtain ⟨⟨p0, acts0⟩, hi, e⟩ := List.mem_map.1 hm
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, hs, rfl⟩ := e
        have hs' : stateAt c derives p0 = some st := hs
        refine ⟨?_, plain hi hs'⟩
        simp only [Into.formedIn, Bool.and_eq_true] at formed
        have one := List.all_eq_true.1 formed.1 _ hi
        simpa only [hs', Option.map_some, Option.getD_some] using one
      | continuation p0 before info after =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, hs, rfl⟩ | ⟨rfl, hs, rfl⟩
        · have hs' : stateAt c derives p = some st := hs.symm
          simp only [Into.formedIn, hs', Option.map_some, Option.getD_some, Bool.and_eq_true] at formed
          exact ⟨formed.1.1, plain List.mem_cons_self hs'⟩
        · obtain ⟨st0, hs0, rfl⟩ := Option.map_eq_some_iff.1 hs.symm
          have hs' : stateAt c derives p = some st0 := hs0
          simp only [Into.formedIn, hs', Option.map_some, Option.getD_some, Bool.and_eq_true] at formed
          have tmp := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 here.1).2).1
          simp only [SymCode.temporariesKept, into_entry nodup hx, Bool.and_eq_true] at tmp
          have kept := tmp.2
          change (stateAt c derives p).all (fun S => (callContinuation _ (S.applyAll before) info).temporariesKept
            [(callContinuation _ (S.applyAll before) info).canon info.result] acts) = true at kept
          rw [hs'] at kept
          exact ⟨formed.2, .inr ⟨st0, before, info, hs', formed.1.1, formed.1.2, rfl, kept⟩⟩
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
      have one := List.all_eq_true.1 (Bool.and_eq_true_iff.1 here.1).1 _ hi
      have hs' : stateAt c derives p0 = some st := hs
      refine ⟨?_, ordinary q (hq' ▸ listed y hy) (List.mem_append_right _ (by rw [found]; exact hi)) hs'⟩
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
      exact ⟨formed.1.1.1, .inl ⟨hs', formed.2.2⟩⟩
    · cases none'

/-- Each transfer's acts are formed in the state before them. -/
theorem transfers_formed (R : Reader) (src : SourceProgram) (accepts : R.Accepts src) (reads : R.Reads src) :
    ∀ p st acts, (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) → st.actsFormed acts = true := by
  exact fun p st acts mem => (transfers_start R src accepts reads p st acts mem).1

/-! ## Acts taken from a covered arrival -/

/-- The arrival a run reaches by acts formed in the state it stands in is
covered, under a valuation those acts admit, by the state they give, and its
stores hold the named constants as the setting folds them. -/
theorem taken_covers (covered : StepStaysCovered) (R : Reader) (src : SourceProgram) (accepts : R.Accepts src)
    (reads : R.Reads src) (laws : StateLaws (R.setting src)) (sound : DerivesSound (R.setting src) (R.derives src))
    {p : SPt} {st : State (R.setting src)} {acts : List (Act (R.setting src))}
    {a a' : ArrivalAt (R.setting src)} {prior out : SValuation → Prop} (formed : st.actsFormed acts = true)
    (state : R.stateAt src p = some st) (run : R.Run src p a prior)
    (taken : ActsTaken (R.setting src) st acts a a' prior out) :
    (st.applyAll acts).WellFormed = true ∧
      StoresFold a' ∧ ∃ v, out v ∧ CoversUnder (R.setting src) (st.applyAll acts) a' v := by
  have code := acceptedCodeFormed R src accepts reads
  obtain ⟨st0, v, h0, hp, hc, _⟩ := covered (R.setting src) (R.symbolic src) (R.derives src) p a prior laws sound
    accepts.headers code run
  have folds : StoresFold a := storesFold_of_run (c := R.symbolic src) (derives := R.derives src)
    (fun q b inputs reached _ _ => by
      obtain ⟨s, w, h1, h2, h3, _⟩ := covered (R.setting src) (R.symbolic src) (R.derives src) q b inputs laws sound
        accepts.headers code reached
      exact ⟨s, w, h1, h2, h3⟩) run ⟨v, hp⟩
  have same : stateAt (R.symbolic src) (R.derives src) p = some st := state
  rw [same] at h0
  cases h0
  obtain ⟨wf, w, hw, hcw⟩ := FormsProof.acts_covered laws taken
    (accepted_wellFormed R src accepts reads laws p st same) formed ⟨v, hp, hc⟩
  obtain ⟨_, he, hk⟩ := acts_keepConstants taken hw
  exact ⟨wf, storesFold_kept folds he hk, w, hw, hcw⟩

/-- `taken_covers` of the first acts of a transfer. -/
theorem transfer_covers (covered : StepStaysCovered) (R : Reader) (src : SourceProgram) (accepts : R.Accepts src)
    (reads : R.Reads src) (laws : StateLaws (R.setting src)) (sound : DerivesSound (R.setting src) (R.derives src))
    {p : SPt} {st : State (R.setting src)} {pre post : List (Act (R.setting src))}
    {a a' : ArrivalAt (R.setting src)} {prior out : SValuation → Prop}
    (transfer : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (state : R.stateAt src p = some st) (run : R.Run src p a prior)
    (taken : ActsTaken (R.setting src) st pre a a' prior out) :
    (st.applyAll pre).WellFormed = true ∧
      StoresFold a' ∧ ∃ v, out v ∧ CoversUnder (R.setting src) (st.applyAll pre) a' v := by
  have all := transfers_formed R src accepts reads p st _ transfer
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at all
  exact taken_covers covered R src accepts reads laws sound all.1 state run taken

end Kernel.DescribeProof
