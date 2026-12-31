module

public import Whitefoot.DescribeProof.LedOffsets
public import Whitefoot.DescribeProof.LedEntrySteps

/-!
# Direct paths at the reading cut of a transfer (part L8, #2191)

The row can stop before the transfer ends. Only the acts of the row
require current contents. The static checks, including those made at
earlier offsets, come from the transfer in its entirety.
-/

@[expose] public section


namespace Kernel.LedAlike

open DescribeProof DescribeProof.KnownReferents FormsProof StateProof

variable {σ : StateSetting}

/-- Source properties and operand types used for a row of a transfer.
The last field only concerns offsets already evaluated. -/
structure PathInputs (f : SourceFn) (st : State σ) (done uses : List (Act σ)) (v : SValuation) : Prop where
  direct : ∀ act ∈ uses, ∀ r path, act.place? = some ⟨.root r, path⟩ → path ≠ [] →
    ∀ d, (st.applyAll done).formal? r = some d → ∃ x, Points f x r
  apart : ∀ future act tail, uses = future ++ act :: tail →
    ∀ r path, act.place? = some ⟨.root r, path⟩ →
    ∀ d, (st.applyAll done).formal? r = some d → ∀ i ∈ path.subscripts,
    ∀ x ∈ future, ∀ ref q what, x ≠ .through ref q what i
  values : ∀ act ∈ uses, ∀ r path tail, act.place? = some ⟨.root r, path ++ tail⟩ →
    Indexed (st.applyAll done) v path → ∀ d, (st.applyAll done).formal? r = some d →
    ∀ i ∈ path.subscripts, OffsetAt st done v i

/-- Compare one prefix, with no offset hypotheses about other acts. -/
theorem prefix_on_transfer {R : Reader} {src : SourceProgram}
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (sound : DerivesSound (R.setting src) (R.derives src))
    (parts : PartReadsListed (R.derives src) ((R.symbolic src).transfers (R.derives src)))
    (roots : SourceRootsTyped) (known : ReferentsKnown)
    {f : SourceFn} (hf : f ∈ (R.source src).fns)
    {p : SPt} {st : State (R.setting src)} {done uses rest : List (Act (R.setting src))}
    (transfer : (p, some st, done ++ uses ++ rest) ∈ (R.symbolic src).transfers (R.derives src))
    (fn : p.fn = f.name) {v : SValuation} {a b : ArrivalAt (R.setting src)}
    {prior out : SValuation → Prop} (taken : ActsTaken (R.setting src) st done a b prior out)
    (folds : StoresFold a) (held : out v) (covers : CoversUnder (R.setting src) (st.applyAll done) b v)
    (types : TypesAt (st.applyAll done) v b)
    (bases : ReferentsHeld (R.setting src) (st.applyAll done) v b uses)
    (projected : ProjectedElementsHeld (R.setting src) (st.applyAll done) v b uses)
    (entry : EntryAt st a prior f.params)
    {future tail : List (Act (R.setting src))} {act : Act (R.setting src)}
    (split : uses = future ++ act :: tail) {r : String} {path more : SPath} {d : FormalReads}
    (place : act.place? = some ⟨.root r, path ++ more⟩) (steps : path ≠ [])
    (formal : (st.applyAll done).formal? r = some d) (direct : ∃ x, Points f x r)
    (apart : ∀ i ∈ path.subscripts, ∀ x ∈ future, ∀ ref q what, x ≠ .through ref q what i)
    (offset : ∀ front back, path = front ++ back → Indexed (st.applyAll done) v front →
      ∀ i ∈ front.subscripts, OffsetAt st done v i) :
    Addressed b.store (placeUnder (R.setting src) (st.applyAll done) v r path)
      (formalPlace (R.setting src) (st.applyAll done) v b r path) := by
  have wf := (good_along (G := sourceFixes ((R.params src).storage (R.source src)) (R.stateParams src)) accepts reads laws
    (source_sound accepts reads laws) (source_walks R src accepts reads laws) hf p st _ []
    (done ++ uses ++ rest) transfer fn rfl).1
  have well : st.WellFormed = true := Extend.wellFormed_iff.2 wf
  have formed := transfers_formed R src accepts reads p st _ transfer
  rw [actsFormed_append, Bool.and_eq_true, actsFormed_append, Bool.and_eq_true] at formed
  have after := acts_wellFormed laws well formed.1.1
  have values := (entry.acts laws taken well formed.1.1).here v held covers
  have mem : act ∈ uses := by rw [split]; exact List.mem_append_right _ List.mem_cons_self
  apply path_checked laws sound after covers bases projected mem place steps formal
  · intro ver ty at_ typed valid
    rw [List.append_assoc] at transfer
    exact capture_on_transfer accepts reads laws roots known hf transfer fn covers types formal at_ typed valid direct
  intro front s back part indexed ver ty at_ typed
  have edge : (p, some st, (done ++ future) ++ act :: (tail ++ rest)) ∈
      (R.symbolic src).transfers (R.derives src) := by
    simpa only [split, List.append_assoc, List.cons_append] using transfer
  have ready := transfers_formed R src accepts reads p st _ edge
  rw [actsFormed_append, Bool.and_eq_true] at ready
  have judged := accepts.states
  unfold stateRejections at judged
  simp only [List.append_eq_nil_iff] at judged
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, subs⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := judged
  have loc : act.place? = some ⟨.root r, front ++ s :: (back ++ more)⟩ := by
    simp only [place, part, List.append_assoc, List.cons_append]
  have cut : path = (front ++ [s]) ++ back := by
    simp only [part, List.append_assoc, List.cons_append, List.nil_append]
  obtain ⟨pre, later, eq, missing, listed, bound, c, mid, u, before, _, input, covered, folded, _, past⟩ :=
    checked_before laws parts subs edge loc taken well folds ready.1 held covers indexed (by
      intro i hi
      apply apart i
      rw [cut]
      unfold SPath.subscripts
      rw [List.filterMap_append]
      exact List.mem_append_left _ hi)
  subst done
  have formed' := formed.1.1
  rw [actsFormed_append, Bool.and_eq_true] at formed'
  rw [List.append_assoc (pre ++ later)] at transfer
  obtain ⟨here, version⟩ := same_parameter accepts reads laws hf transfer fn formed'.2 formal at_ typed
  have offsets := offset _ _ cut indexed
  have now := EntryValues.operands (path := front ++ [s]) accepts reads laws hf transfer fn values formal (by
    intro i inside
    have offset := offsets i inside
    exact ⟨offset.readable laws well (List.append_nil _).symm formed.1.1 (by simp), offset.typed⟩)
  have wf' := acts_wellFormed laws well formed'.1
  have names : ∀ i ∈ (front ++ [s]).subscripts, (st.applyAll pre).readsVal i = true ∧
      (st.applyAll (pre ++ later)).canon i = (st.applyAll pre).canon i := by
    intro i inside
    have read := (offsets i inside).readable laws well rfl formed'.1 (fun x h => missing x h i inside)
    rw [State.applyAll_append]
    exact ⟨read, (keepsNames_acts laws later wf' formed'.2).canon (named_of_readsVal read)⟩
  have operands := now.before after past names
  refine ⟨_, u, c, checked laws sound wf' after past covered folded here version listed bound indexed ?_
    operands.entries⟩
  intro i inside
  exact ⟨(names i inside).1, (names i inside).2, (operands.offsets i inside).2⟩

/-- The same argument for an ordinary transfer and the acts that
resume after an in-place call. -/
theorem on_transfer {R : Reader} {src : SourceProgram}
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (sound : DerivesSound (R.setting src) (R.derives src))
    (parts : PartReadsListed (R.derives src) ((R.symbolic src).transfers (R.derives src)))
    (roots : SourceRootsTyped) (known : ReferentsKnown)
    {f : SourceFn} (hf : f ∈ (R.source src).fns)
    {p : SPt} {st : State (R.setting src)} {done uses rest : List (Act (R.setting src))}
    (transfer : (p, some st, done ++ uses ++ rest) ∈ (R.symbolic src).transfers (R.derives src))
    (fn : p.fn = f.name) {v : SValuation} {a b : ArrivalAt (R.setting src)}
    {prior out : SValuation → Prop} (taken : ActsTaken (R.setting src) st done a b prior out)
    (folds : StoresFold a) (held : out v) (covers : CoversUnder (R.setting src) (st.applyAll done) b v)
    (types : TypesAt (st.applyAll done) v b)
    (bases : ReferentsHeld (R.setting src) (st.applyAll done) v b uses)
    (projected : ProjectedElementsHeld (R.setting src) (st.applyAll done) v b uses)
    (live : ∀ r, (b.store.root? r).isSome = true → b.store.rootExists r = true)
    (entry : EntryAt st a prior f.params) (inputs : PathInputs f st done uses v) :
    ledAlike (R.setting src) (st.applyAll done) v b uses = true := by
  apply of_prefixes
  intro act mem r path more place steps d formal
  obtain ⟨future, tail, split⟩ := List.append_of_mem mem
  apply Addressed.filtered live
  apply prefix_on_transfer accepts reads laws sound parts roots known hf transfer fn taken folds held covers
    types bases projected entry split place steps formal
  · exact inputs.direct act mem r _ place (by simp [steps]) d formal
  · intro i inside
    apply inputs.apart future act tail split r _ place d formal i
    unfold SPath.subscripts
    rw [List.filterMap_append]
    exact List.mem_append_left _ inside
  intro front back part indexed
  exact inputs.values act mem r front (back ++ more) (by rw [place, part, List.append_assoc]) indexed d formal

end Kernel.LedAlike
