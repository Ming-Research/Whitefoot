import Whitefoot.DescribeProof.LedChecked
import Whitefoot.DescribeProof.LedParameters
import Whitefoot.StateProof.Join

/-!
# Direct paths at the reading cut of a transfer (part L8, #2191)

The row can stop before the transfer ends. Only the acts of the row
require current contents. The static checks, including those made at
earlier offsets, come from the transfer in its entirety.
-/

namespace Kernel.LedAlike

open DescribeProof DescribeProof.KnownReferents FormsProof StateProof

variable {σ : StateSetting}

/-- The offset operands and integer entry reads at a cut that has
evaluated the subscripts of the path. -/
structure OperandsAt (st : State σ) (v : SValuation) (d : FormalReads) (path : SPath) : Prop where
  offsets : ∀ i ∈ path.subscripts, st.readsVal i = true ∧ ValueTyped st v i
  entries : ∀ n ∈ st.nodes, ∀ x ∈ d.params, n.kind = .val (.read (entryVerName x) []) →
    (σ.range n.ty).isSome = true →
    ∃ h, contentIn (evalAll σ v st) n.name = some h ∧ typedHeld σ h n.ty = true

/-- Transport typing from the actual use. Only the names of the offsets
must already be readable at the check. No typing assumption on an
unrelated valuation of the earlier state is needed. -/
theorem OperandsAt.before {check st : State σ} {u v : SValuation} {d : FormalReads} {path : SPath}
    (now : OperandsAt st v d path) (after : st.WellFormed = true) (past : Earlier check u st v)
    (names : ∀ i ∈ path.subscripts, check.readsVal i = true ∧ st.canon i = check.canon i) :
    OperandsAt check u d path := by
  constructor
  · intro i mem
    obtain ⟨read, same⟩ := names i mem
    have has := has_of_isVal (show check.isVal (check.canon i) = true from read)
    refine ⟨read, ?_⟩
    intro h t content type
    rw [past.value has, ← same] at content
    rw [JoinCovered.within_tyOf after past.sub has, ← same] at type
    exact (now.offsets i mem).2 h t content type
  · intro n mem x param kind range
    rw [past.content n mem]
    exact now.entries n (past.sub n mem) x param kind range

/-- Source properties and operand types used for a row of a transfer.
The last two fields only concern offsets already evaluated. -/
structure PathInputs (f : SourceFn) (st : State σ) (done uses : List (Act σ)) (v : SValuation) : Prop where
  direct : ∀ act ∈ uses, ∀ r path, act.place? = some ⟨.root r, path⟩ → path ≠ [] →
    ∀ d, (st.applyAll done).formal? r = some d → ∃ x, Points f x r
  apart : ∀ future act tail, uses = future ++ act :: tail →
    ∀ r path, act.place? = some ⟨.root r, path⟩ → ∀ i ∈ path.subscripts,
    ∀ x ∈ future, ∀ ref q what, x ≠ .through ref q what i
  readable : ∀ act ∈ uses, ∀ r path tail, act.place? = some ⟨.root r, path ++ tail⟩ →
    Indexed (st.applyAll done) v path → ∀ d, (st.applyAll done).formal? r = some d →
    ∀ pre later, done = pre ++ later →
    (∀ x ∈ later, ∀ i ∈ path.subscripts, x.gives i = false) →
    ∀ i ∈ path.subscripts, (st.applyAll pre).readsVal i = true
  values : ∀ act ∈ uses, ∀ r path tail, act.place? = some ⟨.root r, path ++ tail⟩ →
    Indexed (st.applyAll done) v path → ∀ d, (st.applyAll done).formal? r = some d →
    OperandsAt (st.applyAll done) v d path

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
    (inputs : PathInputs f st done uses v) :
    ledAlike (R.setting src) (st.applyAll done) v b uses = true := by
  have wf := (good_along (G := sourceFixes (R.stateParams src)) accepts reads laws
    (source_sound accepts reads laws) (source_walks R src accepts reads laws) hf p st _ []
    (done ++ uses ++ rest) transfer fn rfl).1
  have well : st.WellFormed = true := Extend.wellFormed_iff.2 wf
  have formed := transfers_formed R src accepts reads p st _ transfer
  rw [actsFormed_append, Bool.and_eq_true, actsFormed_append, Bool.and_eq_true] at formed
  have after := acts_wellFormed laws well formed.1.1
  apply paths laws sound after covers bases projected live
  · intro act mem r path place steps d ver ty formal at_ typed valid
    rw [List.append_assoc] at transfer
    exact capture_on_transfer accepts reads laws roots known hf transfer fn covers types formal at_ typed valid
      (inputs.direct act mem r path place steps d formal)
  intro act mem r front s back place indexed d ver ty formal at_ typed
  obtain ⟨future, tail, split⟩ := List.append_of_mem mem
  have edge : (p, some st, (done ++ future) ++ act :: (tail ++ rest)) ∈
      (R.symbolic src).transfers (R.derives src) := by
    simpa only [split, List.append_assoc, List.cons_append] using transfer
  have ready := transfers_formed R src accepts reads p st _ edge
  rw [actsFormed_append, Bool.and_eq_true] at ready
  have judged := accepts.states
  unfold stateRejections at judged
  simp only [List.append_eq_nil_iff] at judged
  obtain ⟨⟨⟨⟨⟨⟨⟨_, subs⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := judged
  have loc : act.place? = some ⟨.root r, (front ++ [s]) ++ back⟩ := by
    rw [List.append_assoc]
    exact place
  obtain ⟨pre, later, eq, missing, listed, bound, c, mid, u, before, _, input, covered, folded, _, past⟩ :=
    checked_before laws parts subs edge place taken well folds ready.1 held covers indexed (by
      intro i hi
      apply inputs.apart future act tail split r _ loc i
      unfold SPath.subscripts
      rw [List.filterMap_append]
      exact List.mem_append_left _ hi)
  subst done
  have formed' := formed.1.1
  rw [actsFormed_append, Bool.and_eq_true] at formed'
  rw [List.append_assoc (pre ++ later)] at transfer
  obtain ⟨here, version⟩ := same_parameter accepts reads laws hf transfer fn formed'.2 formal at_ typed
  have now := inputs.values act mem r _ _ loc indexed d formal
  have wf' := acts_wellFormed laws well formed'.1
  have names : ∀ i ∈ (front ++ [s]).subscripts, (st.applyAll pre).readsVal i = true ∧
      (st.applyAll (pre ++ later)).canon i = (st.applyAll pre).canon i := by
    intro i inside
    have read := inputs.readable act mem r _ _ loc indexed d formal pre later rfl missing i inside
    rw [State.applyAll_append]
    exact ⟨read, (keepsNames_acts laws later wf' formed'.2).canon (named_of_readsVal read)⟩
  have operands := now.before after past names
  refine ⟨_, u, c, checked laws sound wf' after past covered folded here version listed bound indexed ?_
    operands.entries⟩
  intro i inside
  exact ⟨(names i inside).1, (names i inside).2, (operands.offsets i inside).2⟩

end Kernel.LedAlike
