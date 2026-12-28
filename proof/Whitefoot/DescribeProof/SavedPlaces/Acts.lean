import Whitefoot.DescribeProof.HeldReferences.Standing
import Whitefoot.DescribeProof.SavedPlaces.Edges

/-!
# Names of places along a transfer [REF-1]

A temporary can be used to form a reference and then disappear before
the edge ends. Keep the selected locations for the temporaries in the
same induction that keeps their targets. At the destination only the
bindings are needed.
-/

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.Extend HeldReferences

variable {σ : StateSetting} {S T : State σ} {a b : ArrivalAt σ} {v w : SValuation}
  {R : Reader} {src : SourceProgram} {ms : List (Machine SourcePt)}

def NamedValue (S : State σ) (v : SValuation) (a : ArrivalAt σ) (x : String) : Prop :=
  S.placesKnown x = true → ((S.tyOf x).bind σ.referent).isSome = true →
  ∀ t, (S.targetsOf S.nodes.length x).filter (RefTarget.selected v (evalAll σ v S)) = [t] →
  ∀ g, contentIn (evalAll σ v S) x = some g → NamedReference S v a x t.root g (S.locationsOf t x)

def NamedWith (S : State σ) (v : SValuation) (a : ArrivalAt σ) (made : List String) : Prop :=
  PlacesNamed S v a ∧ ∀ x ∈ made, NamedValue S v a x

/-- A binding and the name read from it have the same targets. Use
the actual holder supplied by validity, including when the name is an
alias for an older reference value. -/
theorem PlacesNamed.held (laws : StateLaws σ) (wf : S.WellFormed = true)
    {A : Place → σ.Ty → Prop} (al : Alive σ S v a A) (was : PlacesNamed S v a)
    {ref : String} (valid : heldReferenceValid S a v ref = true) (held : S.holdersOf ref ≠ []) :
    NamedValue S v a (S.canon ref) := by
  obtain ⟨⟨r, ver⟩, mem, p, at_, still, same⟩ := heldReferenceValid_source valid held
  obtain ⟨root, targets, places, types⟩ := holder_link laws wf al mem
  intro known refer t one g content
  have has : S.has (S.canon ref) = true := by
    obtain ⟨_, some_⟩ := Option.isSome_iff_exists.1 refer
    obtain ⟨ty, typed, _⟩ := Option.bind_eq_some_iff.1 some_
    exact has_of_tyOf typed
  rw [places] at known
  rw [types] at refer
  rw [targets] at one
  exact (was r ver root known refer p at_ still t one g ((sameHeld_eq same).trans content)).copied
    wf (has_of_isVer (wf_rootVer wf (r, ver) root)) has types targets

theorem NamedValue.heldWithin (laws : StateLaws σ) {ref : String} {t : RefTarget} {g : Held}
    (named : NamedValue S v a (S.canon ref)) (known : S.placesKnown (S.canon ref) = true)
    (refer : ((S.tyOf (S.canon ref)).bind σ.referent).isSome = true)
    (one : (S.targetsOf S.nodes.length (S.canon ref)).filter (RefTarget.selected v (evalAll σ v S)) = [t])
    (content : contentIn (evalAll σ v S) (S.canon ref) = some g) :
    heldWithin σ S v t ref = true :=
  (named known refer t one g content).heldWithin laws content

theorem NamedValue.quiet (wf : S.WellFormed = true) (wt : T.WellFormed = true)
    (q : Quiet S T) (keeps : KeepsInputs S v w) (took : w.took = v.took) (place : w.place = v.place)
    {x : String} (has : S.has x = true) (was : NamedValue S v a x) : NamedValue T w a x := by
  intro known ref t one g content
  rw [known_in wf wt q.adds.nodes has] at known
  rw [tyOf_cases wf wt q.adds.nodes (.inl has)] at ref
  rw [content_kept wf wt q.adds.nodes keeps has] at content
  rw [selected_shared wf wt q.adds.nodes keeps took has] at one
  exact (was known ref t one g content).quiet wf wt q keeps place has

theorem NamedWith.quiet (laws : StateLaws σ) (wf : S.WellFormed = true)
    {made : List String} {act : Act σ} (formed : act.formedIn S = true) (quiet : act.quiet = true)
    (cover : CoversUnder σ S a v) (lasts : Lasts σ S v a made) (was : NamedWith S v a made)
    (taken : ActTaken σ S v a b act) (output : ActOutput S act v w)
    (after : CoversUnder σ (S.perform act) b w)
    (new : ∀ name, act.makesReference? = some name →
      NamedValue (S.perform act) w a ((S.perform act).canon name)) :
    NamedWith (S.perform act) w b (madeNext S made act) := by
  have same := quiet_same quiet taken
  subst b
  obtain ⟨q, well⟩ := perform_quiet laws (wellFormed_iff.1 wf) act formed quiet
  have took := after.1.trans cover.1.symm
  have place := after.2.1.trans cover.2.1.symm
  refine ⟨was.1.quiet wf well.wellFormed q output.1 took place, ?_⟩
  intro x mem
  unfold madeNext at mem
  split at mem
  · cases mem
  rcases List.mem_append.1 mem with mem | mem
  · obtain ⟨name, eq, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 mem)
    exact new name eq
  obtain ⟨_, _, follows⟩ := lasts
  exact (was.2 x mem).quiet wf well.wellFormed q output.1 took place (follows x mem).1

/-- Both an ordinary edge and the acts after a call start without any
temporary of known location. The call result has no reference target. -/
theorem named_with_prefix (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    {p : SPt} {st : State (R.setting src)} {pre post : List (Act (R.setting src))}
    (transfer : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (wf : st.WellFormed = true)
    (step : ∀ xs act ys, pre = xs ++ act :: ys → StepAt NamedWith (st.applyAll xs) act)
    {a b : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop}
    (taken : ActsTaken (R.setting src) st pre a b inputs out)
    (start : ∀ v, inputs v → CoversUnder (R.setting src) st a v →
      (∃ A, Alive (R.setting src) st v a A) ∧ PlacesNamed st v a)
    (w : SValuation) (hw : out w) (cover : CoversUnder (R.setting src) (st.applyAll pre) b w) :
    ∃ made, HeldReferences.ActsKept st made (pre ++ post) ∧
      Lasts (R.setting src) (st.applyAll pre) w b (madeAfter st made pre) ∧
      NamedWith (st.applyAll pre) w b (madeAfter st made pre) := by
  obtain ⟨made, kept, unknown, init⟩ := transfer_kept know accepts transfer
  refine ⟨made, kept, acts_with know.laws NamedWith taken wf (actsKept_append (xs := pre) kept).1 step ?_ w hw cover⟩
  intro v hv cv
  obtain ⟨⟨A, al⟩, named⟩ := start v hv cv
  refine ⟨init v a A al, named, ?_⟩
  intro x hx known
  rw [unknown x hx] at known
  cases known

theorem named_prefix (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    {p : SPt} {st : State (R.setting src)} {pre post : List (Act (R.setting src))}
    (transfer : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (wf : st.WellFormed = true)
    (step : ∀ xs act ys, pre = xs ++ act :: ys → StepAt NamedWith (st.applyAll xs) act)
    {a b : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop}
    (taken : ActsTaken (R.setting src) st pre a b inputs out)
    (start : ∀ v, inputs v → CoversUnder (R.setting src) st a v →
      (∃ A, Alive (R.setting src) st v a A) ∧ PlacesNamed st v a)
    (w : SValuation) (hw : out w) (cover : CoversUnder (R.setting src) (st.applyAll pre) b w) :
    PlacesNamed (st.applyAll pre) w b := by
  obtain ⟨_, _, _, named⟩ := named_with_prefix know accepts transfer wf step taken start w hw cover
  exact named.1

/-- Reuse the activation invariant of reference selection. Project its
live references at the actual input, without a separate proof that
Lasts with an empty temporary list is closed under every run step. -/
theorem actsKeep_of {P : Prop} (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (alive : ∀ s act, RunKeeps R src s act ms (fun _ => AtActivation act P))
    (step : ∀ p st xs act ys, (p, some st, xs ++ act :: ys) ∈ (R.symbolic src).transfers (R.derives src) →
      StepAt NamedWith (st.applyAll xs) act) : ActsKeep R src ms := by
  intro s act p st acts a b inputs out transfer state trace taken was
  have lookup : stateAt (R.symbolic src) (R.derives src) p = some st := state
  rw [lookup] at transfer
  refine named_prefix (post := []) know accepts (by rw [List.append_nil]; exact transfer)
    (know.states p st state) ?_ taken ?_
  · intro xs op ys eq
    exact step p st xs op ys (eq ▸ transfer)
  · intro v hv cv
    have live := traced_keeps (alive s act) trace (List.suffix_refl _) st state v hv cv
    exact ⟨live.2.1, was st state v hv cv⟩

end Kernel.DescribeProof.SavedPlaces
