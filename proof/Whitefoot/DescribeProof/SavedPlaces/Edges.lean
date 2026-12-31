module

public import Whitefoot.DescribeProof.SavedPlaces.Visits
public import Whitefoot.DescribeProof.SavedPlaces.Settle
public import Whitefoot.DescribeProof.SavedPlaces.Entry
public import Whitefoot.DescribeProof.SavedPlaces.Join

/-!
# The input to a point and the measures it reads [STATE-3]

The same transfer supplies a loop visit and the induction over earlier
points. An invariant can choose new inputs. Both valuations cover the
same arrival, so the branch choices and the placement of roots agree.
-/

@[expose] public section


namespace Kernel.DescribeProof.SavedPlaces

open StateProof HeldReferences

variable {R : Reader} {src : SourceProgram} {ms : List (Machine SourcePt)}
  {s : StrandId} {act : ActId} {p q : SPt} {a b : ArrivalAt (R.setting src)}
  {before out : SValuation → Prop} {st : State (R.setting src)} {acts : List (Act (R.setting src))}

/-- The acts of a transfer, before the destination reads its measures. The references are
live there, so none is to a length of selected entries. -/
def ActsKeep (R : Reader) (src : SourceProgram) (ms : List (Machine SourcePt)) : Prop :=
  ∀ s act p st acts a b inputs out,
    (p, stateAt (R.symbolic src) (R.derives src) p, acts) ∈ (R.symbolic src).transfers (R.derives src) →
    R.stateAt src p = some st → R.Traced src s act ms p a inputs →
    ActsTaken (R.setting src) st acts a b inputs out →
    HoldsInState R src PlacesNamed p a inputs →
    ∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) b v →
      (∃ A, AliveNumbers (st.applyAll acts) v b A) ∧ PlacesNamed (st.applyAll acts) v b

theorem namedInputs_of {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (actsKeep : ActsKeep R src (m :: prior))
    (runs : ∀ s act, RunKeeps R src s act (m :: prior) (fun _ => PlacesNamed)) :
    NamedInputs R src m prior := by
  intro s act p st acts a b inputs out transfer state trace taken
  exact actsKeep s act p st acts a b inputs out transfer state trace taken
    (traced_keeps (runs s act) trace (List.suffix_refl _))

theorem step_holds (know : FormalsApart.RunsKnown R src) (keep : ActsKeep R src ms)
    (trace : R.Traced src s act ms p a before) (into : SymCode.into (R.symbolic src) q = .step p acts)
    (at_ : R.stateAt src p = some st) (taken : ActsTaken (R.setting src) st acts a b before out)
    (was : HoldsInState R src PlacesNamed p a before) : HoldsInState R src PlacesNamed q b out := by
  intro T state v hv cover
  obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (FormsProof.state_made know.formed.1 state)
  have formed := FormalsApart.formed_nexts know.formed state
  have lookup : stateAt (R.symbolic src) (R.derives src) p = some st := at_
  rw [into] at made formed
  simp only [transferRule, lookup, Option.map_some, Option.some.injEq] at made
  simp only [Into.formedIn, lookup, Option.map_some, Option.getD_some] at formed
  subst made
  subst eq
  have wf := (Identities.acts_ok know.laws acts st (know.states p st at_) formed).2
  have more := Extend.readMeasures_more know.laws (Extend.wellFormed_iff.1 wf)
  apply PlacesNamed.quiet wf more.wf.wellFormed more.quiet (u := v) (w := v) (fun _ _ => rfl) rfl rfl
  have input := FormsProof.covers_down know.laws wf cover
  by_cases empty : acts = []
  · subst acts
    cases taken
    exact was st at_ v hv input
  have listed := RootsLive.into_listed know.reads into (fun h => empty (Into.step.inj h).2)
  refine (keep s act p st acts a b before out ?_ at_ trace taken was v hv input).2
  unfold SrcCode.transfers
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, listed, List.mem_cons_self⟩))

theorem invariant_holds (know : FormalsApart.RunsKnown R src) (keep : ActsKeep R src ms)
    (trace : R.Traced src s act ms p a before) {inv : LocalInvariant} {site : String}
    (into : SymCode.into (R.symbolic src) q = .invariant p acts inv site)
    (at_ : R.stateAt src p = some st) (taken : ActsTaken (R.setting src) st acts a b before out)
    (was : HoldsInState R src PlacesNamed p a before) :
    HoldsInState R src PlacesNamed q b (FromInput (st.applyAll acts) b out) := by
  intro T state w hw cover
  obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (FormsProof.state_made know.formed.1 state)
  have formed := FormalsApart.formed_nexts know.formed state
  have lookup : stateAt (R.symbolic src) (R.derives src) p = some st := at_
  rw [into] at made formed
  simp only [transferRule, lookup, Option.map_some, Option.some.injEq] at made
  simp only [Into.formedIn, lookup, Option.map_some, Option.getD_some, Bool.and_eq_true] at formed
  subst made
  subst eq
  have wf := (Identities.acts_ok know.laws acts st (know.states p st at_) formed.1.1).2
  obtain ⟨quiet, wt⟩ := FormsProof.invariant_quiet know.laws (R.derives src) (st.applyAll acts) inv site wf
  have more := Extend.readMeasures_more know.laws (Extend.wellFormed_iff.1 wt)
  obtain ⟨v, hv, input, kept⟩ := hw
  have listed := RootsLive.into_listed know.reads into (fun h => by cases h)
  have transfer := transfer_into (derives := R.derives src) listed (Or.inr ⟨inv, site, rfl⟩)
  exact PlacesNamed.quiet wf more.wf.wellFormed (quiet.trans more.quiet) kept
    (cover.1.trans input.1.symm) (cover.2.1.trans input.2.1.symm)
    (keep s act p st acts a b before out transfer at_ trace taken was v hv input).2

end Kernel.DescribeProof.SavedPlaces
