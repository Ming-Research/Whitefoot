module

public import Whitefoot.DescribeProof.SavedPlaces.Acts
public import Whitefoot.DescribeProof.SavedPlaces.Settle

/-!
# Stored places along a traced run [STATE-3, STATE-5]

A join needs the places of just the branch taken. Its valuation
records the choice after the branch's acts. At a loop the entering
state and the state providing the current input may be different.
-/

@[expose] public section


namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing HeldReferences

variable {R : Reader} {src : SourceProgram} {ms : List (Machine SourcePt)}
  {s : StrandId} {act : ActId} {p q : SPt} {a b : ArrivalAt (R.setting src)}
  {before out : SValuation → Prop} {st : State (R.setting src)} {acts : List (Act (R.setting src))}

theorem incoming_named (keep : ActsKeep R src ms) (trace : R.Traced src s act ms p a before)
    (into : Formed.TransfersInto (R.symbolic src) p acts q) (state : R.stateAt src p = some st)
    (taken : ActsTaken (R.setting src) st acts a b before out)
    (was : HoldsInState R src PlacesNamed p a before) :
    ∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) b v → PlacesNamed (st.applyAll acts) v b := by
  rcases Formed.enters_transfer (R.derives src) into with ⟨_, rfl⟩ | mem
  · cases taken
    exact was st state
  exact fun v hv cover => (keep s act p st acts a b before out mem state trace taken was v hv cover).2

theorem joined_holds (know : FormalsApart.RunsKnown R src)
    {j : String} {fork : SPt} {inputs : List (SPt × List (Act (R.setting src)))} {i : Nat}
    (into : SymCode.into (R.symbolic src) q = .join j fork inputs) (input : inputs[i]? = some (p, acts))
    (at_ : stateAt (R.symbolic src) (R.derives src) p = some st)
    (named : ∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) b v → PlacesNamed (st.applyAll acts) v b) :
    HoldsInState R src PlacesNamed q { b with took := fun x => if x == j then some i else b.took x }
      (fun w => ∃ v, out v ∧ CoversUnder (R.setting src) (st.applyAll acts) b v ∧
        w = v.atJoin (st.applyAll acts) b j i) := by
  intro T state w from_ covers
  have laws := know.laws
  have wf : ∀ p st, stateAt (R.symbolic src) (R.derives src) p = some st → st.WellFormed = true := know.states
  obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (FormsProof.state_made know.formed.1 state)
  obtain ⟨_, _, formedIn⟩ := FormsProof.formed_nexts know.formed state
  subst eq
  rw [into] at made formedIn
  simp only [transferRule] at made
  simp only [Into.formedIn, Bool.and_eq_true] at formedIn
  obtain ⟨each, joined⟩ := formedIn
  split at made
  case h_2 => cases made
  case h_1 fs sts hf hs =>
    rw [hf, hs] at joined
    replace joined : (joinFormed j fs sts && sts.all (·.knownRooted) &&
      sts.all (·.sameRoots (join _ j fs sts))) = true := joined
    obtain ⟨joined, same⟩ := Bool.and_eq_true_iff.1 joined
    replace joined : joinFormed j fs sts = true := (Bool.and_eq_true_iff.1 joined).1
    rw [Option.some.injEq] at made
    subst made
    have wfs : ∀ s ∈ sts, s.WellFormed = true := by
      intro s hs'
      obtain ⟨y, hy, eq⟩ := FormsProof.mapM_from inputs sts hs s hs'
      obtain ⟨s0, h0, rfl⟩ := Option.map_eq_some_iff.1 eq
      have one := List.all_eq_true.1 each y hy
      change ((stateAt (R.symbolic src) (R.derives src) y.1).map (·.actsFormed y.2)).getD true = true at one
      rw [h0] at one
      exact (Identities.acts_ok laws y.2 s0 (wf _ _ h0) one).2
    obtain ⟨t, eq, place⟩ := FormsProof.mapM_get inputs sts hs i _ input
    replace eq : (stateAt (R.symbolic src) (R.derives src) p).map (·.applyAll acts) = some t := eq
    rw [at_, Option.map_some, Option.some.injEq] at eq
    subst eq
    obtain ⟨u, hu, prev, rfl⟩ := from_
    have roots : ∀ r ver, (r, ver) ∈ (st.applyAll acts).roots →
        ∀ t ∈ liveInputs (R.setting src) sts, (t.2.rootVer r).isSome = true := by
      intro r ver mem t live
      have each := List.all_eq_true.1 same
      have here := (Bool.and_eq_true_iff.1 (each _ (List.mem_of_getElem? place))).2
      obtain ⟨x, found⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 here (r, ver) mem)
      exact List.all_eq_true.1 (Bool.and_eq_true_iff.1
        (each _ (List.mem_of_getElem? (JoinStages.mem_liveInputs live)))).1 (r, x) (mem_of_lookup _ found)
    exact PlacesNamed.joined laws joined wfs place roots (named u hu prev) covers

/-- Transport from the selected input across a header that already
covers its arrival. The current visit in Visits does not assume this. -/
def HeaderNames (R : Reader) (src : SourceProgram) (ms : List (Machine SourcePt)) : Prop :=
  ∀ s act q e eacts h est p acts st (a b : ArrivalAt (R.setting src)) (before out : SValuation → Prop),
    SymCode.into (R.symbolic src) q = .header e eacts h → R.stateAt src e = some est →
    ((p, acts) = (e, eacts) ∨ (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q) → R.stateAt src p = some st →
    R.Traced src s act ms p a before → ActsTaken (R.setting src) st acts a b before out →
    (∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) b v → PlacesNamed (st.applyAll acts) v b) →
    HoldsInState R src PlacesNamed q b (FromHeader (est.applyAll eacts) (st.applyAll acts) h b out)

theorem run_named {P : Prop} (know : FormalsApart.RunsKnown R src) (keep : ActsKeep R src ms)
    (live : RunKeeps R src s act ms (fun _ => WithNumbers.AtActivation act P))
    (headers : HeaderNames R src ms)
    (returns : ∀ p q (a b a1 a2 : ArrivalAt (R.setting src)) before args after,
      R.Traced src s act ms p a before →
      SymReturn (R.symbolic src) (R.derives src) p a before a1 args a2 q b after →
      R.CallEnded src s act ms p q a a1 args a2 →
      HoldsInState R src PlacesNamed p a before → HoldsInState R src PlacesNamed q b after) :
    RunKeeps R src s act ms (fun _ => PlacesNamed) := by
  constructor
  · intro p sig a into arrival _
    exact entry_holds know into arrival
  · intro p q a b before after trace step _ was
    cases step with
    | step _ _ _ _ _ _ _ _ into at_ taken => exact step_holds know keep trace into at_ taken was
    | invariant _ _ _ _ _ _ _ _ _ _ into at_ taken => exact invariant_holds know keep trace into at_ taken was
    | join _ j fork inputs i _ _ _ _ _ _ _ into input at_ taken =>
      exact joined_holds know into input at_
        (incoming_named keep trace (q := q) (.join j fork inputs i into input) at_ taken was)
    | headerEnter _ _ acts h st _ _ _ _ into at_ taken =>
      exact headers s act q p acts h st p acts st a _ before _ into at_ (.inl rfl) at_ trace taken
        (incoming_named keep trace (q := q) (.headerEnter h into) at_ taken was)
    | headerNext _ _ e acts eacts h st est _ _ _ _ into next entering at_ taken =>
      exact headers s act q e eacts h est p acts st a _ before _ into entering (.inr next) at_ trace taken
        (incoming_named keep trace (q := q) (.headerNext e eacts h into next) at_ taken was)
  · exact returns
  · intro p a b inputs trace settled valid took read was
    exact settled_holds know trace settled valid took read.read
      (fun st state v hv cv =>  (by obtain ⟨A, al⟩ := (traced_keeps live trace (List.suffix_refl _) st state v hv cv).2.1; exact ⟨A, al, fun _ h => nomatch h⟩)) was

end Kernel.DescribeProof.SavedPlaces
