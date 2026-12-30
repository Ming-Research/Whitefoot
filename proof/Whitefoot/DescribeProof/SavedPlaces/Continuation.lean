import Whitefoot.DescribeProof.SavedPlaces.Covered
import Whitefoot.DescribeProof.SavedPlaces.Rows
import Whitefoot.DescribeProof.SavedPlaces.Runs

/-!
# A call and its continuation [STATE-6]

The argument list and the continuation are separate transfers. Only
the bindings cross between them. The result starts with no known
target.
-/

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Extend HeldReferences

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {env : Env} {start : EntryStart}

def NamesStep (R : Reader) (src : SourceProgram) : Prop :=
  ∀ p S pre act post, (p, some S, pre ++ act :: post) ∈ (R.symbolic src).transfers (R.derives src) →
    NamesAct (S.applyAll pre) act

theorem transfer_saved (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (plain : R.NoLengthReferences src ∧ R.NoEntrySelections src) (types : TypesStep R src) (step : NamesStep R src)
    {p : SPt} {S : State (R.setting src)} {acts : List (Act (R.setting src))}
    (mem : (p, some S, acts) ∈ (R.symbolic src).transfers (R.derives src))
    (wf : S.WellFormed = true) {a b : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop}
    (taken : ActsTaken (R.setting src) S acts a b inputs out)
    (initial : ∀ v, inputs v → CoversUnder (R.setting src) S a v → SavedAt S v a) :
    ∀ w, out w → CoversUnder (R.setting src) (S.applyAll acts) b w → SavedAt (S.applyAll acts) w b := by
  intro w hw cw
  obtain ⟨_, _, ⟨A, al, _⟩, saved⟩ := named_with_prefix (post := []) know accepts plain types
    (by rw [List.append_nil]; exact mem) wf (fun xs op ys eq => step p S xs op ys (eq ▸ mem)) taken initial w hw cw
  exact ⟨⟨A, al⟩, saved.captured, saved.typed.1, saved.named.1⟩

theorem return_named (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
<<<<<<< HEAD
    (returns : ReturnsKeep R src (m :: prior)) (sources : ArgumentsHeld R src (m :: prior))
    (plain : R.NoLengthReferences src ∧ R.NoEntrySelections src)
=======
    (ways : KeepsWays R src env start m prior) (sources : ArgumentsHeld R src (m :: prior))
    (plain : R.NoLengthReferences src)
>>>>>>> 6b9fa4a86e5dd85980b187bfd0439491ba775460
    (types : TypesStep R src) (step : NamesStep R src)
    (validity : ReturningValidity R src (m :: prior)) (resume : ReturningEmptyTags R src (m :: prior))
    {s : StrandId} {act : ActId}
    (live : RunKeeps R src s act (m :: prior) (fun _ => AtActivation act True))
    (p q : SPt) (a b a1 a2 : ArrivalAt (R.setting src)) (inputs args out : SValuation → Prop)
    (trace : R.Traced src s act (m :: prior) p a inputs)
    (back : SymReturn (R.symbolic src) (R.derives src) p a inputs a1 args a2 q b out)
    (ended : R.CallEnded src s act (m :: prior) p q a a1 args a2)
    (ih : HoldsInState R src PlacesNamed p a inputs) : HoldsInState R src PlacesNamed q b out := by
  intro T state w hw cw
  have laws := know.laws
  obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (FormsProof.state_made know.formed.1 state)
  have formed := FormalsApart.formed_nexts know.formed state
  subst eq
  cases back with
  | mk _ _ pre post info S _ _ _ _ _ _ _ params result into at_ taken returned entry _ _ rest =>
    rw [into] at made formed
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formed
    subst made
    obtain ⟨⟨ok, call⟩, after⟩ := formed
    have wf := know.states p S at_
    have grown := (Identities.acts_ok laws pre S wf ok).2
    have called := ((transfersExtend _ (R.derives src) laws).2.2.2.2.1 _ info grown call).2
    have well := (Identities.acts_ok laws post _ called after).2
    have more := readMeasures_more laws (wellFormed_iff.1 well)
    have before := FormsProof.covers_down laws well cw
    refine PlacesNamed.quiet well more.wf.wellFormed more.quiet (fun _ _ => rfl) rfl rfl
      (transfer_saved know accepts plain types step (continuation_listed into at_) called rest ?_ w hw before).named
    intro u hu cu
    obtain ⟨v, hv, cv, keeps⟩ := hu.1
    have point := traced_keeps live trace (List.suffix_refl _) S at_
    have listed := (call_transfer accepts know.reads into at_).1
    have saved := transfer_saved know accepts plain types step listed wf taken
      (fun x hx cx => saved_at know at_ cx (point x hx cx).2 (ih S at_ x hx cx)) v hv cv
    have named := saved.named
    have startAt : AtPoint True (S.applyAll pre) v a1 := ⟨saved.alive, fun _ => saved.typed⟩
    have binding : ∀ r, referentBinding r = none → a1.place r = some (Place.binding act r) :=
      fun _ own => call_binding know.reads ended into taken ⟨v, hv, cv⟩ own
    obtain ⟨callBack, given⟩ := returned v hv cv
<<<<<<< HEAD
    obtain ⟨A, al, written⟩ := call_written know accepts plain into at_ taken (fun u hu cu => (point u hu cu).2.1) hv cv
      callBack (sources s act p q a a1 args a2 ended pre info post S into at_ inputs trace taken v hv cv)
    have kept := survives_call returns trace ended into at_ taken returned hv cv binding al written startAt.2
=======
    obtain ⟨A, al, written⟩ := call_written know accepts plain into at_ taken
      (fun x hx cx => (saved_at know at_ cx (point x hx cx).2 (ih S at_ x hx cx)).alive) hv cv
      callBack (sources s act p q a a1 args a2 ended pre info post S into at_ inputs trace taken v hv cv)
    have kept := survives_call (.of_ways ways) trace ended into at_ taken returned hv cv binding al written startAt.2
    have above : ReturnedHeads (S.applyAll pre) v a1 a2 := by
      intro r x z g root formal own place before still content
      obtain rfl := Option.some.inj (place.symm.trans (binding r own))
      exact (ways.returns s act p q a a1 a2 inputs args trace ended pre info post S into at_ taken params result
        returned v hv cv r x g root place ((ordinary_held cv root formal place).1.trans content) before still content).2.2
>>>>>>> 6b9fa4a86e5dd85980b187bfd0439491ba775460
    have valid := validity s act p q a a1 args a2 ended pre info post S into at_ inputs trace taken v hv cv
    refine ⟨?_, captured_call laws grown call keeps saved.captured callBack.1.1 callBack.1.2.1,
      typed_call laws grown call keeps (kept.typed cv al callBack.1.2.1 valid trivial), ?_⟩
    · have empty := resume s act p q a a1 args a2 ended pre info post S into at_ inputs trace taken
        params result v u A hv callBack given entry cv al keeps hu cu
      have restored := restore_places grown cv al callBack.1.1 callBack.1.2.1 valid kept empty
<<<<<<< HEAD
        (fun r x z g root formal own place before still content => by
          obtain rfl := Option.some.inj (place.symm.trans (binding r own))
          exact (returns s act p q a a1 args a2 ended pre info post S into at_ inputs trace taken params result returned
            v A hv cv al written r x g root place ((ordinary_held cv root formal place).1.trans content)
            before still content).2)
=======
        (fun r x z g root formal own place before still content y hy d over ne =>
          (above r x z g root formal own place before still content y hy d over ne).tag)
>>>>>>> 6b9fa4a86e5dd85980b187bfd0439491ba775460
      exact ⟨_, alive_call laws grown call keeps (cu.1.trans (callBack.1.2.2.1.trans cv.1.symm))
        (cu.2.1.trans (callBack.1.2.1.trans cv.2.1.symm)) restored⟩
    · exact named.call laws grown call cv callBack cu keeps hu.2.2 al valid kept trivial above

/-- A previously visited header has coverage. Recover the live input
from the transfer ending there and use the actual summary choices. -/
theorem header_names (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (plain : R.NoLengthReferences src ∧ R.NoEntrySelections src) (types : TypesStep R src)
    (live : ∀ s act, RunKeeps R src s act (m :: prior) (fun _ => AtActivation act True)) :
    HeaderNames R src (m :: prior) := by
  intro s act q e eacts h est p acts st a b before out into entering input state trace taken named
    T target w from_ covers
  have laws := know.laws
  have listed := RootsLive.into_listed know.reads into fun eq => by cases eq
  have empty := (RootsLive.header_shape know.reads listed).2
  obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (FormsProof.state_made know.formed.1 target)
  obtain ⟨back, _⟩ := FormsProof.formed_into know.formed target
  obtain ⟨nexts, among, formedIn⟩ := FormsProof.formed_nexts know.formed target
  subst eq
  rw [into] at made formedIn
  have atE : stateAt (R.symbolic src) (R.derives src) e = some est := entering
  simp only [transferRule, atE, Option.map_some, Option.some.injEq] at made
  simp only [Into.formedIn, atE, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
  subst made
  obtain ⟨⟨⟨ok, formedH⟩, _⟩, ⟨_, own, kept, describes⟩, stay⟩ := formedIn
  have wf := (Identities.acts_ok laws eacts est (know.states e est entering) ok).2
  obtain ⟨v, hv, cover, keeps, summary, values⟩ := from_
  have inputs : HeaderInputs (R.setting src) (est.applyAll eacts) h b v w :=
    ⟨keeps, covers.1, covers.2.1, values⟩
  have transfer : Formed.TransfersInto (R.symbolic src) p acts q := by
    rcases input with eq | next
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact .headerEnter h into
    exact .headerNext e eacts h into next
  have start : HoldsInState R src (AtPoint True) p a before :=
    fun S hs u hu cu => (traced_keeps (live s act) trace (List.suffix_refl _) S hs u hu cu).2
  obtain ⟨A, alive⟩ := (incoming_points know accepts plain (fun _ => types) transfer state taken start v hv cover).1
  rcases input with eq | next
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    obtain rfl := Option.some.inj (state.symm.trans entering)
    exact covered_header laws (R.derives src) (ClauseReads.Arrived.self wf h) formedH own empty
      (List.all_eq_true.1 describes _ List.mem_cons_self) (.inl rfl) cover inputs (.inl rfl)
      summary covers alive (named v hv cover)
  · have mem := among p acts st next state
    have stays := List.all_eq_true.1 kept _ mem
    have wi := (Identities.acts_ok laws acts st (know.states p st state) (back _ _ next st state)).2
    have arrived := ClauseReads.Arrived.next laws wf wi formedH mem stays stay
    exact covered_header laws (R.derives src) arrived formedH own empty
      (List.all_eq_true.1 describes _ (List.mem_cons_of_mem _ mem)) (.inr stays) cover inputs
      (.inr ⟨stay, mem⟩) summary covers alive (named v hv cover)

/-- Supply both visits with the invariant at the end of the actual
transfer, before choosing any valuation for the new header. -/
theorem inputs_named (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
<<<<<<< HEAD
    (returns : ReturnsKeep R src (m :: prior)) (sources : ArgumentsHeld R src (m :: prior))
    (plain : R.NoLengthReferences src ∧ R.NoEntrySelections src)
=======
    (ways : KeepsWays R src env start m prior) (sources : ArgumentsHeld R src (m :: prior))
    (plain : R.NoLengthReferences src)
>>>>>>> 6b9fa4a86e5dd85980b187bfd0439491ba775460
    (types : TypesStep R src) (step : NamesStep R src)
    (validity : ReturningValidity R src (m :: prior)) (resume : ReturningEmptyTags R src (m :: prior))
    (live : ∀ s act, RunKeeps R src s act (m :: prior) (fun _ => AtActivation act True)) :
    NamedInputs R src m prior := by
  have keep := actsKeep_of know accepts plain types live step
  refine namedInputs_of keep fun s act =>
    run_named know keep (live s act) (header_names know accepts plain types live) ?_
<<<<<<< HEAD
  exact return_named know accepts returns sources plain types step validity resume (live s act)
=======
  exact return_named know accepts ways sources plain types step validity resume (live s act)
>>>>>>> 6b9fa4a86e5dd85980b187bfd0439491ba775460

end Kernel.DescribeProof.SavedPlaces
