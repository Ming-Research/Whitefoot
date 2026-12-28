import Whitefoot.DescribeProof.SavedPlaces.Covered
import Whitefoot.DescribeProof.SavedPlaces.Rows
import Whitefoot.DescribeProof.SavedPlaces.Runs

/-!
# A call and its continuation [STATE-6]

The argument list and the continuation are separate transfers. Only
the bindings cross between them. The result starts with no known
target. A table substitution needs a comparison of its own only if
it actually adds version nodes after the row writes.
-/

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Extend HeldReferences

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {env : Env} {start : EntryStart}

def NamesStep (R : Reader) (src : SourceProgram) : Prop :=
  ∀ p S pre act post, (p, some S, pre ++ act :: post) ∈ (R.symbolic src).transfers (R.derives src) →
    NamesAct (S.applyAll pre) act

theorem transfer_saved (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (types : TypesStep R src) (step : NamesStep R src)
    {p : SPt} {S : State (R.setting src)} {acts : List (Act (R.setting src))}
    (mem : (p, some S, acts) ∈ (R.symbolic src).transfers (R.derives src))
    (wf : S.WellFormed = true) {a b : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop}
    (taken : ActsTaken (R.setting src) S acts a b inputs out)
    (initial : ∀ v, inputs v → CoversUnder (R.setting src) S a v → SavedAt S v a) :
    ∀ w, out w → CoversUnder (R.setting src) (S.applyAll acts) b w → SavedAt (S.applyAll acts) w b := by
  intro w hw cw
  obtain ⟨_, _, ⟨A, al, _⟩, saved⟩ := named_with_prefix (post := []) know accepts types
    (by rw [List.append_nil]; exact mem) wf (fun xs op ys eq => step p S xs op ys (eq ▸ mem)) taken initial w hw cw
  exact ⟨⟨A, al⟩, saved.captured, saved.typed.1, saved.named.1⟩

def WindowNames (R : Reader) (src : SourceProgram) : Prop :=
  let σ := R.setting src
  ∀ (S : State σ) (info : CallInfo σ) (a b : ArrivalAt σ) v w params result A,
    callValued σ S info ≠ callWritten σ S info →
    S.WellFormed = true → info.formedIn S = true →
    CoversUnder σ S a v → CallReturned σ S info v a b params result →
    ReturnArgs σ S info v params → ResultEntry σ info result →
    CoversUnder σ (callContinuation σ S info) b w → KeepsInputs S v w → CallInputs S info b w →
    Alive σ S v a A → ValidBefore S a b → Survives True S v a b A → PlacesNamed S v a →
    PlacesNamed (callContinuation σ S info) w b

theorem return_named (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (ways : KeepsWays R src env start m prior) (types : TypesStep R src) (step : NamesStep R src)
    (validity : ReturningValidity R src (m :: prior)) (resume : ReturningEmptyTags R src (m :: prior))
    (windows : WindowNames R src) {s : StrandId} {act : ActId}
    (live : RunKeeps R src s act (m :: prior) (fun _ => AtActivation act True))
    (p q : SPt) (a b a1 a2 : ArrivalAt (R.setting src)) (inputs args out : SValuation → Prop)
    (trace : R.Traced src s act (m :: prior) p a inputs)
    (back : SymReturn (R.symbolic src) (R.derives src) p a inputs a1 args a2 q b out)
    (ended : R.CallEnded src s act (m :: prior) p q a a1 args a2)
    (ih : HoldsInState R src PlacesNamed p a inputs) : HoldsInState R src PlacesNamed q b out := by
  intro T state w hw cw
  have laws := know.laws
  have actual := back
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
      (transfer_saved know accepts types step (continuation_listed into at_) called rest ?_ w hw before).named
    intro u hu cu
    obtain ⟨v, hv, cv, keeps⟩ := hu.1
    have point := traced_keeps live trace (List.suffix_refl _) S at_
    have listed := (call_transfer know accepts into at_).1
    have saved := transfer_saved know accepts types step listed wf taken
      (fun x hx cx => saved_at know at_ cx (point x hx cx).2 (ih S at_ x hx cx)) v hv cv
    have named := saved.named
    have startAt : AtPoint True (S.applyAll pre) v a1 := ⟨saved.alive, fun _ => saved.typed⟩
    obtain ⟨A, al, kept⟩ := survives_call ways trace actual ended into at_ hv cv startAt
    obtain ⟨callBack, given⟩ := returned v hv cv
    have valid := validity s act p q a a1 args a2 ended pre info post S into at_ inputs trace taken v hv cv
    refine ⟨?_, captured_call laws grown call keeps saved.captured callBack.1.1 callBack.1.2.1,
      typed_call laws grown call keeps (kept.typed al callBack.1.2.1 valid trivial), ?_⟩
    · by_cases refs : info.refs = []
      · exact ⟨A, resume_values laws grown call refs callBack cv al valid keeps cu⟩
      have empty := resume s act p q a a1 args a2 ended pre info post S into at_ inputs trace taken refs valid
        params result v u A hv callBack given entry cv al keeps hu cu
      have restored := restore_places grown cv al callBack.1.1 callBack.1.2.1 valid kept empty
        (fun r x z g root place before still content =>
          (ways.returns s act p q a a1 a2 b inputs args out trace actual ended pre info post S into at_
            v hv cv r x z g root place before still content).2.2)
      exact ⟨_, alive_call laws grown call keeps (cu.1.trans (callBack.1.2.2.1.trans cv.1.symm))
        (cu.2.1.trans (callBack.1.2.1.trans cv.2.1.symm)) restored⟩
    · by_cases row : callValued (R.setting src) (S.applyAll pre) info = callWritten (R.setting src) (S.applyAll pre) info
      · exact named.row laws grown call cv callBack cu keeps hu.2.2 row al valid kept trivial
      exact windows _ info a1 a2 v u params result A row grown call cv callBack given entry cu keeps hu.2.2
        al valid kept named

/-- A previously visited header has coverage. Recover the live input
from the transfer ending there and use the actual summary choices.
Only the returning case needs the capacity comparison. -/
theorem header_names (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (types : TypesStep R src) (growth : GrowthInputs R src (m :: prior))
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
  obtain ⟨A, alive⟩ := (incoming_points know accepts (fun _ => types) transfer state taken start v hv cover).1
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
    have room := growth s act q p e acts eacts h st est a b before out into next entering state trace taken v hv cover
    exact covered_header laws (R.derives src) arrived formedH own empty
      (List.all_eq_true.1 describes _ (List.mem_cons_of_mem _ mem)) (.inr stays) cover inputs
      (.inr ⟨stay, mem, room⟩) summary covers alive (named v hv cover)

/-- Supply both visits with the invariant at the end of the actual
transfer, before choosing any valuation for the new header. -/
theorem inputs_named (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (ways : KeepsWays R src env start m prior) (types : TypesStep R src) (step : NamesStep R src)
    (validity : ReturningValidity R src (m :: prior)) (resume : ReturningEmptyTags R src (m :: prior))
    (windows : WindowNames R src) (common : JoinRoots R src) (growth : GrowthInputs R src (m :: prior))
    (live : ∀ s act, RunKeeps R src s act (m :: prior) (fun _ => AtActivation act True)) :
    NamedInputs R src m prior := by
  have keep := actsKeep_of know accepts types live step
  refine namedInputs_of keep fun s act => run_named know keep (live s act) common (header_names know accepts types growth live) ?_
  exact return_named know accepts ways types step validity resume windows (live s act)

end Kernel.DescribeProof.SavedPlaces
