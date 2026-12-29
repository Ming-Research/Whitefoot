import Whitefoot.DescribeProof.Returns.ObservationCalls
import Whitefoot.DescribeProof.Returns.ObservationEdges
import Whitefoot.DescribeProof.ReferentVersions.RunCases

/-!
# Read cuts along an activation

Only a completed earlier return supplies call facts. The header consumes
the actual outgoing run and can recover its own entering valuation.
-/

namespace Kernel.ReferentVersions

open StateProof FormsProof DescribeProof DescribeProof.FormalsApart DescribeProof.RootsMade

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed} {m : Machine SourcePt} {prior ms : List (Machine SourcePt)}
  {s : StrandId} {act : ActId} {g : SourceFn} {body : Body R.BodyTy} {p : SPt}
  {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}

private theorem observations_untouched {σ : StateSetting} {st : State σ} {v : SValuation}
    {row : List RowEntry} {a b : ArrivalAt σ}
    (before : AtFormals st v (Observations row a)) (kept : Untouched σ st v a b) :
    AtFormals st v (Observations row b) := by
  intro r d formal
  obtain ⟨ver, ty, h, root, entry, cap, value⟩ := before r d formal
  refine ⟨ver, ty, h, root, entry, cap, ?_⟩
  have same : captureContents a.store h = captureContents b.store h := by
    refine captureContents_agree h fun z mem => sameHeld_eq (List.all_eq_true.mp kept.1 z ?_)
    unfold coverPlaces
    exact List.mem_flatMap.mpr ⟨(r, ver), mem_of_lookup _ root, by simp [formal, cap, mem]⟩
  intro tracked e member param
  obtain ⟨agree, shapes⟩ := value tracked e member param
  constructor
  · intro q z cut
    rw [← agrees_entry b.store e h q z cut, ← same, agrees_entry a.store e h q z cut]
    exact agree q z cut
  · rintro base ks rfl y pre ne
    change ownedAt a.store base = ownedAt b.store base at same
    rw [← same]
    exact shapes base ks rfl y pre ne

theorem traced_observations (h : DescribePremises w permits src env start received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src start received) env) (so : DescribedSoFar (R := R) src env start received m prior)
    (row : FnRow R w src g body) (hg : g ∈ (R.source src).fns)
    (targets : ∀ history point arrival earlier, history <:+ m :: prior →
      R.Traced src s act history point arrival earlier → point.fn = g.name → ∀ q a1 args a2,
      R.CallEnded src s act history point q arrival a1 args a2 →
      ∀ pre post info st, SymCode.into (R.symbolic src) q = .continuation point pre info post →
      R.stateAt src point = some st → ActsTaken (R.setting src) st pre arrival a1 earlier args →
      ∀ params result v, args v → CoversUnder (R.setting src) (st.applyAll pre) a1 v →
      CallReturned (R.setting src) (st.applyAll pre) info v a1 a2 params result →
      ReturnArgs (R.setting src) (st.applyAll pre) info v params →
      TargetsBelow body.row (st.applyAll pre) info v a1)
    (trace : R.Traced src s act ms p a inputs) :
    ms <:+ m :: prior → p.fn = g.name → ∀ st, R.stateAt src p = some st →
      ∀ v, inputs v → CoversUnder (R.setting src) st a v → AtFormals st v (Observations body.row a) := by
  have know := runsKnown covered acceptedCodeFormed h.static
  induction trace with
  | entry ms p sig a into arrival at_ begins =>
    intro _ _ st state v _ cover
    have made := state_made know.formed.1 state
    rw [into] at made
    simp only [transfer, transferRule, Option.map_some, Option.some.injEq] at made
    subst st
    exact observations_entry know.laws arrival (entry_state know.laws arrival.1) cover
  | along ms p q a b inputs after earlier step run ih =>
    intro sub name T dest v given cover
    have before := (ReferencesSelect.step_fn know.reads step).trans name
    obtain ⟨foundBody, other, begins⟩ := traced_start h covered free so earlier sub hg before
    have sameBody := row.unique other
    subst foundBody
    obtain ⟨st, acts, mid, out, state, taken, goes⟩ := decompose_step step
    have acted := observations_prefix (rest := []) h row (begins st state) hg before
      (by rw [List.append_nil]; exact goes_listed h.reads state goes) taken (ih sub before st state)
    have stores : b.store = mid.store := by cases goes <;> rfl
    change AtFormals T v (fun r d (_ : (R.setting src).Ty) => ObservationAgreement body.row b.store r d)
    rw [stores]
    refine formals_step (Observations body.row mid) h.laws know.formed know.states state goes acted ?_ T dest v given cover
    intro e eacts hd est into enter edge target eq outputs
    rw [eq, outputs] at run
    intro u admitted raw
    exact observations_at_header covered h.laws h.sound h.accepts.headers know.formed know.states
      (states_once h.accepts h.reads h.laws) target into state enter edge acted run admitted raw
  | returned ms p q a b inputs after a1 args a2 earlier back ended ih =>
    intro sub name T state w given cover
    have before := (ReferencesSelect.return_fn know.reads back).trans name
    obtain ⟨foundBody, other, begins⟩ := traced_start h covered free so earlier sub hg before
    have sameBody := row.unique other
    subst foundBody
    obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.mp (state_made know.formed.1 state)
    obtain ⟨_, _, formed⟩ := FormsProof.formed_nexts know.formed state
    subst eq
    cases back with
    | mk _ _ pre post info st _ _ _ _ _ _ _ params result into at_ taken ret entry posts invs rest =>
      rw [into] at made formed
      simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
      simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formed
      subst made
      obtain ⟨listed, valid, call⟩ := call_transfer h.accepts h.reads into at_
      have first : (p, some st, pre ++ []) ∈ (R.symbolic src).transfers (R.derives src) := by
        rw [List.append_nil]
        exact listed
      have initial := begins st at_
      have acted := observations_prefix h row initial hg before first taken (ih sub before st at_)
      obtain ⟨_, ⟨v, hv, cov, _⟩, _⟩ := (unplaced_kept rest ⟨w, given⟩).1
      have S := initial.acts h.laws valid (known_along h hg first before).2 taken ⟨v, hv⟩
      have returned := observations_from_call (params := params) (result := result) (b := a2)
        (cuts := standardCuts body.row) (fun _ _ mem _ _ _ _ => mem) (standard_step S.apart)
        S h.laws (row.selected h hg first before) call acted (by
          intro u hu raw
          obtain ⟨done, values⟩ := ret u hu raw
          exact ⟨done, values, targets _ _ _ _ sub earlier before _ _ _ _ ended pre post info st into at_
            taken params result u hu raw done values⟩)
      obtain ⟨kept, place, _⟩ := (ret v hv cov).1.1
      have next := S.called h.laws call kept place
      have final := observations_prefix (rest := []) h row next hg before
        (by rw [List.append_nil]; exact post_listed into at_) rest returned
      have wf := acts_wellFormed h.laws next.wf.wellFormed formed.2
      exact (final w given (covers_down h.laws wf cover)).measures h.laws wf
  | later m ms p a inputs earlier ih =>
    intro sub
    exact ih ((List.suffix_cons _ _).trans sub)
  | settles m prior f a inputs earlier ready act settle valid took ih =>
    intro sub name st state v given cover
    obtain ⟨T, u, found, hu, first⟩ := know.covered _ _ _ (traced_run earlier)
    have eq := Option.some.inj (found.symm.trans state)
    subst T
    have old := covered_before h.laws (know.states _ _ state) first cover settle.1 settle.2.1 took
      (parameter_roots h.accepts h.reads h.laws state) (settle.2.2 st state u hu first)
    exact observations_untouched (ih sub name st state v given old) (settle.2.2 st state v given old)

end Kernel.ReferentVersions
