import Whitefoot.DescribeProof.Returns.ObservationPhysical

/-!
# Preservation of the physical window since entry

Only earlier returns in the trace supply a completed call. At joins
and loop headers the incoming store is unchanged, so it suffices to
recover an actual incoming valuation and its cover.
-/

namespace Kernel.ReferentVersions

open StateProof FormsProof DescribeProof DescribeProof.FormalsApart DescribeProof.RootsMade

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed} {m : Machine SourcePt} {prior ms : List (Machine SourcePt)}
  {s : StrandId} {act : ActId} {g : SourceFn} {body : Body R.BodyTy} {p : SPt}
  {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}

theorem traced_physical (h : DescribePremises w permits src env start received) (covered : StepStaysCovered)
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
      ∀ v, inputs v → CoversUnder (R.setting src) st a v → Physical R src g body act a := by
  have know := runsKnown covered acceptedCodeFormed h.static
  induction trace with
  | entry ms p sig a into arrival at_ begins =>
    intro _ _ _ _ _ _ _
    unfold Physical
    rw [arrival.2.1]
    intro r d known base ks saved c below safe
    exact ⟨fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
  | along ms p q a b inputs after earlier step run ih =>
    intro sub name T dest v given cover
    have before := (ReferencesSelect.step_fn know.reads step).trans name
    obtain ⟨foundBody, other, begins⟩ := traced_start h covered free so earlier sub hg before
    have sameBody := row.unique other
    subst foundBody
    obtain ⟨st, acts, mid, out, state, taken, goes⟩ := decompose_step step
    have types := traced_entry_types h covered free so earlier sub hg before row
    have acted := physical_prefix (rest := []) h row (begins st state) types hg before
      (by rw [List.append_nil]; exact goes_listed h.reads state goes) taken (ih sub before st state)
    have formed := transfers_formed R src h.accepts h.reads _ _ _ (goes_listed h.reads state goes)
    cases goes with
    | step into =>
      obtain ⟨_, made, eq⟩ := Option.map_eq_some_iff.mp (state_made know.formed.1 dest)
      rw [into] at made
      simp only [transferRule, state, Option.map_some, Option.some.injEq] at made
      subst eq
      subst made
      exact acted v given (covers_down h.laws (acts_wellFormed h.laws (know.states _ _ state) formed) cover)
    | join | headerEnter | headerNext | invariant =>
      obtain ⟨u, hu, raw, _⟩ := given
      exact acted u hu raw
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
      have types := traced_entry_types h covered free so earlier sub hg before row
      have priorObs := traced_observations h covered free so row hg targets earlier sub before st at_
      have acted := observations_prefix h row initial hg before first taken priorObs
      have physical := physical_prefix h row initial types hg before first taken (ih sub before st at_)
      obtain ⟨_, ⟨v, hv, cov, _⟩, _⟩ := (unplaced_kept rest ⟨w, given⟩).1
      have S := initial.acts h.laws valid (known_along h hg first before).2 taken ⟨v, hv⟩
      have done := (ret v hv cov).1
      obtain ⟨kept, place, _⟩ := done.1
      have next := S.called h.laws call kept place
      have entry := (unplaced_kept taken ⟨v, hv⟩).2.1
      have passed : Physical R src g body act a2 := by
        unfold Physical
        rw [kept]
        intro r d known base ks saved c below safe
        have formal : (st.applyAll pre).formal? r = some d := by
          rw [Iterations.formal?_known S.wf.wellFormed r, S.knows, known]
        have cap := (S.saved r d known).symm.trans saved
        have obs := acted v hv cov
        have off := safe.spares below h.laws call S (row.selected h hg first before) cov obs done formal cap
        obtain ⟨parents, values⟩ := physical v hv cov r d known base ks saved c below safe
        have change := (StateProof.CallWrites.returned_of (u := v) rfl rfl rfl done).changed
        refine ⟨parents.change change off, ?_⟩
        intro j site
        have old := values j site
        rw [entry] at saved safe site
        obtain ⟨startState, x, found, hx, raw⟩ := know.covered _ _ _ (traced_run earlier)
        have eq := Option.some.inj (found.symm.trans at_)
        subst startState
        have initialValue := (ih sub before st at_ x hx raw r d known base ks saved c below safe).2 j site
        have same := support_passage h covered free so row hg before sub ended into at_ hv cov done site
          initial taken obs formal cap (old.trans (by rw [entry]; exact initialValue.symm))
        exact same.symm.trans old
      have types' : EntryTypes (R.cells src) a2.entry body act := by rw [kept, entry]; exact types
      have final := physical_prefix (rest := []) h row next types' hg before
        (by rw [List.append_nil]; exact post_listed into at_) rest (fun _ _ _ => passed)
      have wf := acts_wellFormed h.laws next.wf.wellFormed formed.2
      exact final w given (covers_down h.laws wf cover)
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
    obtain ⟨foundBody, other, begins⟩ := traced_start h covered free so earlier sub hg name
    have sameBody := row.unique other
    subst foundBody
    have obs := traced_observations h covered free so row hg targets earlier sub name st state v given old
    exact (ih sub name st state v given old).untouched h state (begins st state) old obs settle.1
      (settle.2.2 st state v given old)

end Kernel.ReferentVersions
