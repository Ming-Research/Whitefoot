module

public import Whitefoot.DescribeProof.Returns.ObservationAuxiliary

/-!
# Preservation of the physical window since entry

Only earlier returns in the trace supply a completed call. At joins
and loop headers the incoming store is unchanged, so it suffices to
recover an actual incoming valuation and its cover.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof FormsProof DescribeProof DescribeProof.FormalsApart DescribeProof.RootsMade

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed} {m : Machine SourcePt} {prior ms : List (Machine SourcePt)}
  {s : StrandId} {act : ActId} {g : SourceFn} {body : Body R.BodyTy} {p : SPt}
  {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}

/-- **A call keeps the words of a window** the row leaves alone, and the shapes above it:
nothing it writes covers the window (`ParentSafe.spares`, `support_passage`). -/
theorem called_physical (h : DescribePremises w permits src env start received) (covered : RunsCovered)
    (free : RaceFreeRuns (R.started src start received) env) (so : DescribedSoFar (R := R) src env start received m prior)
    (row : FnRow R w src g body) (hg : g ∈ (R.source src).fns) (name : p.fn = g.name) (within : ms <:+ m :: prior)
    {q : SPt} {a1 a2 : ArrivalAt (R.setting src)} {args : SValuation → Prop} {st : State (R.setting src)}
    {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {v : SValuation}
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    (ended : R.CallEnded src s act ms p q a a1 args a2)
    (into : SymCode.into (R.symbolic src) q = .continuation p pre info post) (state : R.stateAt src p = some st)
    (initial : RowStart (knownOf R src g) body act st a) (taken : ActsTaken (R.setting src) st pre a a1 inputs args)
    (given : args v) (cover : CoversUnder (R.setting src) (st.applyAll pre) a1 v)
    {view : (R.setting src).History}
    (returned : CallReturned (R.setting src) (st.applyAll pre) info v a1 { a2 with history := view } params result)
    (start_ : Physical R src g body act a) (physical : Physical R src g body act a1)
    (obs : AtFormals (st.applyAll pre) v (Observations body.row a1)) : Physical R src g body act a2 := by
  obtain ⟨listed, valid, call⟩ := call_transfer h.accepts h.reads into state
  have first : (p, some st, pre ++ []) ∈ (R.symbolic src).transfers (R.derives src) := by
    rw [List.append_nil]
    exact listed
  have S := initial.acts h.laws valid (known_along h hg first name).2 taken ⟨v, given⟩
  obtain ⟨kept, _, _⟩ := returned.1
  have entry := (unplaced_kept taken ⟨v, given⟩).2.1
  unfold Physical
  change a2.entry = a1.entry at kept
  rw [kept]
  intro r d known base ks saved c below safe
  have formal : (st.applyAll pre).formal? r = some d := by
    rw [Iterations.formal?_known S.wf.wellFormed r, S.knows, known]
  have cap := (S.saved r d known).symm.trans saved
  have off := safe.spares below h.laws call S (row.selected h hg first name) cover obs returned formal cap
  obtain ⟨parents, values⟩ := physical r d known base ks saved c below safe
  have change := (StateProof.CallWrites.returned_of (u := v) rfl rfl rfl returned).changed
  refine ⟨parents.change change off, ?_⟩
  intro j site
  have old := values j site
  rw [entry] at saved safe site
  have initialValue := (start_ r d known base ks saved c below safe).2 j site
  have same := support_passage h covered free so row hg name within ended into state given cover returned site
    initial taken obs formal cap (old.trans (by rw [entry]; exact initialValue.symm))
  exact same.symm.trans old

theorem traced_auxiliary (h : DescribePremises w permits src env start received) (covered : RunsCovered)
    (free : RaceFreeRuns (R.started src start received) env) (so : DescribedSoFar (R := R) src env start received m prior)
    (row : FnRow R w src g body) (hg : g ∈ (R.source src).fns)
    (targets : EarlierTargets R src g body)
    (trace : R.Traced src s act ms p a inputs) :
    ms <:+ m :: prior → p.fn = g.name → ∀ st, R.stateAt src p = some st →
      ∀ v, inputs v → CoversUnder (R.setting src) st a v →
        Physical R src g body act a ∧ AtFormals st v (Auxiliary R src body act a.entry a) := by
  have know := runsKnown covered acceptedCodeFormed h.static
  induction trace with
  | entry ms p sig a into arrival at_ begins =>
    intro _ _ st state v _ cover
    constructor
    · unfold Physical
      rw [arrival.2.1]
      intro r d known base ks saved c below safe
      exact ⟨fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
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
    have types := traced_entry_types h covered free so earlier sub hg before row
    have listed : (p, some st, acts ++ []) ∈ (R.symbolic src).transfers (R.derives src) := by
      rw [List.append_nil]
      exact goes_listed h.reads state goes
    have old := fun x hx cov => (ih sub before st state x hx cov).1
    have acted := physical_prefix h row (begins st state) types hg before listed taken old
    have reads := auxiliary_prefix h row (begins st state) types rfl hg before listed taken old
      (fun x hx cov => (ih sub before st state x hx cov).2)
    have entry := (unplaced_kept taken (goes_kept goes ⟨v, given⟩).1).2.1
    constructor
    · have formed := transfers_formed R src h.accepts h.reads _ _ _ (goes_listed h.reads state goes)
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
    have stores : b.store = mid.store := by cases goes <;> rfl
    have same := (goes_kept goes ⟨v, given⟩).2.1.trans entry
    change AtFormals T v (fun r d (_ : (R.setting src).Ty) =>
      CutsAgree (auxiliaryCuts (R.cells src) body act b.entry) body.row b.store r d)
    rw [stores, same]
    refine formals_step (Auxiliary R src body act a.entry mid) h.laws know.formed know.states state goes reads ?_
      T dest v given cover
    intro e eacts hd est into enter edge target eq outputs
    rw [eq, outputs] at run
    intro u admitted raw
    exact observations_at_header (covered R src h.accepts h.reads h.laws h.sound) h.laws know.formed know.states
      (states_once h.accepts h.reads h.laws) target into state enter edge reads run admitted raw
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
    | mk _ _ pre post info st _ _ _ _ _ _ _ params result view into at_ taken ret entry posts invs rest =>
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
      have oldPhysical := fun x hx raw => (ih sub before st at_ x hx raw).1
      have acted := auxiliary_prefix h row initial types rfl hg before first taken oldPhysical
        (fun x hx raw => (ih sub before st at_ x hx raw).2)
      have physical := physical_prefix h row initial types hg before first taken oldPhysical
      obtain ⟨_, ⟨v, hv, cov, _⟩, _⟩ := (unplaced_kept rest ⟨w, given⟩).1
      have S := initial.acts h.laws valid (known_along h hg first before).2 taken ⟨v, hv⟩
      have done := (ret v hv cov).1
      obtain ⟨kept, place, _⟩ := done.1
      have next := S.called (b := a2) h.laws call kept place
      have entry := (unplaced_kept taken ⟨v, hv⟩).2.1
      have passed : Physical R src g body act a2 := by
        obtain ⟨startState, x, found, hx, raw⟩ := know.covered _ _ _ (traced_run earlier)
        have eq := Option.some.inj (found.symm.trans at_)
        subst startState
        exact called_physical h covered free so row hg before sub ended into at_ initial taken hv cov done
          (oldPhysical x hx raw) (physical v hv cov) (auxiliary_standard (acted v hv cov))
      have types' : EntryTypes (R.cells src) a2.entry body act := by rw [kept, entry]; exact types
      have step := auxiliary_step S (physical v hv cov) passed entry kept
      have returned := observations_from_call (params := params) (result := result)
        (b := { a2 with history := view })
        (cuts := auxiliaryCuts (R.cells src) body act a.entry) (fun _ _ mem => .inl fun _ _ _ _ => mem)
        step S h.laws (row.selected h hg first before) call acted (by
          intro u hu raw
          obtain ⟨completed, values⟩ := ret u hu raw
          exact ⟨completed, values, targets _ _ _ (traced_run earlier) before _ pre info post st _ _
            into at_ taken u hu raw⟩)
      have wf := acts_wellFormed h.laws next.wf.wellFormed formed.2
      have raw := covers_down h.laws wf cover
      have final := physical_prefix (rest := []) h row next types' hg before
        (by rw [List.append_nil]; exact post_listed into at_) rest (fun _ _ _ => passed)
      have reads := auxiliary_prefix (rest := []) h row next types' (kept.trans entry) hg before
        (by rw [List.append_nil]; exact post_listed into at_) rest (fun _ _ _ => passed)
        (fun u from_ raw => returned u from_ raw.1 raw.2.1)
      refine ⟨final w given raw, ?_⟩
      rw [((unplaced_kept rest ⟨w, given⟩).2.1.trans (kept.trans entry))]
      exact (reads w given raw).measures h.laws wf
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
    obtain ⟨physical, obs⟩ := ih sub name st state v given old
    have kept := settle.2.2 st state v given old
    refine ⟨physical.untouched h state (begins st state) old (auxiliary_standard obs) settle.1 kept, ?_⟩
    rw [settle.1]
    exact observations_untouched obs kept

end Kernel.ReferentVersions
