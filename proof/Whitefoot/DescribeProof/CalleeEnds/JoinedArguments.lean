module

public import Whitefoot.DescribeProof.StartsPrecede
public import Whitefoot.DescribeProof.CalleeEnds.Arguments
public import Whitefoot.DescribeProof.InPlaceCalls

/-!
# Recovering a child's arguments at its join (#2189)

At phase 5 the continuation evaluates nothing. Its valuation therefore
reads each argument in the state where StartedHold still relates the
argument name to the value passed at launch.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open FramesAlike ClauseReads StateProof _root_.Kernel.DescribeProof.Formed

variable {R : Reader} {src : SourceProgram} {made launch : Machine SourcePt}
  {prior earlier launchPrior : List (Machine SourcePt)} {s : StrandId} {act : ActId}
  {g caller : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
  {dest : Place} {next : SourcePt} {q : SPt} {before after acts : List (Act (R.setting src))}
  {info original : CallInfo (R.setting src)} {st : State (R.setting src)} {inputs args : SValuation → Prop}
  {a1 : ArrivalAt (R.setting src)} {params : List (RootEntry (R.setting src).toRelSetting)}
  {passed : List (String × Held)}

theorem join_no_acts (reads : R.Reads src) (calls : made.CallsOrLaunch (R.code src))
    (row : CallRow R src prior s act made earlier g strand store events (.joinOne dest next))
    (at_ : ArgumentsAt R src made earlier s g q before info after st inputs a1 args) :
    before = [] ∧ info.refs = [] := by
  have phase := ready_sourcePhase calls row.ready
  refine ⟨?_, joined_passes_none reads phase at_.into row.row⟩
  have five : g.point.phase = 5 := own_execRow_finishes strand.reach (joinOne_phase (R.code src) g.point g.act) row.row
  have atFive : (SPt.of g.point).phase = 5 := by simp [SPt.of, memberReturnPhase, phase, five]
  obtain ⟨_, _, e, he, point, actions, _⟩ := InPlaceCalls.continuation_edge reads at_.into
  obtain ⟨here, _, plain⟩ := edge_from he
  rw [SPt.of_plain plain] at point
  obtain ⟨_, stands⟩ := InPlaceCalls.edge_stands here
  rw [point] at atFive
  exact actions.trans (EntryCalls.symEdges_joined stands atFive e here).2

theorem launch_names (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (started : R.StartRow src (made :: earlier) s g.readAct launch launchPrior caller passed acts original)
    {base : State (R.setting src)} {v : SValuation} {actual : List (RootEntry (R.setting src).toRelSetting)}
    (given : ReturnArgs (R.setting src) base original v actual)
    (listed : ∀ e ∈ actual, (e.name, e.held) ∈ passed) :
    ∀ y x, (y, x) ∈ original.values → ∃ h, (y, h) ∈ passed := by
  obtain ⟨f, _, edge, live, _, began⟩ := StartsPrecede.start_listed accepts reads laws started.given
  obtain ⟨_, _, _, _, _, _, _, read⟩ := (start_edge (live_at _ _ _ f live).1 began).read
  intro y x mem
  obtain ⟨ty, param, _⟩ := start_values read mem
  rw [← given.1] at param
  obtain ⟨e, he, eq⟩ := List.mem_map.1 param
  rw [← (Prod.mk.inj eq).1]
  exact ⟨_, listed e he⟩

theorem joined_arguments (covered : StepStaysCovered) (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) (sound : DerivesSound (R.setting src) (R.derives src))
    (calls : made.CallsOrLaunch (R.code src))
    (row : CallRow R src prior s act made earlier g strand store events (.joinOne dest next))
    (at_ : ArgumentsAt R src made earlier s g q before info after st inputs a1 args)
    (given : ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      ReturnArgs (R.setting src) (st.applyAll before) info v params)
    (started : R.StartRow src (made :: earlier) s g.readAct launch launchPrior caller passed acts original)
    (reach : Reader.InReach (made :: earlier) s g.readAct launchPrior (SPt.of caller.point))
    (values : original.values = info.values)
    (names : ∀ y x, (y, x) ∈ original.values → ∃ h, (y, h) ∈ passed) :
    (∃ v, args v ∧ ReturnArgs (R.setting src) (st.applyAll before) info v params) ∧
    (∀ e ∈ params, (e.name, e.held) ∈ passed) ∧
    (∀ e ∈ params, ((R.setting src).referent e.ty).isSome ≠ true) ∧
    ∀ e ∈ params, ∀ u z, HeldAgree u z e.held := by
  obtain ⟨rfl, none_⟩ := join_no_acts reads calls row at_
  have saved := at_.started _ _ _ _ _ _ started reach
  have code := acceptedCodeFormed R src accepts reads
  have formed := continuation_formed code at_.into at_.state
  have taken := at_.taken
  cases taken
  obtain ⟨base, v, state, hv, cover, _⟩ := covered _ _ _ _ _ _ laws sound accepts.headers code (traced_run at_.traced)
  cases Option.some.inj (state.symm.trans at_.state)
  have actual := given v hv cover
  refine ⟨⟨v, hv, actual⟩, ?_, joined_no_reference (Bool.and_eq_true_iff.1 formed).1 actual none_, ?_⟩
  · intro e he
    rcases (actual.2.2 e he).2 with ⟨x, _, look, _, content, _⟩ | ⟨_, _, look, _⟩
    · have named := StateProof.mem_of_lookup _ look
      rw [← values] at named
      obtain ⟨a, sent⟩ := names _ _ named
      have eq := Option.some.inj ((saved _ _ _ named sent _ at_.state v hv).symm.trans content)
      exact eq ▸ sent
    · rw [none_] at look
      cases look
  · intro e he u z
    rcases (actual.2.2 e he).2 with ⟨_, _, _, held, _⟩ | ⟨_, _, look, _⟩
    · rw [held]
      intro p hp
      cases hp
    · rw [none_] at look
      cases look

theorem joined_arrived {first : Machine SourcePt} {f : Frame SourcePt} {sig : EntrySig (R.setting src)}
    (bound : EntryRows.Bound first store f.act passed) (own : f.readAct = f.act)
    (entered : EntryFrame.Entered sig info) (plain : ∀ p ∈ sig.params, referentBinding p.1 = none)
    {v : SValuation} (actual : ReturnArgs (R.setting src) st info v params)
    (mem : ∀ e ∈ params, (e.name, e.held) ∈ passed)
    (none_ : ∀ e ∈ params, ((R.setting src).referent e.ty).isSome ≠ true) :
    EntryFrame.Arrived params sig (arrivalRead (R.setting src) (R.history src) referentBinding none s f first) := by
  refine ⟨rfl, fun e he => ?_, fun e he ty ref => False.elim (none_ e he (by rw [ref]; rfl))⟩
  obtain ⟨flag, listed⟩ := entered.listed actual he
  refine ⟨Place.binding f.act e.name, ?_, ?_, fun ref => False.elim (none_ e he ref)⟩
  · change placesAt first.store [] f.readAct referentBinding e.name = _
    rw [own]
    exact EntryRows.parameter_place (plain _ listed)
  · change first.store.get? _ = _
    rw [bound.stored]
    exact bindArgs_lookup store f.act passed bound.distinct (mem e he)

end Kernel.DescribeProof.CalleeEnds
