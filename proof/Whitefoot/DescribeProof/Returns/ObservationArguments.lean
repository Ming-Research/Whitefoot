module

public import Whitefoot.DescribeProof.ReferentVersions.RunCases
public import Whitefoot.DescribeProof.Returns.ObservationActs
public import Whitefoot.DescribeProof.Returns.Statements
public import Whitefoot.DescribeProof.Returns.Typed

/-!
# The caller's row at the evaluated arguments

Use the activation that reached the calling point, including its entry
bindings. The comparison at that point is transported past just the
argument acts. Attribution only needs the particular listed write.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

/-- The caller at the argument arrival. The continuation and the
callee's frame play no part in identifying the caller's observations. -/
structure ObservationCall (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) where
  s : StrandId
  f : Frame SourcePt
  made : Machine SourcePt
  earlier : List (Machine SourcePt)
  g : Frame SourcePt
  strand : Strand SourcePt
  store : Store
  events : List RowEvent
  control : Control SourcePt
  q : SPt
  before : List (Act (R.setting src))
  info : CallInfo (R.setting src)
  after : List (Act (R.setting src))
  st : State (R.setting src)
  inputs : SValuation → Prop
  a1 : ArrivalAt (R.setting src)
  args : SValuation → Prop
  row : CallRow R src prior s f.readAct made earlier g strand store events control
  at_ : ArgumentsAt R src made earlier s g q before info after st inputs a1 args

def ObservationCall.state {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (b : ObservationCall R src m prior) :=
  b.st.applyAll b.before

end Kernel.DescribeProof.Returns

namespace Kernel.DescribeProof.Returns.ObservationCall

open StateProof StateProof.CallWrites ReferentVersions RootsMade CallWriteApart

variable {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
  {env : Env} {start : EntryStart} {received : start.Formed} {m : Machine SourcePt}
  {prior : List (Machine SourcePt)} (b : ObservationCall R src m prior)
  (h : DescribePremises w permits src env start received)
  (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
  (so : DescribedSoFar (R := R) src env start received m prior)

include h in
theorem observation_roots : OneEach b.state ∧ b.state.formalsRooted = true := by
  have state : stateAt (R.symbolic src) (R.derives src) (SPt.of b.g.point) = some b.st := b.at_.state
  have wf := Formed.accepted_wellFormed R src h.accepts h.reads h.laws _ _ state
  exact ⟨acts_once h.laws (Extend.wellFormed_iff.mp wf) (arguments_formed h b.at_.into state)
    (states_once h.accepts h.reads h.laws _ _ b.at_.state),
    formed_roots (call_formed h.accepts h.reads b.at_.into b.at_.state).1⟩

include h covered free so in
theorem observation_start {v : SValuation} (given : b.args v) :
    ∃ g ∈ (R.source src).fns, (SPt.of b.g.point).fn = g.name ∧
      ∃ body, FnRow R w src g body ∧ ReferentVersions.RowStart (knownOf R src g) body b.g.readAct b.state b.a1 ∧
        RowsSelected (R.setting src) b.state body.row ∧
        ((∀ u, b.inputs u → CoversUnder (R.setting src) b.st (R.reading src b.made b.earlier b.s b.g) u →
            AtFormals b.st u (Observations body.row (R.reading src b.made b.earlier b.s b.g))) →
          CoversUnder (R.setting src) b.state b.a1 v → AtFormals b.state v (Observations body.row b.a1)) := by
  have earlier := soFar_before so b.row.before
  have stands : R.Standing src b.made b.earlier b.s b.g.readAct (SPt.of b.g.point)
      (R.reading src b.made b.earlier b.s b.g) b.inputs := ⟨_, b.at_.traced, .inl rfl⟩
  obtain ⟨g, hg, name, body, row⟩ := origin_row h covered free earlier
    (s := b.s) (act := b.g.readAct) (st := b.st) (a := R.reading src b.made b.earlier b.s b.g)
    (inputs := b.inputs) (p := SPt.of b.g.point) (.inl ⟨b.at_.state, stands⟩)
  obtain ⟨other, otherRow, begins⟩ := standing_start h covered free earlier stands hg name
  have eq := row.unique otherRow
  subst other
  have S := begins _ b.at_.state
  have listed := (call_formed h.accepts h.reads b.at_.into b.at_.state).2
  have full : (SPt.of b.g.point, some b.st, b.before ++ []) ∈ (R.symbolic src).transfers (R.derives src) := by
    simpa using listed
  exact ⟨g, hg, name, body, row,
    S.acts h.laws (arguments_formed h b.at_.into b.at_.state) (known_along h hg full name).2 b.at_.taken ⟨v, given⟩,
    row.selected h hg full name, fun initial => observations_prefix h row S hg name full b.at_.taken initial v given⟩

include h covered free so in
theorem observation_writer (frames : FramesAgree) (reach : ParametersReachStorage)
    {v : SValuation} (given : b.args v) (cover : CoversUnder (R.setting src) b.state b.a1 v)
    {g : SourceFn} {body : Body R.BodyTy} (S : ReferentVersions.RowStart (knownOf R src g) body b.g.readAct b.state b.a1)
    (selected : RowsSelected (R.setting src) b.state body.row)
    {r : String} {z : Place} (listed : (r, z) ∈ callPlaces (R.setting src) b.state b.info v b.a1.store)
    {d : FormalReads} (formal : b.state.formal? r = some d) :
    ∃ e ∈ body.row, e.cat = .writes ∧ e.path.param = d.parameter ∧
      UnderEntry b.a1.entry b.g.readAct e z := by
  obtain ⟨outside, on, _, _, _, _, _, _, _, _, K⟩ := facts_at_call h frames reach covered free so b.row b.at_
  have auth := (call_apart K outside b.at_.into b.at_.state on
    (fun r => .inl (congrFun b.at_.place r)) given cover listed).1
  obtain ⟨ver, _, mem, root, _, _⟩ := place_root h.laws cover listed
  obtain ⟨_, _, agree⟩ := cover.2.2.2.1 (r, ver) mem
  dsimp only at agree
  unfold RootAgreement at agree
  rw [formal] at agree
  obtain ⟨c, ty, parts⟩ := Iterations.formalParts_of h.laws agree
  have rooted := (b.observation_roots h).2
  have cap := (formal_frame cover rooted mem formal parts).1
  have rows := (S.rows h.laws selected cover rooted).2
  change attributedWrite b.state b.a1 r z = true at auth
  refine attributed_region formal cap root parts.verTy ?_ auth
  intro region member _
  obtain ⟨e, he, cat, name, cut⟩ := rows _ _ _ _ _ formal root parts.verTy cap region member
  exact ⟨e, he, cat, name, by rw [name, S.saved _ _ (S.formal formal), cap], cut⟩

end Kernel.DescribeProof.Returns.ObservationCall
