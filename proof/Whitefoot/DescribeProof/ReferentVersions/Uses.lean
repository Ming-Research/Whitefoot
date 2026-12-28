import Whitefoot.DescribeProof.ClauseReads.ParameterNames
import Whitefoot.DescribeProof.ReferentVersions.Origins
import Whitefoot.DescribeProof.Forms.RowEnd
import Whitefoot.DescribeProof.Transfers
import Whitefoot.DescribeProof.ReferentVersions.Validity
import Whitefoot.DescribeProof.Forms.Simple

/-!
# A use below a fixed parameter on an edge (#2199)

Read the parameter binding from coverage at each cut. Its name still
has the entry version by the source reading of fixed references. The
event test uses that very reference, including the support of a range.
-/

namespace Kernel.ReferentVersions

open FormsProof DescribeProof.KnownReferents DescribeProof.FormalsApart

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
  {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
  {st : State (R.setting src)} {a b : ArrivalAt (R.setting src)}
  {inputs out : SValuation → Prop} {pre : List (Act (R.setting src))} {r : String} {d : FormalReads}

/-- Any holder fixed by the source suffices, including a copy whose
declaration is no longer at the point of use. -/
def SourceUse (R : Reader) (src : SourceProgram) (f : Frame SourcePt) (r : String) : Prop :=
  ∃ fn ∈ (R.source src).fns, (SPt.of f.point).fn = fn.name ∧ ∃ holder, Points fn holder r

structure FixedUse (st : State (R.setting src)) (pre : List (Act (R.setting src)))
    (r : String) (d : FormalReads) : Prop where
  own : referentBinding d.parameter = none
  roots : ∀ before act after, pre = before ++ act :: after →
    (st.applyAll before).formal? r = some d ∧
    (st.applyAll before).rootVer d.parameter = some (entryVerName d.parameter) ∧
    (st.applyAll before).formal? d.parameter = none

theorem SourceUse.fixed (use : SourceUse R src f r) (know : RunsKnown R src)
    (accepts : R.Accepts src) {post : List (Act (R.setting src))}
    (listed : (SPt.of f.point, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (formal : (st.applyAll pre).formal? r = some d) :
    FixedUse (R := R) (src := src) st pre r d := by
  obtain ⟨fn, member, name, holder, points⟩ := use
  have sound := source_sound accepts know.reads know.laws
  have along := good_along (G := sourceFixes (R.stateParams src)) accepts know.reads know.laws sound
    (source_walks R src accepts know.reads know.laws) member (SPt.of f.point) st (pre ++ post)
  obtain ⟨wf, good⟩ := along pre post listed name rfl
  rw [formal_known wf, good.known] at formal
  have S := sound fn member
  have passed := S.passes holder r d points (StateProof.mem_of_lookup _ formal)
  refine ⟨ClauseReads.parameter_own know.reads member passed.1, ?_⟩
  intro before act after eq
  obtain ⟨w, g⟩ := along before ((act :: after) ++ post) listed name (by rw [eq, List.append_assoc])
  rw [formal_known w, formal_known w, g.known]
  refine ⟨formal, g.passed _ passed, ?_⟩
  cases found : (sourceFixes (R.stateParams src) fn).known.lookup d.parameter with
  | none => rfl
  | some other => exact absurd (S.whole _ passed) (S.apart _ (StateProof.mem_of_lookup _ found))

private theorem placed_fresh {σ : StateSetting} {S : State σ} {act : Act σ} {x : String}
    (formed : act.formedIn S = true) (at_ : placed act = some x) : S.rootVer x = none := by
  refine (StateProof.placementFresh_parts (st := S) (root := x) ?_).1
  cases act <;> simp only [placed, Option.some.injEq, reduceCtorEq] at at_ <;> try contradiction
  all_goals
    subst x
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    first | exact formed.1.2 | exact formed.1.1.1.2

/-- Both declarations and opening an atomic object require a fresh root.
At every such act the parameter already has a version. -/
theorem FixedUse.unplaced (use : FixedUse (R := R) (src := src) st pre r d) (formed : st.actsFormed pre = true) :
    ∀ act ∈ pre, placed act ≠ some d.parameter := by
  intro act mem at_
  obtain ⟨before, after, eq⟩ := List.append_of_mem mem
  obtain ⟨_, kept, _⟩ := use.roots before act after eq
  rw [eq, actsFormed_append, Bool.and_eq_true] at formed
  have rest := formed.2
  rw [State.actsFormed, Bool.and_eq_true] at rest
  have impossible := kept.symm.trans (placed_fresh rest.1 at_)
  cases impossible

/-- The physical event at a prefix cannot destroy the entry capture.
The comparison concerns no other reference stored in the frame. -/
def EventsSpare (st : State (R.setting src)) (a : ArrivalAt (R.setting src))
    (inputs : SValuation → Prop) (pre : List (Act (R.setting src))) (d : FormalReads) (q : Place) : Prop :=
  ∀ before act after, pre = before ++ act :: after →
  ∀ c e prior, ActsTaken (R.setting src) st before a c inputs prior →
  ∀ u, prior u → CoversUnder (R.setting src) (st.applyAll before) c u →
  ∀ batch, ActTaken (R.setting src) (st.applyAll before) (u.supply batch) c e act →
  ∀ h, a.capture d = some h → SparesBinding (st.applyAll before) c e (u.supply batch) d.parameter q h act

theorem FixedUse.valid (use : FixedUse (R := R) (src := src) st pre r d)
    (accepts : R.Accepts src) (know : RunsKnown R src)
    {row : List RowEntry} (cases_ : OriginCases R src m prior s f.readAct row)
    (edge : EdgeFrom R src m prior s f st a inputs)
    {post : List (Act (R.setting src))}
    (listed : (SPt.of f.point, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (taken : ActsTaken (R.setting src) st pre a b inputs out)
    (possible : ∃ w, out w ∧ CoversUnder (R.setting src) (st.applyAll pre) b w)
    (locations : RootsPlaced R src m prior s f b)
    (formal : (st.applyAll pre).formal? r = some d)
    (live : (R.setting src).refValid a.history (.binding f.readAct d.parameter) = true)
    (safe : EventsSpare (R := R) (src := src) st a inputs pre d (Place.binding f.readAct d.parameter)) :
    formalValid (st.applyAll pre) b r = true := by
  have here : b.place d.parameter = some (Place.binding f.readAct d.parameter) := by
    rcases locations d.parameter with same | ⟨ne, _⟩
    · exact same.trans (reading_place use.own)
    · exact absurd use.own ne
  have formed := DescribeProof.transfers_formed R src accepts know.reads _ _ _ listed
  rw [actsFormed_append, Bool.and_eq_true] at formed
  have away := use.unplaced formed.1
  have initial := ((acts_back taken possible).2.2.2 d.parameter away).symm.trans here
  simp only [formalValid, formal, Option.all_some, here, Option.any_some]
  refine valid_prefix (q := Place.binding f.readAct d.parameter) taken possible live ?_
  intro before act after eq c e held earlier u given cover batch one
  obtain ⟨at_, kept, plain⟩ := use.roots before act after eq
  have origin : Origin R src m prior s f.readAct (SPt.of f.point) st a inputs := .inr ⟨f, rfl, rfl, edge⟩
  rw [eq, List.append_assoc] at listed
  have values := cases_.values know accepts origin listed earlier u given cover
  obtain ⟨ver, _, _, root, _⟩ := values r d at_
  obtain ⟨q, h, binding, cap⟩ := binding_at know.laws cover at_ root kept plain
  obtain ⟨_, entry, _, loc⟩ := acts_back earlier ⟨u, given, cover⟩
  have same := loc d.parameter fun x mem => away x (by rw [eq]; exact List.mem_append_left _ mem)
  have whereAt := Option.some.inj (binding.place.symm.trans (same.trans initial))
  subst q
  unfold ArrivalAt.capture at cap
  rw [same, entry] at cap
  exact ⟨_, h, binding, safe before act after eq c e held earlier u given cover batch one h cap⟩

/-- At a continuation the trace includes precisely the events of the
call the machine evaluated. No event of the suffix is required. -/
def OriginTrace (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (s : StrandId)
    (f : Frame SourcePt) (st : State (R.setting src)) (t : Array Event) : Prop :=
  (R.stateAt src (SPt.of f.point) = some st ∧ t = m.trace) ∨
  ∃ q before after info initial targs store own result,
    SymCode.into (R.symbolic src) q = .continuation (SPt.of f.point) before info after ∧
    R.stateAt src (SPt.of f.point) = some initial ∧ info.refs = [] ∧
    st = callContinuation (R.setting src) (initial.applyAll before) info ∧
    CalledInPlace R src m s f info.callee targs store own result ∧
    t = (m.emit s (own.map RowEvent.toEvKind)).trace

theorem origin_trace (edge : EdgeFrom R src m prior s f st a inputs) :
    ∃ t, OriginTrace R src m s f st t ∧ a.history = R.history src t := by
  cases edge with
  | point _ _ state _ => exact ⟨_, .inl ⟨state, rfl⟩, rfl⟩
  | called q before after info initial _ _ first targs own result into state _ _ call _ empty =>
    refine ⟨_, .inr ⟨q, before, after, info, initial, targs, first.store, own, result,
      into, state, empty, rfl, call, rfl⟩, ?_⟩
    exact congrArg (R.history src) (afterRow_events m s first.store own)

/-- Separate the source use, the machine test at the start of its
transfer, and the physical edits in the prefix. The same tests apply
when a waiting strand evaluates a handle or guard. -/
def UseChecks (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt) : Prop :=
  ∀ st a inputs, EdgeFrom R src m prior s f st a inputs →
    ∀ pre post : List (Act (R.setting src)), (SPt.of f.point, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src) →
    ∀ act ∈ post, ∀ r path, act.place? = some ⟨.root r, path⟩ →
    ∀ d, (st.applyAll pre).formal? r = some d →
      SourceUse R src f r ∧
      (∀ t, OriginTrace R src m s f st t → Kernel.refValid t (.binding f.readAct d.parameter) = true) ∧
      EventsSpare (R := R) (src := src) st a inputs pre d (Place.binding f.readAct d.parameter)

theorem UseChecks.frame (checks : UseChecks R src m prior s f)
    (accepts : R.Accepts src) (know : RunsKnown R src)
    {row : List RowEntry} (cases_ : OriginCases R src m prior s f.readAct row)
    (history : ReadsTrace (R.setting src) (R.history src)) :
    FrameParametersValid R src m prior s f := by
  intro acc later state last held row w given cover act mem root path place
  obtain ⟨⟨initial, first, before, after, admitted, listed, rfl, edge, taken⟩, _, locations⟩ := row
  cases formal : (initial.applyAll before).formal? root with
  | none => simp only [formalValid, formal, Option.all_none]
  | some param =>
    rw [List.append_assoc] at listed
    obtain ⟨fixed, live, spare⟩ := checks initial first admitted edge before (later ++ after) listed
      act (List.mem_append_left _ mem) root path place param formal
    obtain ⟨t, origin, same⟩ := origin_trace edge
    have use := fixed.fixed know accepts listed formal
    refine use.valid accepts know cases_ edge listed taken ⟨w, given, cover⟩ (locations w given cover) formal ?_ spare
    rw [same, (history t _).1]
    exact live t origin

/-- Use the very same activation cases for version and history induction.
An evaluating frame with no cut needs no assumption about its activation. -/
theorem parameters_from_origins (know : RunsKnown R src) (accepts : R.Accepts src)
    (history : ReadsTrace (R.setting src) (R.history src))
    (localCases : ∀ s id p st a inputs, Origin R src m prior s id p st a inputs →
      ∃ row, OriginCases R src m prior s id row)
    (checks : ∀ s f, EvaluatingFrame m s f → UseChecks R src m prior s f)
    (env : Env) (start : EntryStart) : EvaluatingParametersValid R src env start m prior := by
  intro strand frame active acc later state last held row
  obtain ⟨initial, first, _, _, admitted, _, _, edge, _⟩ := row.1
  have source : Origin R src m prior strand frame.readAct (SPt.of frame.point) initial first admitted :=
    .inr ⟨frame, rfl, rfl, edge⟩
  obtain ⟨_, cases_⟩ := localCases _ _ _ _ _ _ source
  exact (checks strand frame active).frame accepts know cases_ history acc later state last held row

end Kernel.ReferentVersions
