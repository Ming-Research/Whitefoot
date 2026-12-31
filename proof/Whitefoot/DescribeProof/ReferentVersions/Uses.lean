module

public import Whitefoot.DescribeProof.ReferentVersions.Origins
public import Whitefoot.DescribeProof.Forms.RowEnd
public import Whitefoot.DescribeProof.Transfers
public import Whitefoot.DescribeProof.ReferentVersions.Validity
public import Whitefoot.DescribeProof.Forms.Simple

/-!
# A use below a fixed parameter on an edge (#2199)

Read the parameter binding from coverage at each cut. Its name still
has the entry version by the source reading of fixed references. The
event test uses that very reference, including the support of a range.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open FormsProof DescribeProof.FormalsApart

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
  {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
  {st : State (R.setting src)} {a b : ArrivalAt (R.setting src)}
  {inputs out : SValuation → Prop} {pre : List (Act (R.setting src))} {r : String} {d : FormalReads}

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
  obtain ⟨_, kept, _⟩ := use.roots before (act :: after) eq
  rw [eq, actsFormed_append, Bool.and_eq_true] at formed
  have rest := formed.2
  rw [State.actsFormed, Bool.and_eq_true] at rest
  have impossible := kept.symm.trans (placed_fresh rest.1 at_)
  cases impossible

/-- The physical event at a prefix cannot destroy the entry capture.
As in `FromAct`, an act's own inputs are given to new names alone.
The comparison concerns no other reference stored in the frame. -/
def EventsSpare (st : State (R.setting src)) (a : ArrivalAt (R.setting src))
    (inputs : SValuation → Prop) (pre : List (Act (R.setting src))) (d : FormalReads) (q : Place) : Prop :=
  ∀ before act after, pre = before ++ act :: after →
  ∀ c e prior, ActsTaken (R.setting src) st before a c inputs prior →
  ∀ u, prior u → CoversUnder (R.setting src) (st.applyAll before) c u →
  ∀ batch : List (String × Option Held), (∀ n ∈ (st.applyAll before).nodes, batch.lookup n.name = none) →
  ActTaken (R.setting src) (st.applyAll before) (u.supply batch) c e act →
  ∀ h, a.capture d = some h → SparesBinding (st.applyAll before) c e (u.supply batch) d.parameter q h act

theorem FixedUse.valid (use : FixedUse (R := R) (src := src) st pre r d)
    (accepts : R.Accepts src) (know : RunsKnown R src)
    {row : List RowEntry} {known : List (String × FormalReads)} {used : String → Prop}
    (cases_ : OriginCases R src m prior s f.readAct f.point.fn row known used)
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
  intro before act after eq c e held earlier u given cover batch fresh one
  obtain ⟨at_, kept, plain⟩ := use.roots before (act :: after) eq
  have origin : Origin R src m prior s f.readAct (SPt.of f.point) st a inputs := .inr ⟨f, rfl, rfl, edge⟩
  rw [eq, List.append_assoc] at listed
  have values := cases_.values (alive := fun _ => False) know accepts origin listed earlier
    (fun _ _ no => no.elim) u given cover
  obtain ⟨ver, _, _, root, _⟩ := values r d at_
  obtain ⟨q, h, binding, cap⟩ := binding_at know.laws cover at_ root kept plain
  obtain ⟨_, entry, _, loc⟩ := acts_back earlier ⟨u, given, cover⟩
  have same := loc d.parameter fun x mem => away x (by rw [eq]; exact List.mem_append_left _ mem)
  have whereAt := Option.some.inj (binding.place.symm.trans (same.trans initial))
  subst q
  unfold ArrivalAt.capture at cap
  rw [same, entry] at cap
  exact ⟨_, h, binding, safe before act after eq c e held earlier u given cover batch fresh one h cap⟩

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

/-- Separate the source use of a referent, the machine test at the start of
its transfer, and the physical edits in the prefix. The fixed holder behind the
use keeps the version the parameter was entered with. The same tests apply
when a waiting strand evaluates a handle or guard. -/
def UseChecks (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt) : Prop :=
  ∀ st a inputs, EdgeFrom R src m prior s f st a inputs →
    ∀ pre post : List (Act (R.setting src)), (SPt.of f.point, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src) →
    ∀ act ∈ post, ∀ r path, act.place? = some ⟨.root r, path⟩ →
    ∀ d, (st.applyAll pre).formal? r = some d → SourceDestination R src (SPt.of f.point) r ∧
      (∀ t, OriginTrace R src m s f st t → Kernel.refValid t (.binding f.readAct d.parameter) = true) ∧
      EventsSpare (R := R) (src := src) st a inputs pre d (Place.binding f.readAct d.parameter)

theorem UseChecks.frame (checks : UseChecks R src m prior s f)
    (accepts : R.Accepts src) (know : RunsKnown R src)
    {row : List RowEntry} {known : List (String × FormalReads)} {used : String → Prop}
    (cases_ : OriginCases R src m prior s f.readAct f.point.fn row known used)
    (history : ReadsTrace (R.setting src) (R.history src)) :
    FrameParametersValid R src m prior s f := by
  intro acc later state last held row w given cover
  obtain ⟨⟨initial, first, before, after, admitted, listed, rfl, edge, taken⟩, _, locations⟩ := row
  rw [List.append_assoc] at listed
  refine ⟨fun act mem root path place => ?_, fun act mem root path place known => ?_⟩
  · cases formal : (initial.applyAll before).formal? root with
    | none => simp only [formalValid, formal, Option.all_none]
    | some param =>
      obtain ⟨fixed, live, spare⟩ := checks initial first admitted edge before (later ++ after) listed
        act (List.mem_append_left _ mem) root path place param formal
      obtain ⟨t, origin, same⟩ := origin_trace edge
      have use := (fixed.use know accepts listed formal).fixed know accepts listed formal
      refine use.valid accepts know cases_ edge listed taken ⟨w, given, cover⟩ (locations w given cover) formal ?_ spare
      rw [same, (history t _).1]
      exact live t origin
  · obtain ⟨param, formal⟩ := Option.isSome_iff_exists.mp known
    exact (checks initial first admitted edge before (later ++ after) listed act (List.mem_append_left _ mem) root path
      place param formal).1.use know accepts listed formal

/-- Use the very same activation cases for version and history induction.
An evaluating frame with no cut needs no assumption about its activation. -/
theorem parameters_from_origins (know : RunsKnown R src) (accepts : R.Accepts src)
    (history : ReadsTrace (R.setting src) (R.history src))
    (localCases : ∀ s id p st a inputs, Origin R src m prior s id p st a inputs →
      ∃ row known, OriginCases R src m prior s id p.fn row known (UsedIn R src p.fn))
    (checks : ∀ s f, EvaluatingFrame m s f → UseChecks R src m prior s f)
    (env : Env) (start : EntryStart) : EvaluatingParametersValid R src env start m prior := by
  intro strand frame active acc later state last held row
  obtain ⟨initial, first, _, _, admitted, _, _, edge, _⟩ := row.1
  have source : Origin R src m prior strand frame.readAct (SPt.of frame.point) initial first admitted :=
    .inr ⟨frame, rfl, rfl, edge⟩
  obtain ⟨_, _, cases_⟩ := localCases _ _ _ _ _ _ source
  exact (checks strand frame active).frame accepts know cases_ history acc later state last held row

end Kernel.ReferentVersions
