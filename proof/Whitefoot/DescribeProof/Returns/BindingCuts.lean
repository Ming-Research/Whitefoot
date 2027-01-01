module

public import Whitefoot.DescribeProof.CallWriteApart
public import Whitefoot.DescribeProof.Expressions.Atoms
public import Whitefoot.RowActsStatements.Writes
public import Whitefoot.DescribeProof.Forms.Formals
public import Whitefoot.DescribeProof.KnownReferents.Proved
public import Whitefoot.DescribeProof.Others.Roots
public import Whitefoot.DescribeProof.PointEdges
public import Whitefoot.DescribeProof.Returns.Binding

/-!
# Ordinary bindings at every cut of the continuation
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open OwnWriteApart _root_.Kernel.DescribeProof.Formed

variable {R : Reader} {src : SourceProgram} {made : Machine SourcePt}
  {earlier : List (Machine SourcePt)} {s : StrandId} {g : Frame SourcePt}
  {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
  {st : State (R.setting src)} {inputs args : SValuation → Prop} {a1 a2 b : ArrivalAt (R.setting src)}

/-- The source edge supplies the restrictions on declarations. Formation
comes from the continuation itself, including acts following a release. -/
theorem continuation_acts (accepts : R.Accepts src) (reads : R.Reads src)
    (at_ : ArgumentsAt R src made earlier s g q before info after st inputs a1 args) :
    Opening.Closed after ∧
      (callContinuation (R.setting src) (st.applyAll before) info).actsFormed after = true := by
  have mem := HeaderCounters.into_mem at_.into fun e => by cases e
  constructor
  · rw [symbolic_table] at mem
    obtain ⟨f, hf, listed⟩ := List.mem_flatMap.mp mem
    obtain ⟨_, _, entry, table, _⟩ := part_built R src reads f hf
    obtain ⟨e, he, _, _, c, called, _, sub⟩ := CallEdges.table_call_after entry (table ▸ listed) rfl
    have flat := AtomicPoints.not_nested accepts.contexts hf
    have shut := (AtomicPoints.symEdges_inside _ _ _ flat e (edge_from he).1).2 c called
    exact fun act here => shut act (sub here)
  · have here := (acceptedCodeFormed R src accepts reads).2 q (RootsLive.listed_order accepts reads mem)
    unfold SymCode.formedAt at here
    dsimp only at here
    rw [at_.into, Bool.and_eq_true] at here
    have formed := here.2
    have state : stateAt (R.symbolic src) (R.derives src) (SPt.of g.point) = some st := at_.state
    simp only [Into.formedIn, state, Option.map_some, Option.getD_some, Bool.and_eq_true] at formed
    exact formed.2

private theorem closed_step {a : ArrivalAt (R.setting src)} {act : Act (R.setting src)} {v : SValuation}
    (taken : ActTaken (R.setting src) st v a b act) (shut : Opening.opening act = false)
    (here : a.place = (R.reading src made earlier s g).place) : b.place = a.place := by
  funext r
  by_cases placed : FormsProof.placed act = some r
  · cases act <;> simp only [FormsProof.placed, reduceCtorEq, Option.some.injEq] at placed
    case declare x root y ver =>
      subst r
      obtain ⟨p, hp, _, _, _, _, _, _, _, _, _, keep⟩ := taken
      have own : referentBinding root = none :=
        Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp shut)
      have old := (congrFun here _).trans (FormsProof.reading_place own)
      rw [hp, keep _ old, old]
    case atomic => cases shut
  · exact (FormsProof.act_keeps taken).2.2 r placed

/-- A declaration in a continuation can give a binding a value, but its
location is already determined by the calling activation. -/
theorem closed_places {a : ArrivalAt (R.setting src)} {acts : List (Act (R.setting src))}
    {prior out : SValuation → Prop} (taken : ActsTaken (R.setting src) st acts a b prior out)
    (shut : Opening.Closed acts) (here : a.place = (R.reading src made earlier s g).place)
    (admits : ∃ v, out v ∧ CoversUnder (R.setting src) (st.applyAll acts) b v) :
    b.place = (R.reading src made earlier s g).place := by
  induction acts generalizing st a prior with
  | nil => cases taken; exact here
  | cons act acts ih =>
    obtain ⟨mid, values, from_, rest⟩ := FormsProof.taken_cons taken
    obtain ⟨u, hu, _⟩ := (FormsProof.acts_back rest admits).1
    obtain ⟨_, _, _, _, _, one, _⟩ := from_ u hu
    have eq := closed_step one (shut act List.mem_cons_self) here
    exact ih rest (fun x mem => shut x (List.mem_cons_of_mem _ mem)) (eq.trans here) admits

private theorem continuation_walks (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src))
    (at_ : ArgumentsAt R src made earlier s g q before info after st inputs a1 args) :
    ∃ F, KnownReferents.Walks F after := by
  have mem := HeaderCounters.into_mem at_.into fun e => by cases e
  rw [symbolic_table] at mem
  obtain ⟨f, hf, listed⟩ := List.mem_flatMap.mp mem
  obtain ⟨_, _, entry, _⟩ := part_built R src reads f hf
  have walk := KnownReferents.source_walks R src accepts reads laws f hf
  have both := (KnownReferents.part_walks R src walk entry).1 _ listed
  exact ⟨_, both.2.2⟩

private theorem through_value (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src))
    (at_ : ArgumentsAt R src made earlier s g q before info after st inputs a1 args)
    {ref path kind ver} (mem : .through ref path kind ver ∈ after) :
    KnownReferents.WrittenStem ver ∧ ∃ x, kind = .value x := by
  obtain ⟨_, walk⟩ := continuation_walks accepts reads laws at_
  exact walk.calm_of_not_declare mem fun _ _ _ _ eq => by cases eq

/-- The caller's formal names survive argument evaluation, the call and
any prefix of the continuation. A name that stands for no referent is
none of them. -/
private theorem ordinary_at_cut (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src))
    (at_ : ArgumentsAt R src made earlier s g q before info after st inputs a1 args)
    {first : List (Act (R.setting src))} {r : String} (binding : referentBinding r = none)
    (prefixFormed : (callContinuation (R.setting src) (st.applyAll before) info).actsFormed first = true) :
    ((callContinuation (R.setting src) (st.applyAll before) info).applyAll first).formal? r = none := by
  have wf := accepted_wellFormed R src accepts reads laws
  have known := FormsProof.states_referents laws (acceptedCodeFormed R src accepts reads) wf _ _ at_.state
  have w := StateProof.Extend.wellFormed_iff.mp (wf _ _ at_.state)
  obtain ⟨called, transfer⟩ := CallWriteApart.call_formed accepts reads at_.into at_.state
  have formed := transfers_formed R src accepts reads _ _ _ transfer
  have argsWF := RootTypes.applyAll_wf laws w formed
  have quiet := StateProof.Extend.callContinuation_quiet laws argsWF called
  have names := (known.acts laws w formed).same (quiet.1.known.trans
    (StateProof.CallReads.callValued_versions argsWF.wellFormed info
      (StateProof.Extend.callFormed_of called).formed.nodes).known)
  exact (names.acts laws quiet.2 prefixFormed).own binding

/-- Direct writes never use a referent name. -/
private theorem direct_binding (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src))
    (at_ : ArgumentsAt R src made earlier s g q before info after st inputs a1 args)
    {first rest : List (Act (R.setting src))} {r path kind ver}
    (cut : after = first ++ .write r path kind ver :: rest)
    (prefixFormed : (callContinuation (R.setting src) (st.applyAll before) info).actsFormed first = true) :
    ((callContinuation (R.setting src) (st.applyAll before) info).applyAll first).formal? r = none ∧
      referentBinding r = none := by
  obtain ⟨_, walk⟩ := continuation_walks accepts reads laws at_
  have mem : Act.write r path kind ver ∈ after := by rw [cut]; exact List.mem_append_right _ List.mem_cons_self
  have binding : referentBinding r = none := by
    cases eq : referentBinding r with
    | none => rfl
    | some x => exact absurd (AtomicPoints.referent_name eq) ((walk.writes mem).2.1 x)
  exact ⟨ordinary_at_cut accepts reads laws at_ binding prefixFormed, binding⟩

/-- An assignment of the result to a whole binding checks its type
during formation, even when no valuation covers the continuation. -/
theorem whole_binding_typed {σ : StateSetting} {S : State σ} {r x ver : String}
    (laws : StateLaws σ) (formed : (Act.write r [] (.value x) ver).formedIn S = true) :
    (Act.write r [] (.value x) ver).WritesTyped S := by
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  have checked : (S.versionType r []).any (fun ty => (S.tyOf (S.canon x)).any (σ.sameTy ty)) = true :=
    formed.1.1.2
  intro ty found
  rw [found] at checked
  obtain ⟨tp, value, same⟩ := (Option.any_eq_true _ _).mp
    (show (S.tyOf (S.canon x)).any (σ.sameTy ty) = true from checked)
  exact value.trans (congrArg some (laws.same_ty _ _ same).symm)

/-- At an update of a whole binding the result goes to the caller's
original binding even when the call consumed its previous contents. -/
theorem whole_binding_destination (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src))
    (at_ : ArgumentsAt R src made earlier s g q before info after st inputs a1 args)
    (same : a1.sameBut a2) {held : Held} {first rest : List (Act (R.setting src))}
    {r x ver : String} (cut : after = first ++ .write r [] (.value x) ver :: rest)
    {out : SValuation → Prop}
    (taken : ActsTaken (R.setting src) (callContinuation (R.setting src) (st.applyAll before) info) first a2 b
      (FromCall (st.applyAll before) info a1 a2 held args) out)
    {u : SValuation} (hu : out u)
    (cov : CoversUnder (R.setting src) ((callContinuation (R.setting src) (st.applyAll before) info).applyAll first) b u) :
    let S := (callContinuation (R.setting src) (st.applyAll before) info).applyAll first
    referentBinding r = none ∧ placeUnder (R.setting src) S u r [] = some (Place.binding g.readAct r) := by
  obtain ⟨closed, formed⟩ := continuation_acts accepts reads at_
  rw [cut, FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  rw [cut] at closed
  have shut : Opening.Closed first := fun act mem => closed act (List.mem_append_left _ mem)
  have placed := closed_places taken shut (same.2.1.trans at_.place) ⟨u, hu, cov⟩
  obtain ⟨ordinary, binding⟩ := direct_binding accepts reads laws at_ cut formed.1
  intro S
  refine ⟨binding, ?_⟩
  have here : u.place r = some (Place.binding g.readAct r) :=
    (congrFun (cov.2.1.trans placed) r).trans (FormsProof.reading_place binding)
  have ok := formed.2
  rw [State.actsFormed, Bool.and_eq_true] at ok
  have write : (Act.write r [] (.value x) ver).formedIn S = true := ok.1
  simp only [Act.formedIn, Bool.and_eq_true] at write
  obtain ⟨_, root⟩ := version_of_captured (st := S) (r := r) write.1.1.1.1.2
  change S.formal? r = none at ordinary
  have proj : S.projectionOf r = none := by
    unfold State.projectionOf
    rw [ordinary]
    rfl
  unfold placeUnder placeAtPath
  rw [here, root, proj]
  rfl

/-- Only the calling machine needs a description here. No value or
history of an actual return is used to obtain the binding placement.
A write at a binding and a write through a reference to one agree here. -/
theorem binding_at_cut {w : Witness R} {permits : HostPermits} {env : Env}
    {start : EntryStart} {received : start.Formed}
    (frames : FramesAgree) (reach : ParametersReachStorage)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (past : DescribedSoFar (R := R) src env start received made earlier)
    (ready : Ready made s g)
    (at_ : ArgumentsAt R src made earlier s g q before info after st inputs a1 args)
    (same : a1.sameBut a2) {held : Held} {first rest : List (Act (R.setting src))}
    {act : Act (R.setting src)} (cut : after = first ++ act :: rest) {out : SValuation → Prop}
    (taken : ActsTaken (R.setting src) (callContinuation (R.setting src) (st.applyAll before) info) first a2 b
      (FromCall (st.applyAll before) info a1 a2 held args) out)
    {u : SValuation} (hu : out u)
    (cov : CoversUnder (R.setting src) ((callContinuation (R.setting src) (st.applyAll before) info).applyAll first) b u) :
    let S := (callContinuation (R.setting src) (st.applyAll before) info).applyAll first
    (∀ r path kind ver, act = .write r path kind ver → WriteBackApart S u b act) ∧
      ∀ ref path kind ver, act = .through ref path kind ver → ∀ t p, referentBinding t.root = none →
        throughPlace (R.setting src) S u b.store ref t path = some p →
          attributedWrite S b t.root p true = true ∧ PlaceApart S b t.root p := by
  have runs := h.runsAt free (newest_reached past.execution)
  have outside := EntryRecords.reading_outside runs.toLandsAt past.execution ready
  obtain ⟨i, j, body, fn, view, n, o, node⟩ := nodeRow_of runs (h.rowsApart free past.inOrder) ready
  obtain ⟨rt, reaches⟩ := reach frames R w permits src env start received h free made earlier past s g ready
    i j node.node body fn view n o node.code node.view
  obtain ⟨closed, formed⟩ := continuation_acts h.accepts h.reads at_
  rw [cut, FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  have written := formed.2
  rw [State.actsFormed, Bool.and_eq_true] at written
  rw [cut] at closed
  have shut : Opening.Closed first := fun act mem => closed act (List.mem_append_left _ mem)
  have places := closed_places taken shut (same.2.1.trans at_.place) ⟨u, hu, cov⟩
  have placed : RootsPlaced R src made earlier s g b := fun x => .inl (congrFun places x)
  intro S
  refine ⟨?_, ?_⟩
  · rintro r path kind ver rfl
    obtain ⟨ordinary, binding⟩ := direct_binding h.accepts h.reads h.laws at_ cut formed.1
    exact binding_writeback reaches outside placed h.laws cov (formed_rooted written.1 rfl) ordinary binding path kind ver
  · rintro ref path kind ver rfl t p binding found
    exact binding_through reaches outside placed h.laws cov (formed_rooted written.1 rfl)
      (ordinary_at_cut h.accepts h.reads h.laws at_ binding formed.1) binding found

/-- At an arbitrary cut the only remaining case is a value written through
a reference to a referent: storage a reference parameter was passed, or an
opened state. The choice of result is still unrestricted. -/
theorem writeback_at_cut {w : Witness R} {permits : HostPermits} {env : Env}
    {start : EntryStart} {received : start.Formed}
    (frames : FramesAgree) (reach : ParametersReachStorage)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (past : DescribedSoFar (R := R) src env start received made earlier)
    (ready : Ready made s g)
    (at_ : ArgumentsAt R src made earlier s g q before info after st inputs a1 args)
    (same : a1.sameBut a2) {held : Held} {first rest : List (Act (R.setting src))}
    {act : Act (R.setting src)}
    (cut : after = first ++ act :: rest) {out : SValuation → Prop}
    (taken : ActsTaken (R.setting src) (callContinuation (R.setting src) (st.applyAll before) info) first a2 b
      (FromCall (st.applyAll before) info a1 a2 held args) out)
    {u : SValuation} (hu : out u)
    (cov : CoversUnder (R.setting src) ((callContinuation (R.setting src) (st.applyAll before) info).applyAll first) b u)
    (through : ∀ ref path x ver, act = .through ref path (.value x) ver →
      KnownReferents.WrittenStem ver →
      let S := (callContinuation (R.setting src) (st.applyAll before) info).applyAll first
      ∀ t p name, referentBinding t.root = some name →
        (S.targetsOf S.nodes.length ref).filter (RefTarget.selected u (evalAll (R.setting src) u S)) = [t] →
        throughPlace (R.setting src) S u b.store ref t path = some p →
          attributedWrite S b t.root p true = true ∧ PlaceApart S b t.root p) :
    WriteBackApart ((callContinuation (R.setting src) (st.applyAll before) info).applyAll first) u b act := by
  have own := binding_at_cut frames reach h free past ready at_ same cut taken hu cov
  cases act with
  | write r path kind ver => exact own.1 r path kind ver rfl
  | through ref path kind ver =>
    have mem : Act.through ref path kind ver ∈ after := by rw [cut]; exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨stem, x, rfl⟩ := through_value h.accepts h.reads h.laws at_ mem
    intro t p only found
    cases root : referentBinding t.root with
    | none => exact own.2 ref path _ ver rfl t p root found
    | some name => exact through ref path x ver rfl stem t p name root only found
  | _ => exact True.intro

end Kernel.DescribeProof.Returns
