import Whitefoot.DescribeProof.MeasureActs
import Whitefoot.DescribeProof.MeasureCallInputs
import Whitefoot.DescribeProof.MeasureLocations
import Whitefoot.DescribeProof.OwnWriteTyped
import Whitefoot.DescribeProof.ReferentVersions.FrameRows
import Whitefoot.DescribeProof.ReferentVersions.Origins

/-! # Source evidence for the versions used by a measure -/

namespace Kernel

open ReferentVersions

namespace StateProof

open DescribeProof.FormalsApart DescribeProof.OwnWriteTyped DescribeProof.ReferencesSelect

variable {σ : StateSetting} {st : State σ} {a b : ArrivalAt σ} {v : SValuation}
  {r ver ref : String} {path : SPath} {wk : WriteKind}

/-- A direct write, including a whole binding consumed by a move,
keeps the formal versions. Only the raw successor is evaluated. -/
theorem direct_write_at {α : Type} {body : Body α} {saved : Store} {id : ActId}
    (laws : StateLaws σ) (wf : st.WellFormed = true) (cover : CoversUnder σ st a v)
    (before : AtFormals st v (ValueAt σ body.row a.store)) (sep : Separate st a)
    (rows : CutRows st a saved body id) (apart : ParameterWritesApart saved body id)
    (formed : (Act.write r path wk ver).formedIn st = true)
    (stands : WriteStands st v a (.write r path wk ver))
    (typed : Act.WritesTyped st (.write r path wk ver))
    (taken : ActTaken σ st v a b (.write r path wk ver)) :
    let T := st.perform (.write r path wk ver)
    ∃ u, ActOutput st (.write r path wk ver) v u ∧ CoversUnder σ T b u ∧
      AtFormals T u (ValueAt σ body.row b.store) ∧ VersionsTyped T u := by
  have plain : st.formal? r = none := by
    rw [Iterations.formal?_known wf]
    cases known : st.known.lookup r with
    | none => rfl
    | some d =>
      have own := stands.1
      rw [sep.named r d known, referentBinding_referentName] at own
      cases own
  have ordinary : wk ≠ .effect := by intro eq; subst wk; exact typed
  obtain ⟨u, raw, output⟩ := FormsProof.act_covered laws wf formed cover taken
  obtain ⟨_, _, _, edit⟩ := edit_direct laws wf cover formed ordinary taken output.1 raw
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  have kept := edit.values laws wf formed.2 cover output.1 sep rows apart before
    (fun d formal => by rw [plain] at formal; cases formal)
  exact ⟨u, output, raw, kept, (raw_bases laws raw kept).2⟩

private theorem below_path {z : Place} {p q : Path} (eq : z.below p = z.below q) : p = q :=
  List.append_cancel_left (congrArg Place.path eq : z.path ++ p = z.path ++ q)

/-- The selected reference may itself be a subreference. Follow the
physical path from the root to the reference and then to the write, from
the original captured slot where the root is a run. For one captured place
the version before the write gives the path. -/
theorem physical_through_at {t : RefTarget} {p : Place} {y old : Owned} {ty : σ.Ty}
    {d : FormalReads} {h : Held} {base : Place}
    (laws : StateLaws σ) (stands : WriteStands st v a (.through ref path wk ver))
    (typed : Act.WritesTyped st (.through ref path wk ver))
    (goes : throughPlace σ st v a.store ref t path = some p)
    (gave : WriteGives st (evalAll σ v st) (some (.owned y)) wk)
    (formal : st.formal? t.root = some d) (cap : a.capture d = some h)
    (type : (st.rootVer t.root).bind st.tyOf = some ty)
    (held : captureTyped σ ty d.mode a.entry base h = true)
    (led : ∀ c rty, contentIn (evalAll σ v st) (st.canon ref) = some c →
      (st.tyOf (st.canon ref)).bind σ.referent = some rty →
      ReferentThere σ a.store rty c ∧
      ∀ x ∈ c.typedPlaces rty, ∃ u ∈ rootPlaces st a t.root, ∃ q, x.1 = u.1.below q ∧
        TypeLeads σ (tagsAt a.store u.1) u.2 q x.2)
    (version : ∀ z ks, h = .ref z ks → ∀ q, p = z.below q → ∀ rty target,
      (st.tyOf (st.canon ref)).bind σ.referent = some rty → pathTy σ rty path = some target →
      TypeLeads σ (tagsIn old) ty q target) :
    PhysicalEdit σ a.store ty h old p (some (.owned y)) := by
  obtain ⟨c, rty, content, refTy, selected⟩ := through_parts goes
  obtain ⟨there, leads⟩ := led c rty content refTy
  obtain ⟨x, hx, tail, target, atP, last, pathed, present⟩ := selected_led laws selected there
  obtain ⟨u, member, q, atX, first⟩ := leads x hx
  have location : p = u.1.below (q ++ tail) := by
    rw [atP, atX]
    simp only [Place.below, List.append_assoc]
  have way : TypeLeads σ (tagsAt a.store u.1) u.2 (q ++ tail) target := by
    refine leads_append first ?_
    rw [tagsAt_below, ← atX]
    exact last
  have fit : typedHeld σ (.owned y) target = true := by
    cases wk with
    | consumed => cases gave
    | effect => exact False.elim typed
    | value name =>
      exact stands.2.2.2 name rfl _ target gave.1.symm (typed target (by
        rw [refTy, Option.bind_some]
        exact (ValueActs.pathTy_canonical st.canon path rty).symm.trans pathed))
  simp only [rootPlaces, type, formal, cap, Option.map_some, Option.getD_some] at member
  refine ⟨present, y, target, rfl, fit, ?_, ?_⟩
  · intro z ks eq rest atPlace
    exact version z ks eq rest atPlace rty target refTy
      ((ValueActs.pathTy_canonical st.canon path rty).symm.trans pathed)
  · intro run es ks eq i z slot rest atSlot el elem
    rw [eq] at held member
    simp only [captureTyped, Bool.and_eq_true] at held
    simp only [Held.typedPlaces, elem, Option.toList_some, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_map] at member
    obtain ⟨other, mem, rfl⟩ := member
    obtain ⟨j, found⟩ := List.mem_iff_getElem?.mp mem
    change p = other.below (q ++ tail) at location
    have same := placesApart_index (q := p) held.1.2 found slot
      (by rw [location]; exact covers_append other (q ++ tail)) (by rw [atSlot]; exact covers_append z rest)
    subst j
    have equal := Option.some.inj (found.symm.trans slot)
    subst other
    have paths := below_path (z := z) (location.symm.trans atSlot)
    rw [← paths]
    exact way

/-- A write through a reference, at the one target selected before it.
The replacement and its place come from the act taken. -/
theorem through_write_at {α : Type} {body : Body α} {saved : Store} {id : ActId}
    (laws : StateLaws σ) (wf : st.WellFormed = true) (cover : CoversUnder σ st a v)
    (before : AtFormals st v (ValueAt σ body.row a.store)) (sep : Separate st a)
    (rows : CutRows st a saved body id) (apart : ParameterWritesApart saved body id)
    (formed : (Act.through ref path wk ver).formedIn st = true)
    (stands : WriteStands st v a (.through ref path wk ver))
    (typed : Act.WritesTyped st (.through ref path wk ver))
    (taken : ActTaken σ st v a b (.through ref path wk ver))
    (owned : ∀ p h, WrittenAt st v a p (some h) (.through ref path wk ver) → ∃ y, h = .owned y)
    (led : ∀ t, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] →
      ∀ c rty, contentIn (evalAll σ v st) (st.canon ref) = some c →
      (st.tyOf (st.canon ref)).bind σ.referent = some rty →
      ReferentThere σ a.store rty c ∧
      ∀ x ∈ c.typedPlaces rty, ∃ u ∈ rootPlaces st a t.root, ∃ q, x.1 = u.1.below q ∧
        TypeLeads σ (tagsAt a.store u.1) u.2 q x.2)
    (resolves : ∀ t, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] →
      SourceLocated st v ref t ∧ ∀ c rty, contentIn (evalAll σ v st) (st.canon ref) = some c →
        (st.tyOf (st.canon ref)).bind σ.referent = some rty → targetAt σ st v a.store t c rty = true) :
    let T := st.perform (.through ref path wk ver)
    ∃ u, ActOutput st (.through ref path wk ver) v u ∧ CoversUnder σ T b u ∧
      AtFormals T u (ValueAt σ body.row b.store) ∧ VersionsTyped T u := by
  have ordinary : wk ≠ .effect := by intro eq; subst wk; exact typed
  obtain ⟨u, raw, output⟩ := FormsProof.act_covered laws wf formed cover taken
  obtain ⟨t, p, c, one, goes, edit⟩ := edit_through wf cover formed ordinary taken output.1 raw
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  have rooted := formed.1.2
  have gave := edit.gave
  rw [FollowsProof.evalAll_kept (Extend.wellFormed_iff.mp wf) output.1] at gave
  have replaced : ∃ y, c = some (.owned y) := by
    cases wk with
    | effect => exact absurd rfl ordinary
    | consumed => exact absurd rfl stands.1
    | value name =>
      obtain ⟨g, eq⟩ := Option.isSome_iff_exists.mp gave.2
      subst c
      obtain ⟨y, eq⟩ := owned p g ⟨⟨t, one, goes⟩, gave⟩
      exact ⟨y, congrArg some eq⟩
  obtain ⟨y, eq⟩ := replaced
  subst c
  have kept := edit.values laws wf rooted cover output.1 sep rows apart before (by
    intro d formal
    refine edit_fits_at laws wf rooted cover before output.1 rows edit formal ?_
    intro version ty h old root type cap found _ _ _ _ _
    obtain ⟨base, placed, agree⟩ := cover.2.2.2.1 (t.root, version) (mem_of_lookup _ root)
    change a.place t.root = some base at placed
    dsimp only at agree
    unfold RootAgreement at agree
    rw [formal] at agree
    obtain ⟨h', ty', parts⟩ := Iterations.formalParts_of laws agree
    have same := Option.some.inj
      ((captured laws cover formal root (parameter_root rooted formal root) parts.capture).symm.trans cap)
    subst h'
    have same := Option.some.inj (parts.verTy.symm.trans type)
    subst ty'
    refine physical_through_at laws stands typed goes gave formal cap (by rw [root, Option.bind_some, type])
      parts.held (led t one) ?_
    intro z ks eq q location rty target refTy leads
    obtain ⟨source, selected⟩ := resolves t one
    have member : t ∈ st.targetsOf st.nodes.length ref := by
      have hit : t ∈ (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) := by
        rw [one]
        exact List.mem_cons_self
      exact (List.mem_filter.1 hit).1
    have located := through_located wf goes member source
    obtain ⟨_, _, content, refTy', _⟩ := through_parts goes
    obtain rfl := Option.some.inj (refTy'.symm.trans refTy)
    have held := parts.held
    rw [eq] at held
    simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at held
    have mode := Option.isNone_iff_eq_none.mp held.1.1
    have same := held.1.2
    have plain : st.projectionOf t.root = none := by simp [State.projectionOf, formal, mode, guard, option_failure]
    exact through_leads laws wf goes (selected _ _ content refTy') refTy' plain
      (by rw [cover.2.1, placed, same]) root type found located location leads)
  exact ⟨u, output, raw, kept, (raw_bases laws raw kept).2⟩

end StateProof

namespace DescribeProof

open StateProof DescribeProof.OwnWriteApart

/-- A write of a running row. The source node and the machine give the
row entries, their separation, the owned replacement and the place the
reference leads to. The one selected target resolves there. Where it is
taken of another reference or saved by a header, its source's places have
locations at its root. Coverage is asked before the write only. -/
theorem frame_write_at {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {i j : Nat}
    {body : Body R.BodyTy} {fn : Fn R.BodyTy R.Clause} {bv : BodyView R.BodyTy} {n : Nat}
    {o : OverlapAt R.BodyTy} {rt : Root → Option R.BodyTy} {st : State (R.setting src)}
    {a b : ArrivalAt (R.setting src)} {held : SValuation → Prop} {v : SValuation} {act : Act (R.setting src)}
    (K : RowFacts R w permits src env start received m prior s f i j body fn bv n o rt)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) (outside : EntryRecords.OutsideRefs (R.reading src m prior s f).entry f.readAct)
    (led : WritesLed R src env start m prior) (on : OnEdge R src m prior s f [act] st a held)
    (own : act.writes = true) (given : held v) (cover : CoversUnder (R.setting src) st a v)
    (before : AtFormals st v (ValueAt (R.setting src) body.row a.store))
    (stands : WriteStands st v a act) (typed : act.WritesTyped st)
    (taken : ActTaken (R.setting src) st v a b act)
    (resolves : ∀ ref path wk ver, act = .through ref path wk ver → ∀ t,
      (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll (R.setting src) v st)) = [t] →
      SourceLocated st v ref t ∧ ∀ c rty, contentIn (evalAll (R.setting src) v st) (st.canon ref) = some c →
        (st.tyOf (st.canon ref)).bind (R.setting src).referent = some rty →
        targetAt (R.setting src) st v a.store t c rty = true) :
    ∃ u, ActOutput st act v u ∧ CoversUnder (R.setting src) (st.perform act) b u ∧
      AtFormals (st.perform act) u (ValueAt (R.setting src) body.row b.store) ∧
      VersionsTyped (st.perform act) u := by
  have laws := K.premises.laws
  obtain ⟨wf, formed, sep, _⟩ := trail_on K outside on ⟨v, given⟩
  simp only [State.actsFormed, Bool.and_true] at formed
  have rooted := formed_rooted formed own
  obtain ⟨rows, _, apart⟩ := frame_cut K free reach ready on cover rooted (fun r d formal => by
    obtain ⟨ver, _, _, root, _⟩ := before r d formal
    exact ⟨ver, root⟩)
  cases act with
  | write root path wk ver => exact direct_write_at laws wf cover before sep rows apart formed stands typed taken
  | through ref path wk ver =>
    refine through_write_at laws wf cover before sep rows apart formed stands typed taken ?_ ?_
      (resolves ref path wk ver rfl)
    · exact fun p g at_ => K.reach.owned ref path wk ver st a held on v given cover p g at_
    · intro t one c rty content type
      obtain ⟨there, leads, _⟩ :=
        led s f ready ref path wk ver st a held on v given cover stands.2.1 stands.2.2.1 t one c rty content type
      exact ⟨there, leads⟩
  | _ => cases own

/-- Read the state before measure closure at any prefix of a transfer.
The two origins are the activation's own point and a call within its row.
The valuation is any one the prefix admits and that covers this state. -/
theorem origin_measure_inputs {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {id : ActId} {row : List RowEntry} {p : SPt}
    {st : State (R.setting src)} {a b : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop}
    {pre post : List (Act (R.setting src))} {v : SValuation}
    (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src) (cases_ : OriginCases R src m prior s id row)
    (origin : Origin R src m prior s id p st a inputs)
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (taken : ActsTaken (R.setting src) st pre a b inputs out) (given : out v)
    (cover : CoversUnder (R.setting src) (st.applyAll pre) b v) :
    let σ := R.setting src
    let raw := st.applyAll pre
    PointValues.SingleBases raw v ∧ VersionsTyped raw v ∧
      ∀ name, Extend.PlainlyRead raw name → ∀ node ∈ raw.nodes, node.name = name.1 →
      ∀ r ver ty path, raw.rootVer r = some ver → raw.tyOf ver = some ty → raw.projectionOf r = none →
      Bounds.ReadsAt raw ver path name.1 → ∀ x, contentIn (evalAll σ v raw) node.name = some (.owned x) →
        σ.typed x node.ty = true := by
  obtain ⟨well, _⟩ := cases_.start know accepts origin
  have formed := transfers_formed R src accepts know.reads _ _ _ listed
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  have wf := FormsProof.acts_wellFormed know.laws well formed.1
  have values := cases_.values know accepts origin listed taken v given cover
  obtain ⟨single, bases⟩ := raw_bases know.laws cover values
  refine ⟨single, bases, ?_⟩
  intro name _ node member eq r ver ty path root type plain read x content
  rw [← eq] at read
  exact raw_measure_read know.laws wf bases root type plain member read content

/-- Follow the argument and continuation acts of this return. The entry
and the return belong to the same activation in the given prefix. The
only supplied coverage is at the point before the argument acts. -/
theorem traced_return_inputs {R : Reader} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {id : ActId} {p q : SPt} {st : State (R.setting src)}
    {a a1 a2 b : ArrivalAt (R.setting src)} {inputs args out : SValuation → Prop}
    {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    {v : SValuation} {row : List RowEntry}
    (laws : StateLaws (R.setting src)) (ex : Execution (R.started src start received) env (m :: prior))
    (none_ : NoneTaken m) (trace : R.Traced src s id (m :: prior) p a inputs)
    (ended : R.CallEnded src s id (m :: prior) p q a a1 args a2)
    (into : SymCode.into (R.symbolic src) q = .continuation p pre info post)
    (state : R.stateAt src p = some st) (taken : ActsTaken (R.setting src) st pre a a1 inputs args)
    (actual : ∀ u, args u → CoversUnder (R.setting src) (st.applyAll pre) a1 u →
      CallReturned (R.setting src) (st.applyAll pre) info u a1 a2 params result ∧
      ReturnArgs (R.setting src) (st.applyAll pre) info u params ∧ ReturnCuts row (st.applyAll pre) info u a1 a2)
    (res : ResultEntry (R.setting src) info result)
    (posts : PostconditionsAtReturn (R.setting src) info
      (returnFrame (R.setting src) params result a1.store a2.store a2.history))
    (invs : InvariantsAtReturn (R.setting src) info
      (returnFrame (R.setting src) params result a1.store a2.store a2.history))
    (rest : ActsTaken (R.setting src) (callContinuation (R.setting src) (st.applyAll pre) info) post a2 b
      (FromCall (st.applyAll pre) info a1 a2 result.held args) out)
    (wf : st.WellFormed = true) (preOk : st.actsFormed pre = true)
    (formed : info.formedIn (st.applyAll pre) = true)
    (postOk : (callContinuation (R.setting src) (st.applyAll pre) info).actsFormed post = true)
    (input : inputs v) (cover : CoversUnder (R.setting src) st a v)
    (before : ValuesUnder row st a inputs) (preSupport : ActsSupport row id st pre a inputs)
    (postSupport : ActsSupport row id (callContinuation (R.setting src) (st.applyAll pre) info) post a2
      (FromCall (st.applyAll pre) info a1 a2 result.held args)) :
    let σ := R.setting src
    let raw := (callContinuation σ (st.applyAll pre) info).applyAll post
    R.Traced src s id (m :: prior) q b out ∧
    (∃ n earlier f, (n :: earlier) <:+ (m :: prior) ∧
      Execution (R.started src start received) env (n :: earlier) ∧ NoneTaken n ∧
      Ready n s f ∧ f.readAct = id ∧ R.lastPoint src earlier s f = none) ∧
    ∃ w, out w ∧ CoversUnder σ raw b w ∧
      ∀ name, Extend.PlainlyRead raw name → ∀ node ∈ raw.nodes, node.name = name.1 →
      ∀ r ver ty path, raw.rootVer r = some ver → raw.tyOf ver = some ty → raw.projectionOf r = none →
      Bounds.ReadsAt raw ver path name.1 → ∀ x, contentIn (evalAll σ w raw) node.name = some (.owned x) →
        σ.typed x node.ty = true := by
  obtain ⟨n, earlier, f, _, _, sub, ran, clean, ready, _, last, act, _⟩ := traced_entry_inputs laws ex none_ trace
  refine ⟨.returned _ _ _ _ _ _ _ _ _ _ trace
    (.mk q p pre post info st a a1 a2 b inputs args out params result into state taken
      (fun u hu hc => ⟨(actual u hu hc).1, (actual u hu hc).2.1⟩) res posts invs rest) ended,
    ⟨n, earlier, f, sub, ran, clean, ready, act, last⟩, ?_⟩
  obtain ⟨arg, given, _, ⟨well, argCover⟩, _⟩ := acts_inputs laws taken wf preOk input cover
  have initial := preSupport.apply laws wf preOk taken before
  obtain ⟨returned, arguments, cuts⟩ := actual arg given argCover
  obtain ⟨u, from_, raw, _⟩ := call_selection_at laws well formed given argCover returned arguments
    res posts invs (initial arg given argCover) cuts
  have mid := call_from_inputs laws well formed initial actual
  have valid := (Extend.callContinuation_quiet laws (Extend.wellFormed_iff.mp well) formed).2.wellFormed
  obtain ⟨w, done, _, _, after, read⟩ := acts_plain_read laws rest valid postOk from_ raw mid postSupport
  exact ⟨w, done, after, read⟩

end DescribeProof
end Kernel
