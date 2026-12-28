import Whitefoot.DescribeProof.MeasureActs
import Whitefoot.DescribeProof.MeasureCallInputs
import Whitefoot.DescribeProof.OwnWriteTyped
import Whitefoot.DescribeProof.ReferentVersions.FrameRows
import Whitefoot.DescribeProof.ReferentVersions.Origins

/-! # Source evidence for the versions used by a measure -/

namespace Kernel

open ReferentVersions

namespace StateProof

open DescribeProof.FormalsApart DescribeProof.OwnWriteTyped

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
  have kept := edit.values laws wf formed.2 cover raw output.1 sep rows apart before
    (fun formal => by rw [plain] at formal; simp at formal)
  exact ⟨u, output, raw, kept, (raw_bases laws raw kept).2⟩

/-- A write through a reference, at the one target selected before it.
What the reference holds has its referent there, so the place written held
a value. Coverage of the raw successor gives the new version its type. -/
theorem through_write_at {α : Type} {body : Body α} {saved : Store} {id : ActId}
    (laws : StateLaws σ) (wf : st.WellFormed = true) (cover : CoversUnder σ st a v)
    (before : AtFormals st v (ValueAt σ body.row a.store)) (sep : Separate st a)
    (rows : CutRows st a saved body id) (apart : ParameterWritesApart saved body id)
    (formed : (Act.through ref path wk ver).formedIn st = true)
    (stands : WriteStands st v a (.through ref path wk ver))
    (typed : Act.WritesTyped st (.through ref path wk ver))
    (taken : ActTaken σ st v a b (.through ref path wk ver))
    (owned : ∀ p h, WrittenAt st v a p (some h) (.through ref path wk ver) → ∃ y, h = .owned y)
    (there : ∀ c rty, contentIn (evalAll σ v st) (st.canon ref) = some c →
      (st.tyOf (st.canon ref)).bind σ.referent = some rty → ReferentThere σ a.store rty c) :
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
  obtain ⟨held, rty, content, refTy, selected⟩ := through_parts goes
  obtain ⟨_, _, _, _, _, _, _, present⟩ := selected_led laws selected (there held rty content refTy)
  have kept := edit.values laws wf rooted cover raw output.1 sep rows apart before
    (fun _ => ⟨replaced, present⟩)
  exact ⟨u, output, raw, kept, (raw_bases laws raw kept).2⟩

end StateProof

namespace DescribeProof

open StateProof DescribeProof.OwnWriteApart

/-- A write of a running row. The source node and the machine give the
row entries, their separation and the owned replacement. A reference written
through has its referent there. Coverage is asked before the write only. -/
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
    (on : OnEdge R src m prior s f [act] st a held)
    (own : act.writes = true) (given : held v) (cover : CoversUnder (R.setting src) st a v)
    (before : AtFormals st v (ValueAt (R.setting src) body.row a.store))
    (stands : WriteStands st v a act) (typed : act.WritesTyped st)
    (taken : ActTaken (R.setting src) st v a b act)
    (there : ∀ ref path wk ver, act = .through ref path wk ver →
      ∀ c rty, contentIn (evalAll (R.setting src) v st) (st.canon ref) = some c →
        (st.tyOf (st.canon ref)).bind (R.setting src).referent = some rty →
        ReferentThere (R.setting src) a.store rty c) :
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
    exact through_write_at laws wf cover before sep rows apart formed stands typed taken
      (fun p g at_ => K.reach.owned ref path wk ver st a held on v given cover p g at_)
      (there ref path wk ver rfl)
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
