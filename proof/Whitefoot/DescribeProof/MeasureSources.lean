import Whitefoot.DescribeProof.MeasureActs
import Whitefoot.DescribeProof.MeasureCallInputs
import Whitefoot.DescribeProof.OwnWriteTyped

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
physical path from the root to the reference and then to the write.
Split it at the typed row boundary or the original captured slot. -/
theorem physical_through_at {t : RefTarget} {p : Place} {y old : Owned} {ty : σ.Ty}
    {d : FormalReads} {h : Held} {e : RowEntry} {base : Place}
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
    (boundary : ∀ z ks, h = .ref z ks →
      ∃ idx steps el, walkPath σ idx old ty steps = some (e.path.below, el) ∧
        TypeLeads σ (tagsAt a.store z) ty e.path.below el) :
    PhysicalEdit σ a.store e ty h old p (some (.owned y)) := by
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
  · intro z ks eq rest atCut
    obtain ⟨idx, steps, el, walk, step⟩ := boundary z ks eq
    rw [eq] at member
    obtain rfl := List.mem_singleton.mp member
    change p = z.below (q ++ tail) at location
    have pathEq : q ++ tail = e.path.below ++ rest := below_path (z := z) (by
      rw [← location, atCut]
      simp only [Place.below, List.append_assoc])
    obtain ⟨suffix, split, suffixWay⟩ := leads_split laws step way ⟨rest, pathEq.symm⟩
    have same := List.append_cancel_left (split.symm.trans pathEq)
    subst suffix
    rw [tagsAt_below] at suffixWay
    exact ⟨idx, steps, el, walk, suffixWay⟩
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

end StateProof

namespace DescribeProof

open StateProof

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
