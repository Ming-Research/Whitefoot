module

public import Whitefoot.DescribeProof.OwnWriteTyped
public import Whitefoot.DescribeProof.RootTypes.Kept
public import Whitefoot.DescribeProof.VersionsKept
public import Whitefoot.DescribeProof.Forms.Acts
public import Whitefoot.StateProof.ExitView

/-!
# A binding that takes a call's result (part L8, #2187)

A return and a join both put the returned value in a fresh binding.
The result node has the type the call gave it, and the roots the
caller already had keep their types. Thus the same declaration proof
as for a row's own write applies once the write's history is known.
-/

@[expose] public section


namespace Kernel.DescribeProof.ResultDeclaration

open StateProof StateProof.Extend StateProof.FollowsProof FormsProof

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ}

/-- The result is a node in its own right, before the caller takes it. -/
theorem result_type (laws : StateLaws σ) (wf : st.WellFormed = true) (formed : info.formedIn st = true) :
    let S := callContinuation σ st info
    S.canon info.result = info.result ∧ S.tyOf info.result = some info.resultTy := by
  have w := wellFormed_iff.1 wf
  have F := callFormed_of formed
  have fresh := CallReads.result_fresh F.formed (CallReads.callValued_versions wf info F.formed.nodes)
  have reads := (callReadMap_result laws w F).2
  have facts := callFacts_quiet laws w formed
  have mem : (⟨info.result, .val (callResult σ st info), info.resultTy⟩ : SNode σ) ∈
      (callContinuation σ st info).nodes := by
    apply facts.1.adds.nodes
    apply reads.quiet.adds.nodes
    rw [Growing.addValue_new_nodes _ _ _ _ fresh]
    exact List.mem_cons_self
  exact ⟨facts.2.canon (has_of_mem mem), tyOf_of_mem facts.2.nodup mem⟩

/-- Neither writing through arguments nor reading the postconditions
adds or removes a root. -/
theorem call_roots (laws : StateLaws σ) (wf : st.WellFormed = true) (formed : info.formedIn st = true)
    (r : String) : ((callContinuation σ st info).rootVer r).isSome = (st.rootVer r).isSome := by
  have w := wellFormed_iff.1 wf
  have w' := (callContinuation_wf laws w formed).2
  have same := RootTypes.rootTyOf_call laws w formed r
  unfold State.rootTyOf at same
  cases h : st.rootVer r <;> cases k : (callContinuation σ st info).rootVer r
  · rfl
  · obtain ⟨_, ty⟩ := Writes.version_typed w' k
    rw [h, k, Option.bind_some, ty] at same
    cases same
  · obtain ⟨_, ty⟩ := Writes.version_typed w h
    rw [h, k, Option.bind_some, ty] at same
    cases same
  · rfl

theorem call_rooted (laws : StateLaws σ) (wf : st.WellFormed = true) (formed : info.formedIn st = true) :
    (callContinuation σ st info).formalsRooted = true := by
  have rooted : st.formalsRooted = true := by
    simp only [CallInfo.formedIn, CallInfo.argumentsFormed, Bool.and_eq_true] at formed
    exact formed.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  have w := wellFormed_iff.1 wf
  have added := callContinuation_wf laws w formed
  have known := (callContinuation_quiet laws w formed).1.known.trans
    (callValued_inv laws w (callFormed_of formed)).rooted.known
  have formal := JoinCovered.formal_same wf added.2.wellFormed known
  simp only [State.formalsRooted, List.all_eq_true, Option.all_eq_true, Bool.and_eq_true] at rooted ⊢
  rintro ⟨r, ver⟩ mem d hd x hx
  have now : ((callContinuation σ st info).rootVer r).isSome = true := ExitProof.lookup_isSome_of_mem mem
  rw [call_roots laws wf formed] at now
  obtain ⟨old, at_⟩ := Option.isSome_iff_exists.1 now
  obtain ⟨⟨present, own⟩, entry⟩ := rooted (r, old) (mem_of_lookup st.roots at_) d
    ((formal r).symm.trans hd) x hx
  exact ⟨⟨(call_roots laws wf formed x).trans present, by rw [formal x]; exact own⟩, added.1.kept.has entry⟩

variable {a b : ArrivalAt σ} {args : SValuation → Prop} {x root ver : String}

/-- A result read by a declaration or an update has the value and
type supplied by the call. -/
theorem result_value (laws : StateLaws σ) (wf : st.WellFormed = true) (formed : info.formedIn st = true)
    {a1 : ArrivalAt σ} {result : RootEntry σ.toRelSetting} (typed : ResultEntry σ info result)
    {v : SValuation} (from_ : FromCall st info a1 a result.held args v) :
    let S := callContinuation σ st info
    contentIn (evalAll σ v S) (S.canon info.result) = some result.held ∧ ValueTyped S v info.result := by
  obtain ⟨canon, ty⟩ := result_type laws wf formed
  obtain ⟨_, _, value, held, good⟩ := typed
  have content := from_.2.1
  rw [← canon] at content
  have stands : ValueTyped (callContinuation σ st info) v info.result := by
    intro g t hg ht
    rw [canon] at ht
    rw [← Option.some.inj (ty.symm.trans ht), ← Option.some.inj (content.symm.trans hg), held]
    exact typedHeld_of_typed laws good
  exact ⟨content, stands⟩

/-- The write that takes the result is the declaration in the continuation.
Every valuation admitted by the call gives it the same value. -/
theorem take_result (laws : StateLaws σ) (wf : st.WellFormed = true) (formed : info.formedIn st = true)
    (decl : (Act.declare x root info.result ver : Act σ).formedIn (callContinuation σ st info) = true)
    {a1 : ArrivalAt σ} {result : RootEntry σ.toRelSetting} (typed : ResultEntry σ info result)
    {act : ActId} (place : a.place root = some (.binding act root))
    (fresh : FreshPlacement (callContinuation σ st info) a (.binding act root))
    (put : a.store.put (.binding act root) (some result.held) = some b.store)
    (same : a.sameBut b) (unmarked : b.saved = none)
    (history : historyAfter (callContinuation σ st info) a b (.binding act root) (some result.held)
      (.write (.binding act root)) = true) :
    let S := callContinuation σ st info
    let d : Act σ := .declare x root info.result ver
    let prior := FromCall st info a1 a result.held args
    ActsTaken σ S [d] a b prior (FromAct S d a b prior) := by
  have after := (callContinuation_wf laws (wellFormed_iff.1 wf) formed).2.wellFormed
  refine taken_here ?_
  intro v from_ cover
  obtain ⟨content, stands⟩ := result_value laws wf formed typed from_
  have stored := OwnWriteTyped.declare_typed laws after decl cover (call_rooted laws wf formed)
    place content.symm stands put same.1 same.2.1 fresh
  refine ⟨Place.binding act root, by rw [same.2.1, place], ?_, same.1, same.2.2.1,
    fun _ _ => congrFun same.2.1 _, same.2.2.2, fresh, stored, ?_, rfl, fun _ loc => Option.some.inj (place.symm.trans loc), unmarked⟩
  · rw [content]
    exact put
  · rw [content]
    exact history

/-- A declaration leaves all referent versions alone. The measures read
after it likewise preserve the observations. -/
theorem declaration_follows (laws : StateLaws σ) (wf : st.WellFormed = true) {y : String}
    (formed : (Act.declare x root y ver : Act σ).formedIn st = true)
    (before : ∀ v, args v → CoversUnder σ st a v → versionsFollow σ st v a = true)
    {u : SValuation} (from_ : FromAct st (.declare x root y ver) a b args u)
    (cover : CoversUnder σ (st.perform (.declare x root y ver)).readMeasures b u) :
    versionsFollow σ (st.perform (.declare x root y ver)).readMeasures u b = true := by
  obtain ⟨v, batch, hv, cov, fresh, taken, keeps, _⟩ := from_
  have after := (perform_addsWF laws (wellFormed_iff.1 wf) _ formed).2.wellFormed
  have more := StateProof.measuresCover laws after
  have kept := readMeasures_kept (st.perform (.declare x root y ver))
  have was := versionsFollow_val (evalAll_supply v _ batch fresh) (before v hv cov)
  have now := follows_declare laws wf (coversUnder_supply batch fresh cov) formed taken keeps
    (covers_down laws after cover) was
  exact follows_same after more.1 more.2.1.1.1 kept.roots kept.known (fun _ _ => rfl) now cover

end Kernel.DescribeProof.ResultDeclaration
