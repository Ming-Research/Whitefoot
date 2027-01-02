module

public import Whitefoot.DescribeProof.ResultDeclaration
public import Whitefoot.DescribeProof.WriteBackStore

/-!
# Taking the write of a returned value (part L8, #2187)

The destination saved by the machine is common to all valuations. For
each one, separation and the type of the value suffice for a direct
write. A write through a reference also needs the target's observations
typed, since the root can be a parameter's referent.
-/

@[expose] public section


namespace Kernel.DescribeProof.WriteBack

open FormsProof StateProof StateProof.Extend OwnWriteTyped ResultDeclaration

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ}
  {a1 a b : ArrivalAt σ} {args : SValuation → Prop} {result : RootEntry σ.toRelSetting}
  {p : Place} {ver : String} {path : SPath}

theorem direct (laws : StateLaws σ) (wf : st.WellFormed = true) (formed : info.formedIn st = true)
    (typed : ResultEntry σ info result) (put : a.store.put p (some result.held) = some b.store)
    (same : a.sameBut b) (unmarked : b.saved = none) {root : String} :
    let S := callContinuation σ st info
    let d : Act σ := .write root path (.value info.result) ver
    let prior := FromCall st info a1 a result.held args
    d.formedIn S = true → d.WritesTyped S →
    historyAfter S a b p (some result.held) (.write p) = true →
    (∀ v, prior v → CoversUnder σ S a v →
      S.formal? root = none ∧ placeUnder σ S v root path = some p ∧ WriteBackApart S v a d) →
    ActsTaken σ S [d] a b prior (FromAct S d a b prior) := by
  intro S d prior ok known history resolves
  refine taken_here ?_
  intro v hv cov
  obtain ⟨own, goes, check⟩ := resolves v hv cov
  obtain ⟨attributed, apart⟩ := check p goes
  obtain ⟨content, value⟩ := result_value laws wf formed typed hv
  have gives : WriteGives S (evalAll σ v S) (some result.held) (.value info.result) := ⟨content.symm, rfl⟩
  have at_ : WrittenAt S v a p (some result.held) d := ⟨goes, gives⟩
  have well := (callContinuation_wf laws (wellFormed_iff.mp wf) formed).2.wellFormed
  have stored := write_typed_of_apart laws well (call_rooted laws wf formed) ok cov at_ (r0 := root) rfl
    (a1 := b) put apart same.1 same.2.1
    (direct_typed laws well cov own known at_ (by intro eq; cases eq) (by rintro _ eq; cases eq; exact value)
      put same.2.1)
  refine ⟨p, some result.held, by simp [formalValid, own], goes, gives, put, same, attributed, apart, stored,
    history, by simp [leadsAlike, own], ?_, markKept_none unmarked, fun _ => unmarked⟩
  obtain ⟨_, old, _, _, _, _, _, _, W⟩ := OwnWriteApart.written_wrote laws well cov ok at_ (r := root) rfl put
  have mem := mem_of_lookup _ W.rootVer
  obtain ⟨p0, hp0, _⟩ := cov.2.2.2.1 (root, old) mem
  obtain ⟨ty, hty⟩ := tyOf_of_has (has_of_isVer (Growing.wf_rootVer well _ mem))
  obtain ⟨_, tq, _, _, pathed, _⟩ := write_led laws cov own mem W.rootVer hty hp0 goes
  have atType := (versionType_of well mem W.rootVer hty path).trans pathed
  intro g eq
  exact ⟨tq, atType, value g tq (content.trans eq) (known tq atType)⟩

/-- The write uses the single target selected in the returned store.
When it is a formal, the parameter's own observations are checked at
their entry positions. -/
theorem through (laws : StateLaws σ) (wf : st.WellFormed = true) (formed : info.formedIn st = true)
    (typed : ResultEntry σ info result) (put : a.store.put p (some result.held) = some b.store)
    (same : a.sameBut b) (unmarked : b.saved = none) {ref : String} :
    let S := callContinuation σ st info
    let d : Act σ := .through ref path (.value info.result) ver
    let prior := FromCall st info a1 a result.held args
    d.formedIn S = true → d.WritesTyped S →
    historyAfter S a b p (some result.held) (.write p) = true →
    (∀ v, prior v → CoversUnder σ S a v →
      WriteBackApart S v a d ∧ referenceValid S a v ref = true ∧ TemporaryResolves σ S v a ref ∧
      ∃ t, (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) = [t] ∧
        throughPlace σ S v a.store ref t path = some p ∧
        TargetStorage S a v ref t.root ∧ TargetRegions S a t.root) →
    ActsTaken σ S [d] a b prior (FromAct S d a b prior) := by
  intro S d prior ok known history resolves
  refine taken_here ?_ (.ordinary fun v hv cov => ⟨(resolves v hv cov).2.1, (resolves v hv cov).2.2.1⟩)
  intro v hv cov
  obtain ⟨check, valid, temp, t, only, goes, storage, regions⟩ := resolves v hv cov
  obtain ⟨attributed, apart⟩ := check t p only goes
  obtain ⟨content, value⟩ := result_value laws wf formed typed hv
  have owned : ∃ w, result.held = .owned w := by
    obtain ⟨_, _, w, eq, _⟩ := typed
    exact ⟨w, eq⟩
  have gives : WriteGives S (evalAll σ v S) (some result.held) (.value info.result) := ⟨content.symm, rfl⟩
  have at_ : WrittenAt S v a p (some result.held) d := ⟨⟨t, only, goes⟩, gives⟩
  have well := (callContinuation_wf laws (wellFormed_iff.mp wf) formed).2.wellFormed
  have rooted := call_rooted laws wf formed
  have stored := write_typed_of_apart laws well rooted ok cov at_ (r0 := t.root) ⟨t, only, rfl⟩
    (a1 := b) put apart same.1 same.2.1
    (through_typed laws well cov rooted goes known content.symm value owned storage regions put same.1 same.2.1)
  have picked := List.mem_filter.mp (only.symm ▸ List.mem_singleton_self t :
    t ∈ (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)))
  refine ⟨t, p, some result.held, picked.1, picked.2, only, .inl valid, goes, gives, put, same, attributed,
    apart, stored, history, temp.write, ?_, markKept_none unmarked, fun _ => unmarked⟩
  obtain ⟨c, rty, hc, hrty, sel⟩ := through_parts goes
  obtain ⟨there, _⟩ := storage c rty hc hrty
  obtain ⟨_, _, _, tq, _, _, pathed, _⟩ := selected_led laws sel there
  have atType : ((S.tyOf (S.canon ref)).bind σ.referent).bind (pathTy σ · path) = some tq := by
    rw [hrty, Option.bind_some]
    exact (ValueActs.pathTy_canonical S.canon path rty).symm.trans pathed
  intro g eq
  exact ⟨tq, atType, value g tq (content.trans eq) (known tq atType)⟩

end Kernel.DescribeProof.WriteBack
