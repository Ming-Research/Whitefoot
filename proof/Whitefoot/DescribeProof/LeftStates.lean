module

public import Whitefoot.DescribeProof.ClauseReads.Carried
public import Whitefoot.DescribeProof.Expressions.ActsRead
public import Whitefoot.DescribeProof.Forms.Held

/-!
# The state an atomic statement leaves is judged where it leaves it (#2011)

Each edge out of an atomic statement's block ends the root that holds the
object's state. Acceptance reads that root there, as a value of its own name,
and judges the invariants of the state's type of it (`typeInvariantRejections`,
`left_judged`). So the value the store holds at the root's place at that arrival
meets those invariants (`left_met`) [SHARE-2, INV-2].
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace LeftStates

open StateProof StateProof.Growing StateProof.ValueActs

variable {σ : StateSetting}

/-- The name acceptance reads an object's state by. -/
def stateName (st : State σ) : String := st.unused "the object's state"

/-! ## What acceptance judged -/

theorem walkActs_mem (a : Act σ) (post : List (Act σ)) : ∀ (pre : List (Act σ)) (st : State σ),
    (st.applyAll pre, a) ∈ st.walkActs (pre ++ a :: post)
  | [], _ => List.mem_cons_self
  | x :: pre, st => List.mem_cons_of_mem _ (walkActs_mem a post pre (st.perform x))

/-- The root of a statement's object is one acceptance judges where it leaves. -/
theorem atomic_root {c : SrcCode σ} {derives : State σ → Obligation → Bool} {p : SPt} {st : Option (State σ)}
    {acts : List (Act σ)} {root ver site : String} {ty : σ.Ty} (transfer : (p, st, acts) ∈ c.transfers derives)
    (mem : .atomic root ver ty site ∈ acts) : (p.fn, root) ∈ c.atomicRoots derives :=
  List.mem_flatMap.2 ⟨_, transfer, List.mem_filterMap.2 ⟨_, mem, rfl⟩⟩

/-- Where an edge leaves an atomic statement's block, acceptance judged the
invariants of the root's type of its value, read there. -/
theorem left_judged {c : SrcCode σ} {derives : State σ → Obligation → Bool}
    (h : typeInvariantRejections c derives = []) {p : SPt} {st : State σ} {pre post : List (Act σ)} {root ver : String}
    (transfer : (p, some st, pre ++ .leave root :: post) ∈ c.transfers derives)
    (atomic : (p.fn, root) ∈ c.atomicRoots derives) (at_ : (st.applyAll pre).rootVer root = some ver) {ty : σ.Ty}
    (type : (st.applyAll pre).tyOf ver = some ty) (carries : σ.carries ty ≠ []) :
    judgeCarried derives ((st.applyAll pre).perform (.read (stateName (st.applyAll pre)) root [])) ty
      (stateName (st.applyAll pre)) = [] := by
  unfold typeInvariantRejections at h
  dsimp only at h
  have left := (List.append_eq_nil_iff.1 h).2
  have here := List.flatMap_eq_nil_iff.1 left _ transfer
  dsimp only at here
  unfold refusedAt at here
  have faults := List.map_eq_nil_iff.1 here
  have one := List.flatMap_eq_nil_iff.1 faults _ (walkActs_mem _ post pre st)
  dsimp only at one
  rw [ite_eq_left (List.contains_iff_mem.2 atomic)] at one
  have one := List.flatMap_eq_nil_iff.1 one root (List.mem_singleton.2 rfl)
  unfold judgeLeft at one
  rw [at_, Option.bind_some, type] at one
  dsimp only at one
  rw [ite_eq_right (by simpa using carries)] at one
  split at one
  · exact one
  · cases one

/-! ## The read of the state -/

/-- The name is new to the state. -/
theorem stateName_fresh (laws : StateLaws σ) (st : State σ) : st.fresh (stateName st) = true := by
  obtain ⟨-, new, alias_⟩ := unused_apart st "the object's state" []
  have plain := madeName_not_const laws (MadeName.unused st (madeName_of (s := "the object's state") (by decide)) [])
  obtain ⟨t, ht⟩ := unused_begins st "the object's state" []
  have first : "the object's state".toList = 't' :: "he object's state".toList := by decide
  have no : ∀ q : String, (q.toList.head?.any fun c => decide (c ≠ 't')) = true →
      (st.unused "the object's state" []).startsWith q = false := by
    intro q hq
    cases hs : (st.unused "the object's state" []).startsWith q with
    | false => rfl
    | true =>
      rw [String.startsWith_string_iff, ht, first] at hs
      obtain ⟨u, hu⟩ := hs
      cases e : q.toList with
      | nil =>
        rw [e] at hq
        cases hq
      | cons c l =>
        rw [e] at hu hq
        have same : c = 't' := (List.cons.inj hu).1
        rw [same] at hq
        cases hq
  have made : State.madeByTransfer (st.unused "the object's state" []) = false := by
    unfold State.madeByTransfer
    rw [no "entry " (by decide), no "v " (by decide), no (State.alternateReadName "v ") (by decide), no "&" (by decide),
      no "K " (by decide), no "exit " (by decide)]
    rfl
  show st.fresh (st.unused "the object's state" []) = true
  unfold State.fresh
  rw [new, alias_, made, plain]
  rfl

/-- The read is formed. -/
theorem state_read_formed (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {root ver : String}
    (own : st.formal? root = none) (at_ : st.rootVer root = some ver) :
    (Act.read (σ := σ) (stateName st) root []).formedIn st = true := by
  have version := StateProof.Extend.root_isVer (StateProof.Extend.wellFormed_iff.1 wf) at_
  have type : (st.versionType root []).isSome = true := by
    unfold State.versionType
    rw [at_, Option.bind_some]
    unfold State.isVer at version
    split at version
    · next found =>
      rw [found]
      rfl
    · cases version
  show (st.fresh (stateName st) && st.capturePath root [] && (st.formal? root).all _) = true
  unfold State.capturePath
  rw [stateName_fresh laws st, own, type]
  rfl

/-- The value read has the version's type, and it is of that type. -/
theorem state_read_typed (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {name root ver : String}
    (formed : (Act.read (σ := σ) name root []).formedIn st = true) (own : st.formal? root = none)
    (at_ : st.rootVer root = some ver) {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v) {p : Place}
    (place : a.place root = some p) {h : Held} (there : a.store.get? p = some h) {ty : σ.Ty}
    (type : st.tyOf ver = some ty) :
    typedHeld σ h ty = true ∧
      (st.perform (.read name root [])).tyOf ((st.perform (.read name root [])).canon name) = some ty ∧
      (st.perform (.read name root [])).names = st.names := by
  have fresh : st.fresh name = true := by
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact formed.1.1
  have wf' := (perform_wf transfersExtend laws wf formed).2
  have known : st.versionRead root [] = true := versionRead_none [] own
  have performed : st.perform (.read name root []) = st.readVer name ver [] := by
    show st.readPlace name root [] = _
    unfold State.readPlace State.readInto State.projectionOf
    rw [ite_eq_left known, at_, own]
    rfl
  rw [performed] at wf' ⊢
  obtain ⟨q, atq, agrees⟩ := covers.2.2.2.1 (root, ver) (StateProof.mem_of_lookup _ at_)
  have atq : a.place root = some q := atq
  obtain rfl := Option.some.inj (place.symm.trans atq)
  have agrees : RootAgreement st _ _ _ root ver _ := agrees
  unfold RootAgreement at agrees
  rw [own] at agrees
  obtain ⟨same, typedAs, _⟩ := agrees
  have content : contentIn (evalAll σ v st) ver = some h := same.symm.trans there
  have typed : typedHeld σ h ty = true := typedAs h ty there type
  obtain ⟨n, mem, is, nty, -, -⟩ := version_named laws wf fresh wf' type content typed
  obtain ⟨new, alias_, made, _⟩ := fresh_parts fresh
  refine ⟨typed, ?_, (readVer_named laws (readable_of_wf wf) new (Option.isNone_iff_eq_none.mp alias_)
    (ne_entry_of_made made) ver []).spec.kept.names⟩
  rw [← is, tyOf_of_mem (wf_parts wf').1 mem, nty]

/-- Where a state judged as `left_judged` says covers an arrival, the value the
store holds at the root's place meets the invariants of the root's type. -/
theorem left_met (laws : StateLaws σ) {derives : State σ → Obligation → Bool} (sound : DerivesSound σ derives)
    (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none)
    {st : State σ} (wf : st.WellFormed = true) {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v)
    (folds : StoresFold a)
    (stand : ∀ x, (σ.constant x).isSome = true → (a.store.get? ⟨.constant x, []⟩).isSome = true)
    (kept : ConstantsKept σ.toRelSetting a.entry a.store)
    (apart : ∀ x, (σ.constant x).isSome = true → st.names.lookup x = none)
    {root ver : String} (own : st.formal? root = none) (at_ : st.rootVer root = some ver) {p : Place}
    (place : a.place root = some p) {w : Owned} (there : a.store.get? p = some (.owned w)) {ty : σ.Ty}
    (type : st.tyOf ver = some ty)
    (carriers : σ.carries ty ≠ [] → σ.referent ty = none ∧ ∀ b s z, w ≠ .int b s z)
    (judged : σ.carries ty ≠ [] →
      judgeCarried derives (st.perform (.read (stateName st) root [])) ty (stateName st) = [])
    (history : σ.History) (r : Root) : InvariantsMet σ history a.store r w ty := by
  by_cases bare : σ.carries ty = []
  · intro k hk
    rw [bare] at hk
    cases hk
  have formed := state_read_formed laws wf own at_
  have valid : holderValid a root = true := by
    unfold holderValid
    rw [place, Option.all_some, there]
    rfl
  obtain ⟨taken, content⟩ := named_after (prior := fun u => u = v) fun v' _ covers' =>
    whole_named laws wf formed own at_ covers' place there valid
  obtain ⟨wf', v', out, covers'⟩ := FormsProof.acts_covered laws taken wf
    (by simp only [State.actsFormed, formed, Bool.and_true]) ⟨v, rfl, covers⟩
  obtain ⟨typed, type', names⟩ := state_read_typed laws wf formed own at_ covers place there type
  exact ClauseReads.carried_met laws sound plain wf' covers' folds stand kept
    (fun x hx => (congrArg (List.lookup x) names).trans (apart x hx))
    ⟨(content v' out).1, ty, type', typed⟩ type' carriers (judged bare) history r

end LeftStates
end DescribeProof
end Kernel
