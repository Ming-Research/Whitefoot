import Whitefoot.StateProof.CheckedOperands
import Whitefoot.StateProof.PointReads
import Whitefoot.StateProof.CallReads

/-!
# The physical source of a mapped contract measure

Both the point and the return map know a selected target in the original
state. Follow that selection into the state preparing the occurrence,
but use the version map specific to the requested store.
-/

namespace Kernel.ContractMeasures

open StateProof StateProof.Growing

variable {σ : StateSetting} {st b s : State σ} {v w : SValuation} {entry store : Store}
  {S : Bool → Store} {versions : String → Option String} {whole : Bool}
  {ref original : String} {q : Place} {ks : List Place} {ty : σ.Ty}

/-- The version and the physical path refer to the same root and store.
The path may start at a projection. -/
structure Chosen (s : State σ) (w : SValuation) (entry store : Store)
    (versions : String → Option String) (whole : Bool) (ref : String)
    (q : Place) (ks : List Place) (ty : σ.Ty) (tg : RefTarget) (p : Place) (base : σ.Ty) : Prop where
  one : (s.targetsOf s.nodes.length ref).filter (RefTarget.selected w (evalAll σ w s)) = [tg]
  source : SourceAt (evalAll σ w s) s.tyOf store (s.projectionOf tg.root) p base ty tg (.ref q ks)
  version : ∀ ver, versions tg.root = some ver →
    VersionOf s (evalAll σ w s) entry store tg.root ver p whole ∧ s.tyOf ver = some base

theorem choose (C : Around st b s v w entry S)
    (targets : s.targetsOf s.nodes.length ref = st.targetsOf st.nodes.length original)
    (selected : SelectedSource σ st v store original (.ref q ks) ty)
    (version : ∀ root ver0 p base, v.place root = some p → st.rootVer root = some ver0 →
      st.tyOf ver0 = some base → ∀ ver, versions root = some ver →
        VersionOf s (evalAll σ w s) entry store root ver p whole ∧ s.tyOf ver = some base) :
    ∃ tg p base, Chosen s w entry store versions whole ref q ks ty tg p base := by
  obtain ⟨tg, one, physical⟩ := selected
  have member : tg ∈ st.targetsOf st.nodes.length original := by
    have mem : tg ∈ (st.targetsOf st.nodes.length original).filter
        (RefTarget.selected v (evalAll σ v st)) := by rw [one]; exact List.mem_cons_self
    exact (List.mem_filter.1 mem).1
  obtain ⟨p, ver, base, place, current, decl, source⟩ := C.source member physical
  refine ⟨tg, p, base, ?_, source, version _ _ _ _ place current decl⟩
  rw [targets]
  refine Eq.trans ?_ one
  exact List.filter_congr (fun _ h => C.selected h)

/-- At a point, an entry occurrence reads the saved entry version.
Reading a renamed argument does not alter the target list. -/
theorem point_choice {a : ArrivalAt σ} {ev : String → Option String} {time : Bool}
    (C : PointReads.AroundPoint st s v a)
    (roots : ∀ r ver, st.rootVer r = some ver → ∀ p, v.place r = some p →
      RootAgreement s (evalAll σ v s) a.entry a.store r ver p)
    (saved : PointReads.EntryVers st ev)
    (targets : s.targetsOf s.nodes.length ref = st.targetsOf st.nodes.length original)
    (selected : SelectedSource σ st v (PointReads.legStore a time) original (.ref q ks) ty) :
    ∃ tg p base, Chosen s v a.entry (PointReads.legStore a time) (if time then ev else s.rootVer)
      time ref q ks ty tg p base := by
  refine choose C targets selected ?_
  intro root ver0 p base place current decl ver hv
  apply PointReads.point_version (b := time) C roots place current decl
  cases time with
  | true =>
    obtain ⟨name, valid, same⟩ := saved root ver hv
    exact ⟨name, valid, same ver0 current⟩
  | false =>
    change s.rootVer root = some ver at hv
    rw [State.rootVer, C.grow.kept.roots] at hv
    exact Option.some.inj (hv.symm.trans current)

/-- At return, entry refers to the state immediately before the call.
The exit version is the one installed by the call's writes. -/
theorem return_choice {time : Bool}
    (C : Around st b s v w entry S) (valid : st.readsVal ref = true)
    (selected : SelectedSource σ st v (S time) ref (.ref q ks) ty) :
    ∃ tg p base, Chosen s w entry (S time) (if time then st.rootVer else s.rootVer)
      false ref q ks ty tg p base := by
  refine choose C (C.targets C.grow (Grow.refl _) valid) selected ?_
  intro root ver0 p base place current decl ver hv
  apply CallReads.call_version (a := time) C place current decl
  cases time with
  | true => exact hv
  | false =>
    change s.rootVer root = some ver at hv
    rw [State.rootVer, C.grow.kept.roots] at hv
    exact hv

theorem Chosen.plain (laws : StateLaws σ) {tg : RefTarget} {p : Place} {base : σ.Ty}
    (choice : Chosen s w entry store versions whole ref q ks ty tg p base)
    (capture : tg.capture = .plain) (plain : s.projectionOf tg.root = none) :
    selectedPlace σ store (contentIndex (evalAll σ w s)) base (.ref p) tg.path = some q ∧
      pathTy σ base tg.path = some ty := by
  rcases choice.source with ⟨_, ⟨t, path, same⟩, parent, held, selects⟩ |
    ⟨saved, _⟩ | ⟨_, other, _⟩ | ⟨_, _, _, _, element, _⟩
  · rw [plain] at held
    cases Option.some.inj held
    exact ⟨selects, by rw [laws.same_ty _ _ same]; exact path⟩
  · rw [capture] at saved
    cases saved
  · exact absurd capture other
  · rw [capture] at element
    cases element

end Kernel.ContractMeasures

namespace Kernel.ContractMeasures

open StateProof StateProof.Growing

variable {σ : StateSetting}

/-- Agreement in the supplied frame includes the case of an undefined
field. In that case a successful check would contradict the original
read, without needing any facts about inactive routes. -/
theorem Chosen.agrees (laws : StateLaws σ) {st s t : State σ} {v : SValuation}
    {entry now store : Store} {history : σ.History} {versions : String → Option String}
    {whole : Bool} {ref actual : String} {b : Binding} {suffix : SPath}
    {target : RefTarget} {p q : Place} {ks : List Place} {W : Owned} {src base ty : σ.Ty}
    (choice : Chosen st v entry store versions whole ref q ks base target p src)
    (capture : target.capture = .plain) (plain : st.projectionOf target.root = none)
    (well : st.WellFormed = true) (later : t.WellFormed = true) (more : Grow s t)
    (made : st.checkedBase versions ref actual suffix b.label = some (s, b.checked))
    (found : pathFrom actual b.base = some suffix)
    (named : st.isVal actual = true) (indices : suffix.subscripts.all st.isVal = true)
    (positions : ∀ i ∈ suffix.subscripts,
      MappedContent σ t v (frameOf σ t (evalAll σ v t) entry now history) i)
    (typeOf : st.tyOf actual = some base)
    (partType : pathTy σ base (suffix.canonical st.canon) = some ty)
    (absent : defaultHeld σ ty = none)
    (held : Holds1 t v actual W base) (typed : σ.typed W base = true)
    (chooses : v.choosesIn st) (stored : ownedAt store q = some W)
    (older : ∀ sv, st.measureSource versions ref suffix b.label = some (ty, sv) →
      ∀ n : SNode σ, n.kind = .val sv → n.ty = ty → ∀ y ∈ n.reads, st.has y = true) :
    evalVal σ.toRelSetting (frameOf σ t (evalAll σ v t) entry now history)
        (.measure (.name b.checked) b.label) =
      evalVal σ.toRelSetting (frameOf σ t (evalAll σ v t) entry now history)
        (.measure b.base b.label) := by
  cases original : evalVal σ.toRelSetting (frameOf σ t (evalAll σ v t) entry now history)
      (.measure b.base b.label) with
  | none =>
    cases done : evalVal σ.toRelSetting (frameOf σ t (evalAll σ v t) entry now history)
        (.measure (.name b.checked) b.label) with
    | none => rfl
    | some z =>
      have someValue := checked_original laws made found well later more named indices typeOf partType absent done
      rw [original] at someValue
      contradiction
  | some z =>
    obtain ⟨first, leads⟩ := choice.plain laws capture plain
    obtain ⟨u, actualPart, _, number⟩ := plain_occurrence laws well later more made found indices
      positions typeOf partType absent held typed (Option.isSome_iff_exists.2 ⟨z, original⟩)
      chooses choice.one choice.version capture plain first leads stored older
    exact (held_number later actualPart entry now history b.label).trans (number.symm.trans original)

end Kernel.ContractMeasures
