module

public import Whitefoot.DescribeProof.Expressions.ExchangeEdit
public import Whitefoot.DescribeProof.Expressions.ExchangeChild

/-! # Transfer of the right operand through the first exchange write [OP-11] -/

@[expose] public section

namespace Kernel.DescribeProof

open StateProof StateProof.Growing StateProof.Extend FormsProof HeldReferences

variable {σ : StateSetting} {S T : State σ} {v w : SValuation} {a b : ArrivalAt σ}
  {p q base : Place} {y : Owned} {g : Held} {ref root old : String}
  {ty tr tp bt : σ.Ty} {tg : RefTarget} {steps : Path} {path : SPath}
  {A : Place → σ.Ty → Prop}

/-- The same selected target, physical path and referent type after
the first write, including a write into the very same aggregate. -/
theorem exchange_moved_target (laws : StateLaws σ) (wf : S.WellFormed = true)
    (write : Writes.Wrote S T a w root old bt base p steps (some (.owned y)))
    (memo : evalAll σ w S = evalAll σ v S) (places : w.place = v.place) (took : w.took = v.took)
    (al : Aligned σ a.store A) (led : HeldReferences.Reached σ a.store A p tp)
    (put : a.store.put p (some (.owned y)) = some b.store)
    (safe : p.covers q = true → p = q)
    (one : (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) = [tg])
    (content : contentIn (evalAll σ v S) (S.canon ref) = some g)
    (typed : S.tyOf (S.canon ref) = some tr)
    (settled : HeldReferences.Settled σ S v a.store A tg g ty)
    (sel : selectedPlace σ a.store (contentIndex (evalAll σ v S)) ty g (path.canonical S.canon) = some q)
    (spared : Spares p (some (.owned y)) (some g)) :
    (T.targetsOf T.nodes.length ref).filter (RefTarget.selected w (evalAll σ w T)) = [tg] ∧
    contentIn (evalAll σ w T) (T.canon ref) = some g ∧ T.tyOf (T.canon ref) = some tr ∧
    HeldReferences.Settled σ T w b.store (Spared p A) tg g ty ∧
    selectedPlace σ b.store (contentIndex (evalAll σ w T)) ty g (path.canonical T.canon) = some q := by
  have carry : Carried S T v w :=
    ⟨wf,write.wf.wellFormed,write.rooted.adds,write.rooted.known,fun _ _ => by rw [write.rooted.canon],
      fun _ _ => by rw [memo],took,places⟩
  have known := known_of_content content
  have has_ := has_of_tyOf typed
  have mem := (List.mem_filter.1 (show tg ∈
      (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) by
    rw [one]; exact List.mem_singleton_self _)).1
  have ok := targetsOf_ok (wellFormed_iff.1 wf) S.nodes.length ref tg mem
  have alike := ClauseReads.target_alike wf wf write.wf.wellFormed (fun _ h => h) write.rooted.adds.nodes
    (fun _ => rfl) (fun r => by unfold State.formal?; rw [write.rooted.names,write.rooted.known])
    carry.inputs ok (fun _ => by rw [places]) (exchange_version_type wf write tg.root) settled.at_
  refine ⟨(filter_carried carry known has_).trans one,?_,?_,
    settled_move alike (settled_put laws al led put spared settled),?_⟩
  · rw [write.rooted.canon,carry.content has_,content]
  · rw [write.rooted.canon,carry.type has_,typed]
  · obtain ⟨_,indices⟩ := known_subscripts (selectedPlace_indexed sel)
    rw [write.rooted.canon,selectedPlace_congr fun z hz => carry.index (indices z hz)]
    exact source_kept laws al led put sel (fun _ z hz _ => settled.places z hz) safe (fun h => nomatch h)

/-- For an unheld reference the old capture supplies its inputs.
Only a formal needs a surviving starting point besides the root. -/
def ExchangeOrigins (S T : State σ) (v w : SValuation) (a b : ArrivalAt σ) (ref : String) : Prop :=
  T.holdersOf ref = [] → S.holdersOf ref = [] ∧
    ∀ t g tr ty, (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) = [t] →
      contentIn (evalAll σ v S) (S.canon ref) = some g → S.tyOf (S.canon ref) = some tr →
      σ.referent tr = some ty → S.formal? t.root ≠ none →
      ∀ x ∈ g.typedPlaces ty, ∃ u ∈ rootSpots σ T w b t, LedFrom σ a.store u.1 u.2 x.1 x.2

theorem exchange_temporary_resolves
    (write : Writes.Wrote S T a w root old bt base p steps (some (.owned y)))
    (put : a.store.put p (some (.owned y)) = some b.store)
    (spared : Spares p (some (.owned y)) (some g))
    (before : TemporaryResolves σ S v a ref) (origins : ExchangeOrigins S T v w a b ref)
    (one : (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) = [tg])
    (content : contentIn (evalAll σ v S) (S.canon ref) = some g)
    (typed : S.tyOf (S.canon ref) = some tr) (refer : σ.referent tr = some ty)
    (now : (T.targetsOf T.nodes.length ref).filter (RefTarget.selected w (evalAll σ w T)) = [tg])
    (value : contentIn (evalAll σ w T) (T.canon ref) = some g)
    (type : T.tyOf (T.canon ref) = some tr)
    (target : targetAt σ T w b.store tg g ty = true)
    (storage : TargetStorage T b w ref tg.root) :
    TemporaryResolves σ T w b ref := by
  intro empty h t el val ht he
  cases Option.some.inj (value.symm.trans val)
  cases Option.some.inj (type.symm.trans ht)
  cases Option.some.inj (refer.symm.trans he)
  obtain ⟨unheld,formal⟩ := origins empty
  obtain ⟨_,selected,_,kept,_⟩ := before unheld g tr ty content typed refer
  cases (List.cons.inj (one.symm.trans selected)).1
  refine ⟨tg,now,target,?_,?_⟩
  · unfold InputsKept
    rw [write.rooted.adds.joins]
    exact kept
  obtain ⟨there,paths,_⟩ := storage g ty value (by rw [type]; exact refer)
  intro x mem
  refine ⟨spot_present there x mem,?_⟩
  by_cases own : S.formal? tg.root = none
  · obtain ⟨u,atRoot,way⟩ := paths x mem
    refine ⟨u,?_,way⟩
    unfold rootSpots
    apply List.mem_append_left
    unfold rootPlaces at atRoot
    rw [formal?_of_eq write.rooted.known write.rooted.names,own] at atRoot ⊢
    generalize (T.rootVer tg.root).bind T.tyOf = tyRoot at atRoot ⊢
    generalize b.place tg.root = loc at atRoot ⊢
    cases tyRoot <;> cases loc <;> exact atRoot
  obtain ⟨u,start,d,eq,way⟩ := formal tg g tr ty one content typed refer own x mem
  refine ⟨u,start,d,eq,ReferencesSelect.leads_put put ?_ way⟩
  rw [← eq]
  exact spared.held _ rfl x.1 (places_held mem)

end Kernel.DescribeProof
