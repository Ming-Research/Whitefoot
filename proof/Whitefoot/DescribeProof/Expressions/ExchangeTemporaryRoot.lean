module

public import Whitefoot.DescribeProof.Expressions.ExchangeDestination
public import Whitefoot.DescribeProof.Expressions.ExchangeSpots
public import Whitefoot.DescribeProof.HeldReferences.NumberThrough

/-! # Rebuild an unbound reference's paths from its ordinary root [OP-11] -/

@[expose] public section

namespace Kernel.DescribeProof

open StateProof StateProof.Growing StateProof.Extend FormsProof HeldReferences

variable {σ : StateSetting} {S T : State σ} {v w : SValuation} {a b : ArrivalAt σ}
  {p q base : Place} {y : Owned} {g : Held} {ref root old : String}
  {ty tr bt : σ.Ty} {tg : RefTarget} {steps : Path} {path : SPath}
  {A : Place → σ.Ty → Prop}

/-- The old paths may have started at several bindings. The type
at the common root gives each slot a path even if an intervening
write replaced the version of a binding. -/
theorem exchange_temporary_root (laws : StateLaws σ) (wf : S.WellFormed = true)
    (write : Writes.Wrote S T a w root old bt base p steps (some (.owned y)))
    (cv : CoversUnder σ S a v) (alive : AliveNumbers S v a A)
    (put : a.store.put p (some (.owned y)) = some b.store) (places : b.place = a.place)
    (safe : p.covers q = true → p = q)
    (empty : S.holdersOf ref = []) (resolves : TemporaryResolves σ S v a ref)
    (valid : referenceValid S a v ref = true) (known : S.placesKnown ref = true)
    (content : contentIn (evalAll σ v S) (S.canon ref) = some g)
    (typed : S.tyOf (S.canon ref) = some tr) (refer : σ.referent tr = some ty)
    (one : (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) = [tg])
    (sel : selectedPlace σ a.store (contentIndex (evalAll σ v S)) ty g (path.canonical S.canon) = some q)
    (ordinary : S.formal? tg.root = none) (writable : tg.writable = true)
    (slots : ∀ run es ks, g = .range run es ks → ExchangeSlots run.toPlace es) :
    ∀ x ∈ g.typedPlaces ty, (ownedAt b.store x.1).isSome = true ∧
      ∃ u ∈ rootSpots σ T w b tg, LedFrom σ b.store u.1 u.2 x.1 x.2 := by
  obtain ⟨t,only,target,_,paths⟩ := resolves empty g tr ty content typed refer
  cases (List.cons.inj (one.symm.trans only)).1
  obtain ⟨start,k,loc,ver,roots⟩ := HeldReferences.target_root cv target
  obtain ⟨rt,hasType⟩ := tyOf_of_has (has_of_isVer (wf_rootVer wf _ (mem_of_lookup _ ver)))
  obtain ⟨whole,atRoot⟩ := alive.root tg.root k start rt (mem_of_lookup _ ver) ordinary loc hasType
  obtain ⟨n,now,type⟩ := exchange_version_type wf write tg.root k rt ver hasType
  have own : T.formal? tg.root = none := by
    unfold State.formal? at ordinary ⊢
    rw [write.rooted.names,write.rooted.known,ordinary]
  have spot : (start,rt) ∈ rootSpots σ T w b tg := by
    apply List.mem_append_left
    simp [own,places,loc,now,type]
  intro x mem
  have inRun := places_held mem
  have off : p.covers x.1 = true → p = x.1 := by
    obtain ⟨e,shape,above⟩ := selected_below sel
    rcases shape with ⟨ks,rfl⟩ | ⟨run,es,ks,rfl,_⟩
    · rw [List.mem_singleton.1 (show x.1 ∈ [e] from inRun)]
      exact spared_above safe above
    exact (slots run es ks rfl).selected sel safe _ inRun
  obtain ⟨u,value⟩ := Option.isSome_iff_exists.1 (paths x mem).1
  obtain ⟨value',there⟩ := exchange_occupied (a := a) (b := b) put (ownedAt_get value) off
  refine ⟨by rw [there]; rfl,(start,rt),spot,?_⟩
  rcases number_reference_spots laws wf cv alive (has_of_tyOf typed) valid resolves known one content typed refer writable x mem with
    way | ⟨_,d,formal,_⟩
  · have above : start.covers x.1 = true := covers_iff.2 ⟨roots _ (.inr inRun),by rw [whole]; simp⟩
    obtain ⟨suffix,eq,steps'⟩ := aligned_leads laws alive.aligned atRoot way above
    refine ⟨suffix,eq,ReferencesSelect.leads_put put ?_ steps'⟩
    rw [← eq]
    exact off
  · rw [ordinary] at formal
    cases formal

/-- The version of an ordinary root may have changed. Recompute the
run target and every path in the new store from the original interval. -/
theorem exchange_temporary_run (laws : StateLaws σ) (wf : S.WellFormed = true)
    (write : Writes.Wrote S T a w root old bt base p steps (some (.owned y)))
    (cv : CoversUnder σ S a v) (alive : AliveNumbers S v a A)
    (put : a.store.put p (some (.owned y)) = some b.store) (places : b.place = a.place)
    (safe : p.covers q = true → p = q)
    (empty : S.holdersOf ref = []) (resolves : TemporaryResolves σ S v a ref)
    (valid : referenceValid S a v ref = true) (known : S.placesKnown ref = true)
    {run : RunBase} {es ks : List Place}
    (content : contentIn (evalAll σ v S) (S.canon ref) = some (.range run es ks))
    (typed : S.tyOf (S.canon ref) = some tr) (refer : σ.referent tr = some ty)
    (one : (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) = [tg])
    (sel : selectedPlace σ a.store (contentIndex (evalAll σ v S)) ty (.range run es ks)
      (path.canonical S.canon) = some q)
    (ordinary : S.formal? tg.root = none) (slots : ExchangeSlots run.toPlace es)
    (writable : tg.writable = true)
    (memo : evalAll σ w S = evalAll σ v S) (same : w.place = v.place) (took : w.took = v.took)
    {tp : σ.Ty} (led : HeldReferences.Reached σ a.store A p tp) :
    TemporaryResolves σ T w b ref := by
  have paths := exchange_temporary_root laws wf write cv alive put places safe empty resolves valid
    known content typed refer one sel ordinary writable (by rintro _ _ _ eq; cases eq; exact slots)
  obtain ⟨t,only,target,kept,_⟩ := resolves empty _ tr ty content typed refer
  cases (List.cons.inj (one.symm.trans only)).1
  have carry : Carried S T v w :=
    ⟨wf,write.wf.wellFormed,write.rooted.adds,write.rooted.known,fun _ _ => by rw [write.rooted.canon],
      fun _ _ => by rw [memo],took,same⟩
  have has_ := has_of_tyOf typed
  have mem := (List.mem_filter.1 (show tg ∈
      (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) by
    rw [one]; exact List.mem_singleton_self _)).1
  have ok := targetsOf_ok (wellFormed_iff.1 wf) S.nodes.length ref tg mem
  have alike := ClauseReads.target_alike wf wf write.wf.wellFormed (fun _ h => h) write.rooted.adds.nodes
    (fun _ => rfl) (fun r => by unfold State.formal?; rw [write.rooted.names,write.rooted.known])
    carry.inputs ok (fun _ => by rw [same]) (exchange_version_type wf write tg.root) target
  intro _ h tr' ty' value type refers
  rw [write.rooted.canon,carry.content has_,content] at value
  rw [write.rooted.canon,carry.type has_,typed] at type
  cases value
  cases type
  cases Option.some.inj (refer.symm.trans refers)
  refine ⟨tg,(filter_carried carry (known_of_content content) has_).trans one,?_,?_,paths⟩
  · rw [alike.at_]
    obtain ⟨e,shape,above⟩ := selected_below sel
    rcases shape with ⟨_,bad⟩ | ⟨_,_,_,eq,inside⟩
    · cases bad
    cases eq
    obtain ⟨_,_,_,_,runAt⟩ := targetAt_run target
    have anchor := spared_above safe (covers_through (runAt.each e inside).1 above)
    refine targetAt_moved ?_ ?_ ?_ (writable_ordinary writable) target
    · intro start k rt parent q0 x hp hr ht hb ne found hx over
      rw [List.mem_singleton.1 hx] at over
      refine source_kept laws alive.aligned led put found ?_ (spared_above anchor over) (fun h => nomatch h)
      rw [unprojected ordinary] at hb
      cases Option.some.inj hb
      intro _ z hz _
      cases List.mem_singleton.1 hz
      exact .inl (alive.root tg.root k start rt (mem_of_lookup _ hr) ordinary (cv.2.1 ▸ hp) ht).2
    · intro _ _ _ _ _ _ _ _ _ eq
      cases eq
    · intro pos upper _ here
      obtain ⟨x,hx,over⟩ := upper
      rw [List.mem_singleton.1 hx] at over
      obtain ⟨u,got⟩ := Option.isSome_iff_exists.1 here
      exact Option.isSome_iff_exists.2 (exchange_occupied (a := a) (b := b) put (ownedAt_get got)
        (spared_above anchor over))
  · unfold InputsKept
    rw [write.rooted.adds.joins]
    exact kept

end Kernel.DescribeProof
