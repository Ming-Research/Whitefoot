module

public import Whitefoot.DescribeProof.Expressions.ExchangeHistory
public import Whitefoot.DescribeProof.Expressions.ThroughFound

/-!
# Recomputing the second exchange address [OP-11]

A write may version more roots than the one it changed. Track types
at every new version and keep the selection of the original target.
-/

@[expose] public section

namespace Kernel.DescribeProof

open StateProof StateProof.Growing StateProof.Extend FormsProof HeldReferences

variable {σ : StateSetting} {S T : State σ} {v w : SValuation} {a b : ArrivalAt σ}
  {p q base : Place} {x y : Owned} {g : Held} {ref root old : String}
  {ty tr tp bt : σ.Ty} {tg : RefTarget} {steps : Path} {path : SPath}
  {A : Place → σ.Ty → Prop}

theorem exchange_occupied (put : a.store.put p (some (.owned y)) = some b.store)
    (second : a.store.get? q = some (.owned x)) (safe : p.covers q = true → p = q) :
    ∃ u, ownedAt b.store q = some u := by
  by_cases equal : p = q
  · subst p
    exact ⟨y,ownedAt_some (get?_put_self put)⟩
  by_cases above : q.covers p = true
  · obtain ⟨same,tail,eq⟩ := covers_iff.1 above
    have below : p = q.below tail := by cases p; cases q; simp_all only [Place.below, Place.mk.injEq]
    cases tail with
    | nil => exact (equal (by simpa [Place.below] using below)).elim
    | cons i rest =>
      rw [below] at put
      obtain ⟨_,_,u,_,_,_,found⟩ := owned_put put
      exact ⟨u,found⟩
  have off : p.covers q = false := Bool.eq_false_iff.2 fun hit => equal (safe hit)
  exact ⟨x,(ownedAt_put put (by simp [Place.overlaps,off,above])).trans (ownedAt_some second)⟩

theorem exchange_version_type (wf : S.WellFormed = true)
    (write : Writes.Wrote S T a w root old bt base p steps (some (.owned y)))
    (r k : String) (t : σ.Ty) (was : S.rootVer r = some k) (typed : S.tyOf k = some t) :
    ∃ n, T.rootVer r = some n ∧ T.tyOf n = some t := by
  obtain ⟨n,now⟩ := Option.isSome_iff_exists.1 (write.keeps r (by rw [was]; rfl))
  refine ⟨n,now,?_⟩
  by_cases same : r = root
  · subst r
    cases Option.some.inj (was.symm.trans write.rootVer)
    exact (write.mine _ (mem_of_lookup _ now) rfl).1.trans (write.oldTy.symm.trans typed)
  · obtain ⟨_,before,_,eq⟩ := write.current r n same now
    cases Option.some.inj (was.symm.trans before)
    exact eq.trans ((tyOf_cases wf write.wf.wellFormed write.rooted.adds.nodes (.inl (has_of_tyOf typed))).trans typed)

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

/-- A held reference also needs the selectors to survive. -/
theorem exchange_destination (laws : StateLaws σ) (wf : S.WellFormed = true)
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
    (slots : ∀ b es ks, g = .range b es ks → ExchangeSlots b.toPlace es)
    (keys : ∀ key ∈ g.selectors, p.covers key = false) :
    (T.targetsOf T.nodes.length ref).filter (RefTarget.selected w (evalAll σ w T)) = [tg] ∧
    contentIn (evalAll σ w T) (T.canon ref) = some g ∧ T.tyOf (T.canon ref) = some tr ∧
    HeldReferences.Settled σ T w b.store (Spared p A) tg g ty ∧
    selectedPlace σ b.store (contentIndex (evalAll σ w T)) ty g (path.canonical T.canon) = some q := by
  have spared := spares_of_event (w := .value ref) (y := some (.owned y)) (by intro h; cases h)
    ((exchange_ended_iff (selected_below sel) slots safe).2 keys)
  exact exchange_moved_target laws wf write memo places took al led put safe one content typed settled sel spared

end Kernel.DescribeProof
