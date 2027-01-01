module

public import Whitefoot.DescribeProof.Expressions.ExchangeTransfer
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
