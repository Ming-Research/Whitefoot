import Whitefoot.DescribeProof.Expressions.ExchangeOrigins

/-!
# Validity of the first operand across a consumed index [REF-2, OP-11]

The destination and the keys have different reasons to survive.
The destination still has a root after the walk. A local key set
cannot be in the consumed integer, even in a proper subplace.
-/

namespace Kernel.DescribeProof

open StateProof

variable {σ : StateSetting} {s : Store} {p q : Place} {g : Held}

/-- The physical slots have one root even for a slice of a saved run.
An inherited selector can instead be protected by entry separation. -/
theorem exchange_consume_spares {idx : String → Option Int} {ty : σ.Ty} {path : SPath}
    (selected : selectedPlace σ s idx ty g path = some q)
    (slots : ∀ b es ks, g = .range b es ks → ExchangeSlots b.toPlace es)
    (other : q.root ≠ p.root)
    (keys : ∀ x ∈ g.selectors, x.root ≠ p.root) :
    g.endedBy (.consume p) = false := by
  obtain ⟨e, shape, above⟩ := FormsProof.selected_below selected
  have away : e.root ≠ p.root := fun eq => other ((covers_iff.1 above).1.trans eq)
  have avoid : ∀ x ∈ g.selectors, p.covers x = false := fun x hx =>
    Bool.eq_false_iff.2 fun hit => keys x hx (covers_iff.1 hit).1
  unfold Held.endedBy
  rw [Bool.or_eq_false_iff]
  rcases shape with ⟨ks, rfl⟩ | ⟨b, es, ks, rfl, mem⟩
  · constructor
    · refine List.any_eq_false.2 fun x hx hit => ?_
      have eq : x = e := List.mem_singleton.1 hx
      subst x
      exact away (covers_iff.1 (show p.covers e = true from hit)).1
    · change ks.any (rangePathEnds (.consume p)) = false
      exact List.any_eq_false.2 fun x hx hit => Bool.eq_false_iff.1 (avoid x hx) hit
  · obtain ⟨stem, each⟩ := slots b es ks rfl
    obtain ⟨i, he⟩ := each e mem
    subst e
    have base : b.toPlace.root ≠ p.root := away
    constructor
    · refine List.any_eq_false.2 fun x hx hit => ?_
      obtain ⟨j, rfl⟩ := each x hx
      exact base (covers_iff.1 (show p.covers (b.toPlace.below (stem ++ [j])) = true from hit)).1
    · change (b.toPlace :: ks).any (rangePathEnds (.consume p)) = false
      refine List.any_eq_false.2 fun x hx hit => ?_
      rcases List.mem_cons.1 hx with rfl | key
      · exact base (covers_iff.1 (show p.covers b.toPlace = true from hit)).1
      · exact Bool.eq_false_iff.1 (avoid x key) hit

/-- Use the exact history of this consumption. The two sources of
selector evidence may be mixed within a single reference. -/
theorem exchange_consume_valid {st : State σ} {a a' : ArrivalAt σ}
    {idx : String → Option Int} {ty : σ.Ty} {path : SPath}
    {bits : Nat} {signed : Bool} {z : Int}
    (integer : a.store.root? p.root = some (.owned (.int bits signed z)))
    (selected : selectedPlace σ a.store idx ty g path = some q)
    (slots : ∀ b es ks, g = .range b es ks → ExchangeSlots b.toPlace es)
    (other : q.root ≠ p.root)
    (keys : ∀ x ∈ g.selectors, x.root ≠ p.root ∨ selectorBacked (a.store.get? x) = true)
    {r : String × String} (mem : r ∈ st.roots) {h : Place} (placed : a.place r.1 = some h)
    (away : h ≠ p) (got : a.store.get? h = some g) (refers : g.targets.isNone = false)
    (live : σ.refValid a.history h.root = true)
    (after : historyAfter st a a' p none (.consume p) = true) :
    σ.refValid a'.history h.root = true := by
  have spared := exchange_consume_spares selected slots other fun x hx =>
    (keys x hx).elim id (exchange_index_misses integer)
  have valid := (Bool.and_eq_true_iff.mp after).1
  simp only [validAfter, List.all_eq_true, Option.all_eq_true, Bool.or_eq_true, beq_iff_eq] at valid
  rcases valid r mem h placed with eq | here
  · exact (away eq).elim
  rcases here g got with none_ | same
  · rw [refers] at none_
    cases none_
  · simpa only [live, spared, Bool.not_false, Bool.and_true] using same

end Kernel.DescribeProof
