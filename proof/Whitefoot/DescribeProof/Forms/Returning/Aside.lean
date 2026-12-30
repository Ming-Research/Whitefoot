import Whitefoot.DescribeProof.Forms.Acts
import Whitefoot.DescribeProof.Forms.Unreferred

/-! # A temporary binding outside the row store (#2124) -/

namespace Kernel

namespace FormsProof

open DescribeProof StateProof StateProof.Growing StateProof.ValueActs DescribeProof.Formed

section Spared

variable {σ : StateSetting}

/-- Each root of the state that holds a reference stands in the binding of its
name, and the reference selects no place of the binding `x` and has no support
there. -/
def Spares (st : State σ) (act : ActId) (a : ArrivalAt σ) (x : String) : Prop :=
  ∀ r ∈ st.roots, ∀ q, a.place r.1 = some q → ∀ held, a.store.get? q = some held → held.targets.isNone = false →
    q.root = .binding act r.1 ∧ ∀ p, p ∈ held.targets.getD [] ∨ p ∈ held.support.places → p.root ≠ .binding act x

/-- Neither a write of a whole root nor its leaving scope ends a reference that
is apart from it. -/
theorem spared_ends {held : Held} {x : Root}
    (off : ∀ p, p ∈ held.targets.getD [] ∨ p ∈ held.support.places → p.root ≠ x) :
    held.endedBy (.write ⟨x, []⟩) = false ∧ held.endedBy (.scopeEnd [x]) = false := by
  have each : ∀ ev : InvEv Place Root, (∀ hit, ev ≠ .other hit) →
      (∀ p : Place, p.root ≠ x → invalidates machineRel ev p = false ∧ rangePathEnds ev p = false) →
      held.endedBy ev = false := by
    intro ev plain apart
    have one : (held.targets.getD []).any (invalidates machineRel ev) = false := List.any_eq_false.2 fun p mem => by
      rw [(apart p (off p (.inl mem))).1]
      exact Bool.false_ne_true
    have two : held.support.endedBy ev = false := by
      have all : held.support.places.any (rangePathEnds ev) = false := List.any_eq_false.2 fun p mem => by
        rw [(apart p (off p (.inr mem))).2]
        exact Bool.false_ne_true
      cases ev with
      | other hit => exact absurd rfl (plain hit)
      | write _ => exact all
      | consume _ => exact all
      | scopeEnd _ => exact all
    unfold Held.endedBy
    rw [one, two]
    rfl
  refine ⟨each _ (fun _ h => by cases h) fun p ne => write_apart (Ne.symm ne),
    each _ (fun _ h => by cases h) fun p ne => ?_⟩
  have off : (p.root == x) = false := beq_eq_false_iff_ne.2 ne
  constructor
  · show ([x].any fun r => p.root == r) = false
    rw [List.any_cons, List.any_nil, off]
    rfl
  · show ([x].any fun r => p.root == r) = false
    rw [List.any_cons, List.any_nil, off]
    rfl

/-- The binding leaves, and the arrival stays as it is. -/
theorem leave_aside {st : State σ} {a : ArrivalAt σ} {act : ActId} {root : String}
    (at_ : a.place root = some (Place.binding act root)) (spares : Spares st act a root)
    (prior : SValuation → Prop) :
    ActsTaken σ st [.leave root] a a prior (FromAct st (.leave root) a a prior) := by
  refine taken_here fun v _ _ => ⟨rfl, fun n mem gone => ?_, ?_⟩
  · have known : st.has n.name = true := has_of_mem (show n ∈ st.nodes from mem)
    rw [known] at gone
    cases gone
  · have leaving : a.leaving root = [.binding act root] := by
      unfold ArrivalAt.leaving
      rw [at_]
      rfl
    unfold historyLeft
    rw [leaving]
    simp only [validAfter, List.all_eq_true, Option.all_eq_true, Bool.or_eq_true, beq_iff_eq]
    intro r mem q at'
    refine .inr fun held got => ?_
    cases refers : held.targets.isNone with
    | true => exact .inl rfl
    | false =>
      obtain ⟨_, off⟩ := spares r mem q at' held got refers
      refine .inr ?_
      show σ.refValid a.history q.root =
        (σ.refValid a.history q.root && !held.endedBy (.scopeEnd [.binding act root]))
      rw [(spared_ends off).2, Bool.not_false, Bool.and_true]

end Spared

end FormsProof

end Kernel
