import Whitefoot.StateProof.SourceMeasures
import Whitefoot.StateProof.AtomicMeasures

/-! # Measures in the facts of source edges -/

namespace Kernel.StateProof
open Extend DescribeProof.Formed

variable {σ : StateSetting}

/-- Source matches compare the scrutinee with variants or integer literals,
including constants reduced to integers. -/
def ArmLiteral : ArmPattern → Prop
  | .literal t => ∃ bits signed z, t = .lit bits signed z
  | _ => True

theorem arm_demands {pats : List ArmPattern} (patterns : ∀ p ∈ pats, ArmLiteral p)
    (x : String) (k : Nat) (site : String) :
    ActDemands (σ := σ) (.arm x pats k site) := by
  apply NoDemand.act
  intro s
  rw [State.perform]
  unfold State.arm
  dsimp only
  split
  · exact NoDemand.fact _ _ _ _ _ rfl
  · next t eq =>
    obtain ⟨_,_,_,rfl⟩ := patterns (.literal t) (List.mem_of_getElem? eq)
    exact NoDemand.fact _ _ _ _ _ rfl
  · refine foldl_inv (NoDemand s) _ ?_ s (NoDemand.refl s)
    rintro u ⟨p,i⟩ mem old
    have pat := patterns p (List.mem_of_mem_take (mem_of_mem_zipIdx mem))
    cases p with
    | variant => exact old.trans (NoDemand.fact _ _ _ _ _ rfl)
    | literal =>
      obtain ⟨_,_,_,rfl⟩ := pat
      exact old.trans (NoDemand.fact _ _ _ _ _ rfl)
    | other => exact old
  · exact NoDemand.refl _

def EdgeShape : Act σ → Prop
  | .arm _ pats _ _ => ∀ p ∈ pats, ArmLiteral p
  | act => sourceShape act = true

theorem edge_demands (laws : StateLaws σ) (cells : SourceCells σ) {act : Act σ}
    (shape : EdgeShape act) : ActDemands act := by
  cases act with
  | arm => exact arm_demands shape _ _ _
  | atomic => exact atomic_demands laws _ _ _ _
  | constant => exact NoDemand.act fun _ => NoDemand.constant _ _ _
  | binder => exact NoDemand.act fun _ => NoDemand.binderEdge _ _ _ _ _
  | leave => exact NoDemand.act fun _ => NoDemand.same rfl
  | write => exact NoDemand.act fun _ => NoDemand.write _ _ _ _ _
  | through => exact NoDemand.act fun _ => NoDemand.through _ _ _ _ _ _ _
  | declare =>
    apply NoDemand.act
    intro s
    rw [State.perform]
    unfold State.declare
    dsimp only
    split
    · exact NoDemand.same (addNode_facts _ _ _ _)
    · exact NoDemand.refl _
  | _ =>
    apply evaluation_demands cells
    exact Bool.or_eq_false_iff.mpr ⟨rfl, by rw [Bool.not_eq_false']; exact shape⟩

end Kernel.StateProof
