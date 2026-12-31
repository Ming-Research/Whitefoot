module

public import Whitefoot.StateProof.SourceMeasures
public import Whitefoot.StateProof.ReturnMeasures
public import Whitefoot.StateProof.AtomicMeasures

/-! # Measures in the facts of source edges -/

@[expose] public section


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

variable {C P : Type} [BEq P] [SymCode C P σ] {c : C} {derive : State σ → Obligation → Bool}
    {p q : P} {s : State σ} {v : SValuation} {a b : ArrivalAt σ} {prior out : SValuation → Prop}

-- Only the selected predecessor supplies a valuation.
theorem selected_measures {j : String} {fork : P} {inputs : List (P × List (Act σ))} {i : Nat} {acts : List (Act σ)}
    (laws : StateLaws σ) (cells : SourceCells σ) (forms : TransfersFormed σ c derive)
    (edge : SymCode.into c q = .join j fork inputs) (selected : inputs[i]? = some (p,acts))
    (atP : stateAt c derive p = some s) (taken : ActsTaken σ s acts a b prior out)
    (source : ∀ act ∈ acts, EdgeShape act) (wf : s.WellFormed = true)
    (input : prior v) (cov : CoversUnder σ s a v) (typed : MeasuresTyped σ s v) :
    ∃ w, out w ∧ KeepsInputs s v w ∧ (s.applyAll acts).namesJoin j = false ∧
      CoversUnder σ (s.applyAll acts) b w ∧ MeasuresTyped σ (s.applyAll acts) w ∧
      ActInputs σ s acts a b v w :=
by
  obtain ⟨formed,fresh⟩ := forms.join _ _ _ _ _ _ _ edge (List.mem_of_getElem? selected) atP
  obtain ⟨w,done,keep,after,measures,trace⟩ :=
    acts_measures laws taken wf formed input cov typed (fun act h => edge_demands laws cells (source act h))
  exact ⟨w,done,keep,fresh,after.2,measures,trace⟩

/-- Use the returned valuation as the input of the following acts. The two
traces keep the intermediate choices available for version proofs. -/
theorem continuation_measures {before after : List (Act σ)} {info : CallInfo σ} {a1 a2 : ArrivalAt σ}
    {args : SValuation → Prop} {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    (laws : StateLaws σ) (cells : SourceCells σ) (forms : TransfersFormed σ c derive)
    (edge : SymCode.into c q = .continuation p before info after) (atP : stateAt c derive p = some s)
    (start : ActsTaken σ s before a a1 prior args)
    (returned : ∀ u, args u → CoversUnder σ (s.applyAll before) a1 u →
      CallReturned σ (s.applyAll before) info u a1 a2 params result ∧ ReturnArgs σ (s.applyAll before) info u params)
    (res : ResultEntry σ info result)
    (posts : PostconditionsAtReturn σ info (returnFrame σ params result a1.store a2.store a2.history))
    (invs : InvariantsAtReturn σ info (returnFrame σ params result a1.store a2.store a2.history))
    (finish : ActsTaken σ (callContinuation σ (s.applyAll before) info) after a2 b
      (FromCall (s.applyAll before) info a1 a2 result.held args) out)
    (source : ∀ act ∈ before ++ after, EdgeShape act) (wf : s.WellFormed = true)
    (input : prior v) (cov : CoversUnder σ s a v) (typed : MeasuresTyped σ s v) :
    ∃ u z w, ActInputs σ s before a a1 v u ∧
      FromCall (s.applyAll before) info a1 a2 result.held args z ∧
      ActInputs σ (callContinuation σ (s.applyAll before) info) after a2 b z w ∧
      out w ∧ KeepsInputs s v w ∧
      CoversUnder σ ((callContinuation σ (s.applyAll before) info).applyAll after) b w ∧
      MeasuresTyped σ ((callContinuation σ (s.applyAll before) info).applyAll after) w :=
by
  obtain ⟨pre,call,post⟩ := forms.call _ _ _ _ _ _ edge atP
  obtain ⟨u,passed,keep₁,⟨wf₁,cov₁⟩,typed₁,left⟩ :=
    acts_measures laws start wf pre input cov typed
      (fun act h => edge_demands laws cells (source act (List.mem_append_left _ h)))
  obtain ⟨completed,arguments⟩ := returned u passed cov₁
  obtain ⟨z,origin,keep₂,cov₂,typed₂⟩ :=
    call_measures laws wf₁ call passed cov₁ completed arguments res posts invs typed₁
  obtain ⟨adds,formed⟩ := callContinuation_wf laws (wellFormed_iff.mp wf₁) call
  obtain ⟨w,done,keep₃,raw,measures,right⟩ :=
    acts_measures laws finish formed.wellFormed post origin cov₂ typed₂
      (fun act h => edge_demands laws cells (source act (List.mem_append_right _ h)))
  refine ⟨u,z,w,left,origin,right,done,?_,raw.2,measures⟩
  have sub := (Identities.acts_ok laws before s wf pre).1
  have kept := Identities.keeps_down wf₁ formed.wellFormed adds.nodes keep₃
  intro n hn
  exact (keep₁ n hn).trans (Identities.keeps_down wf wf₁ sub
    (fun m hm => (keep₂ m hm).trans (kept m hm)) n hn)

end Kernel.StateProof
