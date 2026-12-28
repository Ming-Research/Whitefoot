import Whitefoot.DescribeProof.Forms.Carrying
import Whitefoot.DescribeProof.Forms.Formals
import Whitefoot.DescribeProof.Forms.RowEnd
import Whitefoot.DescribeProof.RootTypes.Roots

/-!
# Leaving the operands held over a call (part L8, #2187)

The return has already recorded its writes. The symbolic leaves of held
operands may use that same history provided no still valid reference of
another root selects an operand or depends on it for its path. Each such
leave removes an ordinary binding, so the versions of the remaining roots
follow the store through the leaves and the continuation's measure reads.
-/

namespace Kernel.DescribeProof

open FormsProof StateProof _root_.Kernel.DescribeProof.Formed

variable {σ : StateSetting} {S : State σ} {b : ArrivalAt σ}

/-- Only the references at roots still present and valid can be affected
by the end of a binding's scope. Include their range and key supports. -/
theorem history_left_at_return {x : String}
    (away : ∀ r ∈ S.roots, r.1 ≠ x → ∀ p, b.place r.1 = some p →
      ∀ h, b.store.get? p = some h → h.targets.isNone = false →
      σ.refValid b.history p.root = true →
      ∀ q : Place, q ∈ h.targets.getD [] ∨ q ∈ h.support.places → q.root ∉ b.leaving x) :
    historyLeft S b b x = true := by
  simp only [historyLeft, validAfter, List.all_eq_true, Option.all_eq_true, Bool.or_eq_true, beq_iff_eq]
  intro r mem p at_
  by_cases same : r.1 = x
  · exact .inl same
  refine .inr fun h get => ?_
  cases own : h.targets.isNone with
  | true => exact .inl rfl
  | false =>
    refine .inr ?_
    cases valid : σ.refValid b.history p.root with
    | false => rfl
    | true =>
      have off : h.endedBy (.scopeEnd (b.leaving x)) = false := by
        apply Bool.eq_false_iff.2
        intro ends
        obtain ⟨q, sel, hit⟩ := ended_scope.1 ends
        exact away r mem same p at_ h get own valid q sel hit
      rw [off]
      rfl

private theorem take_return_leaves (gone : List (Act σ)) (wf : S.WellFormed = true)
    (each : ∀ a ∈ gone, ∃ x, a = .leave x ∧ S.formal? x = none ∧ historyLeft S b b x = true)
    {inputs : SValuation → Prop}
    (follow : ∀ v, inputs v → CoversUnder σ S b v → versionsFollow σ S v b = true) :
    ∃ out, ActsTaken σ S gone b b inputs out ∧
      ∀ v, out v → CoversUnder σ (S.applyAll gone) b v → versionsFollow σ (S.applyAll gone) v b = true := by
  induction gone generalizing S inputs with
  | nil => exact ⟨inputs, .nil S b inputs, follow⟩
  | cons a gone ih =>
    obtain ⟨x, rfl, own, left⟩ := each a List.mem_cons_self
    have after := Extend.wellFormed_iff.2 (Extend.leave_wf (Extend.wellFormed_iff.1 wf) x).2
    obtain ⟨out, rest, follows⟩ := ih after (fun act mem => by
      obtain ⟨y, rfl, plain, valid⟩ := each act (List.mem_cons_of_mem _ mem)
      refine ⟨y, rfl, leave_own plain, List.all_eq_true.2 fun r hr => ?_⟩
      exact List.all_eq_true.1 valid r (mem_leave.1 hr).1) (leave_follows (a' := b) wf own follow)
    refine ⟨out, .cons S (.leave x) gone b b b inputs out ?_ rest, follows⟩
    refine fun v _ _ => ⟨[], fun _ _ => rfl, rfl, fun n mem absent => ?_, left⟩
    have known : S.has n.name = true := has_of_mem (show n ∈ S.nodes from mem)
    rw [known] at absent
    cases absent

theorem held_operands_leave (laws : StateLaws σ) (wf : S.WellFormed = true) (named : FormalsNamed S)
    {gone : List (Act σ)}
    (each : ∀ a ∈ gone, ∃ x pos, a = .leave (binderName x pos) ∧ historyLeft S b b (binderName x pos) = true)
    {inputs : SValuation → Prop}
    (follow : ∀ v, inputs v → CoversUnder σ S b v → versionsFollow σ S v b = true) :
    ∃ out, ActsTaken σ S gone b b inputs out ∧
      ∀ v, out v → CoversUnder σ (S.applyAll gone).readMeasures b v →
        versionsFollow σ (S.applyAll gone).readMeasures v b = true := by
  have all : AllLeave gone := by
    intro a mem
    obtain ⟨x, pos, eq, _⟩ := each a mem
    exact ⟨_, eq⟩
  obtain ⟨out, taken, follows⟩ := take_return_leaves gone wf (fun a mem => by
    obtain ⟨x, pos, eq, valid⟩ := each a mem
    refine ⟨_, eq, ?_, valid⟩
    cases formal : S.formal? (binderName x pos) with
    | none => rfl
    | some d => exact absurd (named.named formal) (RootTypes.binder_no_referent _ _ _)) follow
  refine ⟨out, taken, fun v hv cover => ?_⟩
  have after := leaves_wellFormed all wf
  have more := StateProof.measuresCover laws after
  have kept := readMeasures_kept (S.applyAll gone)
  exact follows_same after more.1 more.2.1.1.1 kept.roots kept.known (fun _ _ => rfl)
    (follows v hv (covers_down laws after cover)) cover

end Kernel.DescribeProof
