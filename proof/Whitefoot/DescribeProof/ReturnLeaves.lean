import Whitefoot.OwnProofs.FrameSteps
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

/-- If the last binding still has an index in the earlier trace, it
was already the last binding there. Its validity goes back with it. -/
theorem caller_binding_before {r : Root} {t : History} {new : List Event}
    {i : Nat} {ts : List Place} {base : RefSupport}
    (old : i < t.size)
    (last : lastBind (t ++ new.toArray) r = some (i, ts, base))
    (valid : refValid (t ++ new.toArray) r = true) :
    lastBind t r = some (i, ts, base) ∧ refValid t r = true := by
  induction new generalizing t with
  | nil => simpa using And.intro last valid
  | cons e new ih =>
    rw [ConsumeKeeps.append_cons_toArray] at last valid
    have older : i < (t.push e).size := by rw [Array.size_push]; exact Nat.lt_succ_of_lt old
    obtain ⟨before, was⟩ := ih older last valid
    have same : lastBind (t.push e) r = lastBind t r := by
      by_cases bound : ∃ us path, e.kind = .refBind r us path
      · obtain ⟨us, path, kind⟩ := bound
        rw [Creation.last_push, kind] at before
        simp only [beq_self_eq_true, ite_true] at before
        exact absurd (congrArg Prod.fst (Option.some.inj before)) (Nat.ne_of_gt old)
      · rw [Creation.last_push]
        cases kind : e.kind with
        | refBind q us path =>
          have ne : q ≠ r := fun eq => bound ⟨us, path, by rw [kind, eq]⟩
          simp [ne]
        | _ => rfl
    exact ⟨same.symm.trans before, valid_before same was⟩

/-- A held operand consumed by the argument row can leave after the
call. Its absence from valid targets and supports need only be checked
on the trace just after the row, before entering the callee. -/
theorem held_history_after_call {hist : History → σ.History} (reads : ReadsTrace σ hist)
    {act : ActId} {x : String} (placed : b.place x = some (.binding act x))
    {P : Type} {made : Machine P} {s : StrandId} {events : List RowEvent} {endTrace : History}
    (history : b.history = hist endTrace)
    (refs : RefsLast S act endTrace b)
    (quiet : FrameSteps.Quiet act made.trace endTrace)
    (spent : ∀ r i ts base, lastBind (made.emit s (events.map RowEvent.toEvKind)).trace r = some (i, ts, base) →
      refValid (made.emit s (events.map RowEvent.toEvKind)).trace r = true →
      ∀ q : Place, q ∈ ts ∨ q ∈ base.places → q.root ≠ .binding act x)
    {new : List Event} (trace : endTrace = (made.emit s (events.map RowEvent.toEvKind)).trace ++ new.toArray) :
    historyLeft S b b x = true := by
  subst endTrace
  refine history_left_at_return fun r mem _ p at_ h get ref valid q sel => ?_
  obtain ⟨rfl, bound⟩ := refs r mem p at_ h get ref
  rw [history, (reads _ _).1] at valid
  obtain ⟨i, last⟩ := bound valid
  have earlier := OtherSteps.last_below ((quiet r.1).symm.trans last)
  have below : i < (made.emit s (events.map RowEvent.toEvKind)).trace.size := by
    obtain ⟨es, appended, _⟩ := OtherSteps.emit_appends made s (events.map RowEvent.toEvKind)
    rw [appended, Array.size_append]
    exact Nat.lt_of_lt_of_le earlier (Nat.le_add_right _ _)
  obtain ⟨before, old⟩ := caller_binding_before below last valid
  have leaving : b.leaving x = [.binding act x] := by
    unfold ArrivalAt.leaving
    rw [placed]
    rfl
  rw [leaving]
  exact fun hit => spent _ i _ _ before old q sel (List.mem_singleton.1 hit)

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
