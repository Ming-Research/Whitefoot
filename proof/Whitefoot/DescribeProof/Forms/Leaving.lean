module

public import Whitefoot.DescribeProof.Forms.Edges

/-!
# Roots leave scope in any order (part L8, #2025)

The arrivals at the end of an edge, where bindings leave scope one by one, have
as histories one trace with the ends made so far, all in one event. So what an
arrival counts as valid follows from which bindings have left and not from their
order, and each leaving keeps the validity `historyLeft` asks (`leave_step`).
The first arrival, which has the history the acts before gave it, counts the
same as that trace where nothing refers into the bindings that are ended there
already (`leaves_first`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open OtherSteps

section Trace

variable {t : History} {b : Root} {rs : List Root}

/-- The end of the scopes of `rs`, as `Reader.validAt` adds it to a trace. -/
abbrev endOf (rs : List Root) : Event := ⟨[], .scopeEnd rs, [], false⟩

/-- A reference ends with the scopes of `rs` where one of them has a place it
selects, its range base or a selecting key set. -/
theorem ended_scope {held : Held} : held.endedBy (.scopeEnd rs) = true ↔
    ∃ q : Place, (q ∈ held.targets.getD [] ∨ q ∈ held.support.places) ∧ q.root ∈ rs := by
  have one : ∀ q : Place, invalidates machineRel (.scopeEnd rs) q = true ↔ q.root ∈ rs := fun q => by
    simp [invalidates, machineRel]
  have two : ∀ q : Place, rangePathEnds (.scopeEnd rs) q = true ↔ q.root ∈ rs := fun q => by
    simp [rangePathEnds, invalidates, rangePathRel]
  have support : held.support.endedBy (.scopeEnd rs) = held.support.places.any (rangePathEnds (.scopeEnd rs)) := rfl
  unfold Held.endedBy
  rw [support, Bool.or_eq_true, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro (⟨q, mem, hit⟩ | ⟨q, mem, hit⟩)
    · exact ⟨q, .inl mem, (one q).1 hit⟩
    · exact ⟨q, .inr mem, (two q).1 hit⟩
  · rintro ⟨q, mem | mem, hit⟩
    · exact .inl ⟨q, mem, (one q).2 hit⟩
    · exact .inr ⟨q, mem, (two q).2 hit⟩

/-- Which references are valid after the scopes of `rs` end. -/
theorem valid_scope {held : Held}
    (last : refValid t b = true → ∃ i, lastBind t b = some (i, held.targets.getD [], held.support)) (off : b ∉ rs) :
    refValid (t.push (endOf rs)) b = (refValid t b && !held.endedBy (.scopeEnd rs)) :=
  DescribeProof.valid_after_change (ev := .scopeEnd rs) last rfl (fun _ _ _ h => nomatch h)
    (Bool.eq_false_iff.2 fun h => off (List.contains_iff_mem.1 h))

/-- The end of scopes nothing refers into ends no reference but those in the
scopes. -/
theorem valid_scope_apart (away : ∀ x ∈ rs, Unreferred t x) (off : b ∉ rs) :
    refValid (t.push (endOf rs)) b = refValid t b := by
  have same : lastBind (t.push (endOf rs)) b = lastBind t b := last_unbinding fun _ _ _ h => nomatch h
  rw [Bool.eq_iff_iff]
  constructor
  · exact DescribeProof.valid_before same
  · intro valid
    obtain ⟨i, ts, base, last⟩ := ConsumeKeeps.lastBind_of_valid valid
    obtain ⟨old, at_, is⟩ := last_event last
    have far : ∀ q, q ∈ ts ∨ q ∈ base.places → q.root ∉ rs := fun q mem there =>
      away q.root there i old at_ b ts base is q mem rfl
    refine Creation.valid_push last valid (endOf rs) same (fun ev h => ?_)
      (Creation.completes_none fun o ends => nomatch ends)
    have h : some (InvEv.scopeEnd rs) = some ev := h
    cases h
    refine ⟨List.any_eq_false.2 fun q mem => ?_, ?_, Bool.eq_false_iff.2 fun h => off (List.contains_iff_mem.1 h)⟩
    · simpa [invalidates, machineRel] using far q (.inl mem)
    · show base.places.any (rangePathEnds (.scopeEnd rs)) = false
      refine List.any_eq_false.2 fun q mem => ?_
      simpa [rangePathEnds, invalidates, rangePathRel] using far q (.inr mem)

end Trace

section Leaves

variable {σ : StateSetting} {st : State σ} {act : ActId} {t : History} {ends : List Root} {a : ArrivalAt σ}

variable (st act t a) in
/-- A reference a root of the state holds stands in the whole of the binding of
that name, and where the trace has it as valid it is the last put there. -/
def RefsLast : Prop :=
  ∀ r ∈ st.roots, ∀ q, a.place r.1 = some q → ∀ held, a.store.get? q = some held → held.targets.isNone = false →
    q = .binding act r.1 ∧ (refValid t (.binding act r.1) = true →
      ∃ i, lastBind t (.binding act r.1) = some (i, held.targets.getD [], held.support))

theorem mem_leave {root : String} {r : String × String} :
    r ∈ (st.leave root).roots ↔ r ∈ st.roots ∧ r.1 ≠ root := by
  show r ∈ st.roots.filter (·.1 != root) ↔ _
  rw [List.mem_filter, bne_iff_ne]

theorem RefsLast.leave (h : RefsLast st act t a) (root : String) : RefsLast (st.leave root) act t a :=
  fun r mem => h r (mem_leave.1 mem).1

theorem mem_ended {x : Root} : x ∈ endedIn st act ends ↔ x ∈ ends ∧ ∀ r ∈ st.roots, x ≠ .binding act r.1 := by
  unfold endedIn
  rw [List.mem_filter, List.all_eq_true]
  simp only [bne_iff_ne]

/-- What an arrival counts as valid at a root of the state. -/
theorem valid_at {b : ArrivalAt σ} : Reader.validAt st act t ends b = true ↔ ∀ r ∈ st.roots,
    σ.refValid b.history (.binding act r.1) = refValid (t.push (endOf (endedIn st act ends))) (.binding act r.1) := by
  unfold Reader.validAt
  rw [List.all_eq_true]
  simp only [beq_iff_eq]

/-- An arrival with the trace's own references counts as the trace does with
the ends of the bindings that are no roots, where nothing refers into them. -/
theorem leaves_first
    (valid : ∀ r ∈ st.roots, σ.refValid a.history (.binding act r.1) = refValid t (.binding act r.1))
    (away : ∀ x ∈ endedIn st act ends, Unreferred t x) : Reader.validAt st act t ends a = true :=
  valid_at.2 fun r mem => (valid r mem).trans
    (valid_scope_apart away fun there => (mem_ended.1 there).2 r mem rfl).symm

/-- A root leaves scope: the next arrival has as its history the trace with the
ends of all that have left. The root is a binding whose end the row has on this
way, or one no valid reference of the activation selects a place of, as those that only
acts have. -/
theorem leave_step_by {hist : Array Event → σ.History} (reads : ReadsTrace σ hist) {root : String}
    (valid : Reader.validAt st act t ends a = true) (refs : RefsLast st act t a)
    (place : a.place root = some (.binding act root))
    (known : Root.binding act root ∈ ends ∨ OwnUnselected t act (.binding act root)) :
    ∃ h, historyLeft st a { a with history := h } root = true ∧
      Reader.validAt (st.leave root) act t ends { a with history := h } = true ∧
      RefsLast (st.leave root) act t { a with history := h } ∧
      ∀ b, σ.refValid h b = refValid (t.push (endOf (endedIn (st.leave root) act ends))) b := by
  refine ⟨hist (t.push (endOf (endedIn (st.leave root) act ends))), ?_, valid_at.2 fun r _ => (reads _ _).1,
    refs.leave root, fun b => (reads _ b).1⟩
  have leaving : a.leaving root = [.binding act root] := by
    unfold ArrivalAt.leaving
    rw [place]
    rfl
  simp only [historyLeft, validAfter, List.all_eq_true, Option.all_eq_true, Bool.or_eq_true, beq_iff_eq]
  intro r mem q at_
  by_cases same : r.1 = root
  · exact .inl same
  refine .inr fun held there => ?_
  cases owned : held.targets.isNone with
  | true => exact .inl rfl
  | false =>
    refine .inr ?_
    obtain ⟨rfl, last⟩ := refs r mem q at_ held there owned
    have now := valid_scope (rs := endedIn (st.leave root) act ends) last
      fun there => (mem_ended.1 there).2 r (mem_leave.2 ⟨mem, same⟩) rfl
    have before := valid_scope (rs := endedIn st act ends) last fun there => (mem_ended.1 there).2 r mem rfl
    show σ.refValid (hist _) (.binding act r.1) =
      (σ.refValid a.history (.binding act r.1) && !held.endedBy (.scopeEnd (a.leaving root)))
    rw [(reads _ _).1, valid_at.1 valid r mem, now, before, leaving, Bool.and_assoc]
    cases was : refValid t (.binding act r.1) with
    | false => rfl
    | true =>
      obtain ⟨i, last⟩ := last was
      rw [Bool.true_and, Bool.true_and, ← Bool.not_or]
      congr 1
      rw [Bool.eq_iff_iff, Bool.or_eq_true, ended_scope, ended_scope, ended_scope]
      constructor
      · rintro ⟨q, sel, gone⟩
        obtain ⟨gone, off⟩ := mem_ended.1 gone
        by_cases mine : q.root = .binding act root
        · exact .inr ⟨q, sel, by rw [mine]; exact List.mem_cons_self⟩
        · refine .inl ⟨q, sel, mem_ended.2 ⟨gone, fun x hx eq => ?_⟩⟩
          by_cases it : x.1 = root
          · exact mine (by rw [eq, it])
          · exact off x (mem_leave.2 ⟨hx, it⟩) eq
      · rintro (⟨q, sel, gone⟩ | ⟨q, sel, gone⟩)
        · obtain ⟨gone, off⟩ := mem_ended.1 gone
          exact ⟨q, sel, mem_ended.2 ⟨gone, fun x hx => off x (mem_leave.1 hx).1⟩⟩
        · have mine := List.mem_singleton.1 gone
          rcases known with known | known
          · refine ⟨q, sel, mem_ended.2 ⟨by rw [mine]; exact known, fun x hx eq => ?_⟩⟩
            rw [mine] at eq
            exact (mem_leave.1 hx).2 (Root.binding.inj eq).2.symm
          · exact absurd mine (known _ _ _ _ last was q sel)

/-- Leave a root while retaining the validity and reference invariants. -/
theorem leave_step_own {hist : Array Event → σ.History} (reads : ReadsTrace σ hist) {root : String}
    (valid : Reader.validAt st act t ends a = true) (refs : RefsLast st act t a)
    (place : a.place root = some (.binding act root))
    (known : Root.binding act root ∈ ends ∨ OwnUnselected t act (.binding act root)) :
    ∃ h, historyLeft st a { a with history := h } root = true ∧
      Reader.validAt (st.leave root) act t ends { a with history := h } = true ∧
      RefsLast (st.leave root) act t { a with history := h } := by
  obtain ⟨h, left, valid', refs', _⟩ := leave_step_by reads valid refs place known
  exact ⟨h, left, valid', refs'⟩

/-- `leave_step_own` where no valid reference of any activation selects a place of
the root. -/
theorem leave_step {hist : Array Event → σ.History} (reads : ReadsTrace σ hist) {root : String}
    (valid : Reader.validAt st act t ends a = true) (refs : RefsLast st act t a)
    (place : a.place root = some (.binding act root))
    (known : Root.binding act root ∈ ends ∨ Unselected t (.binding act root)) :
    ∃ h, historyLeft st a { a with history := h } root = true ∧
      Reader.validAt (st.leave root) act t ends { a with history := h } = true ∧
      RefsLast (st.leave root) act t { a with history := h } :=
  leave_step_own reads valid refs place (known.imp_right fun un => un.own)

end Leaves

end FormsProof

end Kernel
