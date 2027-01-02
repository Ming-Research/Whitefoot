module

public import Whitefoot.DescribeProof.Forms.Plain
public import Whitefoot.DescribeProof.RootTypes.Rowed

/-!
# The rows of the returning group (part L8, #2124)

At a point of the returning group (`pointGroup`) one statement gives the row
and the edges, or the point is the first stage of a returned list or the second
row of a return or propagation that moves a part (`returning_row`).
`returning_phase` gives the phases of such a statement, and `returning_opening`
what its phase 0 evaluates.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {fn : SourceFn}
  {pt : SourcePt} {s0 : Tree}

theorem returning_row (caller : pt.caller = none) (fn_ : src.fn? pt.fn = some fn)
    (stands : stmtAt fn.body pt.pos = some s0) (group : pointGroup prm sp src pt = .returning) :
    (∃ pi rd fuel written, ReadAt prm sp src fn pt s0 pi rd fuel written ∧
      (DescribeProof.RootTypes.rowStmt fn pt.pos s0 = pi.stmt ∨
        pt.phase ≠ 0 ∧ (stagedList? prm src pt.fn s0.stmt).isSome = true ∧ pi.stmt = s0.stmt) ∧
      (pt.phase = 0 → rd = actReads prm sp src fn pt)) ∨
      (∃ x, listStage? prm src pt.fn s0.stmt pt.phase = some x ∧ pt.phase = 0 ∧ ∀ e, x.1.head? = some e →
        partMove? (scopeAt fn pt.pos) (.node "return_stmt" [e]) = none ∧ objectOf prm src e = none) ∨
      ∃ m, listStage? prm src pt.fn s0.stmt pt.phase = none ∧ partMove? (scopeAt fn pt.pos) s0.stmt = some m ∧
        pt.phase = afterPartMove ∧ openingGroup prm sp src pt.fn m.stmt = .returning := by
  obtain ⟨pi, info, stmt, scope, _⟩ := position_info stands
  unfold pointGroup at group
  simp only [fn_, Option.bind_some, info, stmt, scope] at group
  cases listed : listStage? prm src pt.fn s0.stmt pt.phase with
  | some x =>
    obtain ⟨es, i, second⟩ := x
    simp only [listed] at group
    refine .inr (.inl ⟨_, rfl, ?_⟩)
    by_cases first : pt.phase = 0
    · refine ⟨first, fun e head => ?_⟩
      have head : es.head? = some e := head
      rw [ite_eq_left first, head] at group
      dsimp only at group
      cases moved : partMove? (scopeAt fn pt.pos) (.node "return_stmt" [e]) with
      | some m => simp [moved] at group
      | none =>
        cases made : objectOf prm src e with
        | some o => simp [moved, made] at group
        | none => exact ⟨rfl, rfl⟩
    · rw [ite_eq_right first] at group
      cases group
  | none =>
    simp only [listed] at group
    by_cases second : ∃ m, statementMove? prm src pt.fn (scopeAt fn pt.pos) s0.stmt = some m ∧ pt.phase = afterPartMove
    · obtain ⟨m, moved, second⟩ := second
      refine .inr (.inr ⟨m, rfl, statementMove_some moved, second, ?_⟩)
      have first : ¬pt.phase = 0 := by
        rw [second]
        decide
      simp only [moved] at group
      rw [ite_eq_right first, ite_eq_left second] at group
      cases opening : openingGroup prm sp src pt.fn m.stmt <;> simp [opening] at group ⊢
    · left
      cases moved : statementMove? prm src pt.fn (scopeAt fn pt.pos) s0.stmt with
      | none =>
        obtain ⟨pi, eq, read⟩ := unrewritten_row_exact (sp := sp) caller fn_ stands listed moved
        refine ⟨pi, _, _, _, read, ?_, fun _ => rfl⟩
        unfold statementMove? at moved
        split at moved
        · next active =>
          refine .inr ⟨?_, active, eq⟩
          intro zero
          obtain ⟨es, present⟩ := Option.isSome_iff_exists.mp active
          simp [listStage?, zero, present] at listed
        · exact .inl ((DescribeProof.RootTypes.rowStmt_none moved).trans eq.symm)
      | some pm =>
        have first : pt.phase ≠ 0 := by
          intro zero
          simp only [moved] at group
          rw [ite_eq_left zero] at group
          cases group
        obtain ⟨pi, rd, fuel, written, eq, read⟩ :=
          moved_row_exact (sp := sp) caller fn_ stands listed moved first (fun at_ => second ⟨pm, moved, at_⟩)
        exact ⟨pi, rd, fuel, written, read, .inl ((DescribeProof.RootTypes.rowStmt_some (statementMove_some moved)).trans eq.symm),
          fun zero => absurd zero first⟩

/-- The phases of the returning group. -/
theorem returning_phase {name : String} {s : Tree} {phase : Nat} (group : stmtGroup prm sp src name s phase = .returning) :
    (phase = 0 ∧ openingGroup prm sp src name s = .returning) ∨ (phase = 4 ∨ phase = 9 ∨ phase = 14 ∨ phase = 17) ∨
      (phase = 13 ∧ (s.prod = "return_stmt" ∨ s.prod = "let_stmt")) ∨
      (phase = 1 ∧ (s.prod = "return_stmt" ∨ (propagated? s).isSome = true)) := by
  unfold stmtGroup at group
  split at group
  · cases group
  · split at group
    all_goals first
      | (cases group; done)
      | exact .inl ⟨rfl, group⟩
      | exact .inr (.inl (by decide))
      | skip
    · split at group
      · rename_i is
        exact .inr (.inr (.inl ⟨rfl, by simpa using is⟩))
      · cases group
    · split at group
      · cases group
      · split at group
        · rename_i is
          exact .inr (.inr (.inr ⟨rfl, by simpa using is⟩))
        · cases group

/-- Phase 0 of the returning group makes no object and starts no context, and
the statement is a return or a propagation. -/
theorem returning_opening {name : String} {s : Tree} (group : openingGroup prm sp src name s = .returning) :
    (∀ e ∈ rowExprs s, objectOf prm src e = none ∧ startedCall? prm src name e = none) ∧
      (s.prod = "return_stmt" ∨ (propagated? s).isSome = true) := by
  unfold openingGroup at group
  dsimp only at group
  split at group
  · cases group
  · next made =>
    refine ⟨fun e mem => ?_, ?_⟩
    · have one := List.any_eq_false.1 (Bool.eq_false_iff.2 made) e mem
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
        at one
      exact one
    · split at group
      · next returns => simpa using returns
      · exfalso
        repeat' split at group
        all_goals cases group

end FormsProof

end Kernel
