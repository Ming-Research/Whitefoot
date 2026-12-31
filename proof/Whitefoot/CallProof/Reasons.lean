module

public import Whitefoot.CallProof.NodeEnds
public import Whitefoot.Determinism

/-!
# Where a step is stuck for one of chapter 9's reasons

The machine gives none of the reasons `L6Stuck` names of itself but one: a
return whose results are not one for each destination. Every other such reason
is one a row, or the test of a guard, gives (`step_reason`).
-/

@[expose] public section


namespace Kernel
namespace CallProof

variable {P : Type}

/-- Close a goal about the reason of a stop the machine names itself. -/
local macro "own_reason" h:ident : tactic =>
  `(tactic| first | contradiction | (cases $h:ident; unfold L6Stuck; decide))

section Machine
variable {m : Machine P} {s : StrandId} {why : String}

theorem write_other {hs : List ObjId} {d : Place} {v : Held} (h : lifecycleWrite m s hs d v = .error why) :
    ¬ L6Stuck why := by
  unfold lifecycleWrite at h
  dsimp only at h
  split at h <;> own_reason h

theorem writes_other {hs : List ObjId} : ∀ {ws : List (Place × Held)} {m : Machine P},
    writePairs m s hs ws = .error why → ¬ L6Stuck why
  | [], _, h => by cases h
  | (_, _) :: _, _, h => by
    simp only [writePairs] at h
    split at h
    · exact writes_other h
    · rename_i w
      cases h
      exact write_other w

theorem create_other {hs : List ObjId} {o : ObjId} {k : ObjKind} {walk : Owned → List ObjId} {v : Owned} {d : Place}
    (h : create m s hs o k walk v d = .error why) : ¬ L6Stuck why := by
  unfold create at h
  exact write_other h

theorem share_other {hs : List ObjId} {o : ObjId} {d : Place} (h : share m s hs o d = .error why) :
    ¬ L6Stuck why := by
  unfold share at h
  split at h
  · split at h
    · exact write_other h
    · own_reason h
  · own_reason h

theorem handle_other {o : ObjId} {to : Option Place} (h : endHandle m s o to = .error why) : ¬ L6Stuck why := by
  unfold endHandle at h
  dsimp only at h
  repeat' split at h
  all_goals own_reason h

theorem handles_other : ∀ {os : List ObjId} {m : Machine P}, endHandles m s os = .error why → ¬ L6Stuck why
  | [], _, h => by cases h
  | _ :: _, _, h => by
    simp only [endHandles] at h
    split at h
    · rename_i w
      cases h
      exact handle_other w
    · split at h
      · rename_i w
        cases h
        exact handles_other w
      · cases h

theorem complete_other : ∀ {os : List ObjId} {m : Machine P}, completeStatement m s os = .error why → ¬ L6Stuck why
  | [], _, h => by cases h
  | _ :: _, _, h => by
    simp only [completeStatement] at h
    split at h
    · rename_i w
      cases h
      exact handle_other w
    · split at h
      · rename_i w
        cases h
        exact complete_other w
      · cases h

theorem life_other {o : ObjId} {to : Option Place} (h : endOfLife m s o to = .error why) : ¬ L6Stuck why := by
  unfold endOfLife at h
  dsimp only at h
  repeat' split at h
  all_goals own_reason h

theorem release_other {walk : Owned → List ObjId} {p : Place} (h : release walk m s p = .error why) :
    ¬ L6Stuck why := by
  unfold release at h
  dsimp only at h
  split at h
  · split at h
    · cases h
    · cases h
    · exact handles_other h
  · own_reason h

theorem close_other {hs : List ObjId} {a d : Place} (h : close m s hs a d = .error why) : ¬ L6Stuck why := by
  unfold close at h
  dsimp only at h
  split at h
  · exact handle_other h
  · own_reason h
  · own_reason h

theorem begin_other {o : ObjId} (h : beginStatement m s o = .error why) : ¬ L6Stuck why := by
  unfold beginStatement at h
  repeat' split at h
  all_goals own_reason h

theorem begins_other : ∀ {os : List ObjId} {m : Machine P}, beginStatements m s os = .error why → ¬ L6Stuck why
  | [], _, h => by cases h
  | _ :: _, _, h => by
    simp only [beginStatements] at h
    split at h
    · rename_i w
      cases h
      exact begin_other w
    · exact begins_other h

theorem cell_other {r : StrandReach} {acts : List ActId} {c : CellPart}
    (h : reduceCell m s r acts c = .error why) : ¬ L6Stuck why := by
  unfold reduceCell at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | exact write_other h
    | own_reason h

theorem parts_other {r : StrandReach} {acts : List ActId} : ∀ {cs : List CellPart} {m : Machine P},
    reduceParts m s r acts cs = .error why → ¬ L6Stuck why
  | [], _, h => by cases h
  | _ :: _, _, h => by
    simp only [reduceParts] at h
    split at h
    · exact parts_other h
    · rename_i w
      cases h
      exact cell_other w

theorem cells_other {r : StrandReach} {acts : List ActId} {cs : List Cell} {i : Nat} {m : Machine P}
    (h : reduceCells m s r acts i cs = .error why) : ¬ L6Stuck why :=
  parts_other h

theorem results_other {r : StrandReach} : ∀ {is : List StrandId} {m : Machine P},
    joinResults m s r is = .error why → ¬ L6Stuck why
  | [], _, h => by cases h
  | _ :: _, _, h => by
    simp only [joinResults] at h
    split at h
    · split at h
      · split at h
        · exact results_other h
        · rename_i w
          cases h
          exact write_other w
      · own_reason h
      · exact results_other h
    · exact results_other h

theorem pending_other {st : Strand P} {p : Pending} (h : pendingStep m st p = .stop (.stuck why)) :
    ¬ L6Stuck why := by
  cases p with
  | release q walk =>
    simp only [pendingStep] at h
    split at h
    · cases h
    · rename_i w
      cases h
      exact release_other w
  | endOfLife o to =>
    simp only [pendingStep] at h
    split at h
    · cases h
    · rename_i w
      cases h
      exact life_other w
  | drop act =>
    simp only [pendingStep] at h
    split at h
    · own_reason h
    · cases h

/-- The destinations a return gives its results to. -/
def dueOf (to : Option Place) (fs : List (Frame P)) (f : Frame P) : List Place :=
  if fs.isEmpty then to.toList else f.dests

/-- The one reason of chapter 9 a control's step is stuck for: a return of
results that are not one for each destination. -/
theorem control_reason {env : Env} {st : Strand P} {f : Frame P} {fs : List (Frame P)} {ctl : Control P}
    {accs : List Access} {eff : List Effect} (h : applyControl env m st f fs ctl accs eff = .stop (.stuck why)) :
    ¬ L6Stuck why ∨ ∃ rs : List Owned, ctl = .ret rs ∧ dueOf st.resultTo fs f ≠ [] ∧
      rs.length ≠ (dueOf st.resultTo fs f).length := by
  cases ctl with
  | ret rs =>
    simp only [applyControl] at h
    unfold dueOf
    generalize (if fs.isEmpty = true then st.resultTo.toList else f.dests) = ds at h ⊢
    by_cases count : (!ds.isEmpty && rs.length != ds.length) = true
    · refine .inr ⟨rs, rfl, ?_⟩
      simpa using count
    · refine .inl ?_
      rw [ite_eq_right count] at h
      repeat' split at h
      all_goals first
        | contradiction
        | (rename_i w; cases h; exact write_other w)
        | (rename_i w; cases h; exact writes_other w)
        | own_reason h
  | _ =>
    refine .inl ?_
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (rename_i w; cases h
         first
          | exact write_other w
          | exact writes_other w
          | exact create_other w
          | exact share_other w
          | exact close_other w
          | exact begins_other w
          | exact complete_other w)
      | own_reason h

end Machine

/-- A row is stuck for a reason it gives, or for none of chapter 9's. -/
theorem row_reason {A : Control P → Prop} {O : String → Prop} {row : Row P} (h : RowEnds A O row) {r : StrandReach}
    {why : String} : ∀ {s : Store} {acc : List RowEvent}, execRow r row s acc = .stuck why →
      O why ∨ ¬ L6Stuck why := by
  induction h with
  | read p k _ ih =>
    intro s acc e
    simp only [execRow] at e
    split at e
    · exact ih _ e
    · exact .inr (by own_reason e)
  | consume p k _ ih =>
    intro s acc e
    simp only [execRow] at e
    split at e
    · exact ih _ e
    · exact .inr (by own_reason e)
  | write p v n _ ih =>
    intro s acc e
    simp only [execRow] at e
    split at e
    · exact ih e
    · exact .inr (by own_reason e)
  | claim p u k _ ih =>
    intro s acc e
    simp only [execRow] at e
    split at e
    · split at e
      · exact ih _ e
      · split at e
        · exact ih _ e
        · exact .inr (by own_reason e)
    · exact .inr (by own_reason e)
  | outside w h =>
    intro s acc e
    have e : (RowResult.stuck w : RowResult P) = .stuck why := e
    cases e
    exact .inl h
  | finish c _ =>
    intro s acc e
    have e : (RowResult.ok s acc c : RowResult P) = .stuck why := e
    cases e

/-- A guard's test is not defined for a reason it gives, or for none of
chapter 9's. -/
theorem test_reason {O : String → Prop} {t : Test} (h : TestEnds O t) {hs : List ObjId} {s : Store} {why : String} :
    ∀ {acc : List Access}, evalTest hs t s acc = .error why → O why ∨ ¬ L6Stuck why := by
  induction h with
  | read p k _ ih =>
    intro acc e
    simp only [evalTest] at e
    split at e
    · exact .inr (by own_reason e)
    · exact ih _ e
    · exact .inr (by own_reason e)
  | result b =>
    intro acc e
    have e : (Except.ok (b, acc) : Except String (Bool × List Access)) = .error why := e
    cases e
  | outside w h =>
    intro acc e
    have e : (Except.error w : Except String (Bool × List Access)) = .error why := e
    cases e
    exact .inl h

variable {C : Type} [Code C P] {c : C} {env : Env} {m : Machine P} {s : StrandId} {why : String}

/-- Where a step is stuck for a reason of chapter 9: in its row, in the test of
the guard its strand is at, or at a return whose results are not one for each
destination. A strand whose row it is runs its row next. -/
theorem step_reason (h : stepStrand c env m s = .stop (.stuck why)) :
    ¬ L6Stuck why ∨ ∃ st : Strand P, m.strand? s = some st ∧
      ((∃ f fs, (m.ended = none ∧ st.completed = false ∧ st.pending = []) ∧ st.mode = .run ∧ st.frames = f :: fs ∧
          (execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .stuck why ∨
            ∃ store evs rs, execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs (.ret rs) ∧
              dueOf st.resultTo fs f ≠ [] ∧ rs.length ≠ (dueOf st.resultTo fs f).length)) ∨
        ∃ o a seen next vs, st.mode = .atomic o a seen next ∧ evalTest (a.held o) (a.test vs) m.store [] = .error why) := by
  unfold stepStrand at h
  split at h
  · cases h
  · rename_i going
    split at h
    · cases h
    · rename_i st here
      split at h
      · cases h
      · rename_i live
        split at h
        · cases h
        · dsimp only at h
          split at h
          · exact .inl (pending_other h)
          · rename_i owes
            have next := And.intro going (And.intro (Bool.eq_false_iff.mpr live) owes)
            split at h
            · rename_i mode
              unfold rowStep at h
              split at h
              · exact .inl (by own_reason h)
              · rename_i f fs frames
                split at h
                · rename_i w stuck
                  cases h
                  exact .inr ⟨st, here, .inl ⟨f, fs, next, mode, frames, .inl stuck⟩⟩
                · rename_i store evs ctl ran
                  rcases control_reason h with other | ⟨rs, rfl, due, count⟩
                  · exact .inl other
                  · exact .inr ⟨st, here, .inl ⟨f, fs, next, mode, frames, .inr ⟨store, evs, rs, ran, due, count⟩⟩⟩
            · refine .inl ?_
              split at h
              · cases h
              · split at h
                · split at h
                  · cases h
                  · rename_i w
                    cases h
                    exact results_other w
                · rename_i w
                  cases h
                  exact cells_other w
            · refine .inl ?_
              split at h
              · cases h
              · split at h
                · cases h
                · rename_i w
                  cases h
                  exact write_other w
            · rename_i o a seen next mode
              simp only [atomicStep] at h
              split at h
              · refine .inl ?_
                split at h
                · cases h
                · own_reason h
              · split at h
                · cases h
                · split at h
                  · rename_i w
                    cases h
                    exact .inr ⟨st, here, .inr ⟨o, a, seen, next, _, mode, w⟩⟩
                  · cases h
                  · split at h
                    · cases h
                    · cases h

end CallProof
end Kernel
