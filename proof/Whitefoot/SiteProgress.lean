module

public import Whitefoot.StatementCases
public import Whitefoot.CertProofs

/-! # Calls, launches and member rows -/

@[expose] public section


namespace Kernel.RowProgress
variable {T : Type} [Journal T] {tc : TypeCells T} {x : SourceTypes T} {prm : RowParams} {src : Source}
  {R : WalkState T → Row SourcePt → Prop} {s : WalkState T} {after : Unit → WalkState T → Prop}
  {scope : List (String × String)} {fuel : Nat} {act : ActId}

variable {pt : SourcePt} {c : SiteCode}

theorem refs (r : Ends tc R) {home names read k} (ok : Check (refsWalk names) s after)
    (cont : ∀ t, after () t → ∀ vs, R t (k vs)) :
    R s (readRefs home names read k) := by
  induction names generalizing s read with
  | nil => exact cont s ok read
  | cons n names ih =>
    rw [refsWalk,bind] at ok
    rw [readRefs]
    exact r.skipped ok fun _ h _ => ih h

theorem site (r : Ends tc R) {s₀ : SourceSite}
    (ok : Check (siteWalk src s₀ pt) s after) : R s (siteRow prm src s₀ pt act) := by
  unfold siteRow
  split
  · exact r.out (by decide +kernel)
  split
  · split
    · split
      · rename_i why e
        apply r.out
        obtain ⟨p,_,err⟩ := cert_mapM_error e
        unfold siteMember at err
        repeat' split at err
        all_goals cases err <;> decide +kernel
      · split <;> first | exact r.out (by decide +kernel) | exact r.finish _ _
    · simp only [siteWalk, *,Bool.false_eq_true,↓reduceIte] at ok
      exact refs r ok fun _ _ _ => r.finish _ _
  · split <;> first | exact r.out (by decide +kernel) | exact r.finish _ _

variable [DecidableEq T]

theorem listed (final : Bounded after) (r : Ends tc R) (sound : x.Sound tc prm src) (law : RowTypeTables x tc prm src)
    {pi es i second mk}
    (ok : Check (Walk.listed x tc prm src pt pi es i second) s after) :
    R s (listRow mk prm src pt act pi es i second) := by
  simp only [Walk.listed] at ok
  simp only [listRow]
  split <;> simp only [*] at ok
  · exact r.stop ok
  split <;> simp only [*] at ok
  case' h_2 =>
    split <;> simp only [*,Bool.false_eq_true,↓reduceIte] at ok
    case isFalse => exact hold final r sound law ok

  all_goals
    split <;> simp only [*] at ok
    · exact call final r sound law ok
    split <;> simp only [*] at ok
    · exact targetCall final r sound law ok
    split <;> simp only [*] at ok
    · simp only [Walk.object,bind] at ok
      apply ((operands r.toRules sound law act _ _).1 _).use ok
      intro _ _ h _ fit
      exact objectApply final r law h fit
    · unfold Walk.object at ok
      split at ok
      · rename_i e no pre args a eq; exact (no e.1 a (by rw [← eq])).elim
      · exact r.stop ok
    · have h := ok
      change Check (Walk.expr x tc prm src _ _ _ >>= fun _ => pure ()) s after at h
      rw [bind] at h
      apply (expr r.toRules sound law act _ _ _).use h
      intro _ _ _ _ _
      exact r.put (r.finish _ _)

theorem source (final : Bounded after) (r : Ends tc R) (sound : x.Sound tc prm src) (law : RowTypeTables x tc prm src)
    (ok : Check (sourceWalk x tc prm src pt act) s after) :
    R s (sourceRowOf prm src posInfo pt act) := by
  unfold sourceWalk at ok
  unfold sourceRowOf sourceRowWith
  cases caller : pt.caller with
  | some _ =>
    simp only [caller] at ok ⊢
    exact r.stop ok
  | none =>
    cases fn : src.fn? pt.fn with
    | none =>
      simp only [caller,fn] at ok ⊢
      exact r.stop ok
    | some f =>
      cases info : posInfo f pt.pos with
      | none =>
        simp only [caller,fn,info] at ok ⊢
        exact r.stop ok
      | some pi =>
        simp only [caller,fn,info] at ok ⊢
        cases stage : listStage? prm src pt.fn pi.stmt pt.phase with
        | some x =>
          obtain ⟨es,i,second⟩ := x
          simp only [stage] at ok ⊢
          exact listed final r sound law ok
        | none =>
          simp only [stage] at ok ⊢
          cases staged : stagedList? prm src pt.fn pi.stmt with
          | some es =>
            simp only [staged,statementMove?,Option.isSome_some,↓reduceIte] at ok ⊢
            exact statement final r sound law ok
          | none =>
            simp only [staged,statementMove?,rowStmt,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at ok ⊢
            cases moves : partMove? pi.scope pi.stmt with
            | none =>
              simp only [moves] at ok ⊢
              exact statement final r sound law ok
            | some m =>
              simp only [moves, caller] at ok ⊢
              by_cases zero : pt.phase = 0
              · simp only [zero,↓reduceIte] at ok ⊢
                exact hold final r sound law ok
              · simp only [zero,↓reduceIte] at ok ⊢
                exact statement final r sound law ok

theorem memberCall (final : Bounded after) (r : Ends tc R) (sound : x.Sound tc prm src) (law : RowTypeTables x tc prm src)
    (ok : Check (memberWalk x tc prm src pt) s after) :
    R s (memberCallRow prm src pt act) := by
  unfold memberWalk at ok
  unfold memberCallRow
  repeat' first
    | exact r.out (by decide +kernel)
    | exact call final r sound law ok
    | (split <;> simp only [*,↓reduceIte] at ok)

theorem plain (final : Bounded after) (r : Ends tc R) (sound : x.Sound tc c.base.params c.base.source)
    (law : RowTypeTables x tc c.base.params c.base.source)
    (ok : Check (plainWalk x tc c pt act) s after) : R s (c.plainRow pt act) := by
  unfold plainWalk at ok
  unfold SiteCode.plainRow
  split <;> simp only [*] at ok
  · exact source final r sound law ok
  split <;> simp only [*,Bool.false_eq_true,↓reduceIte] at ok
  · unfold loopHeaderRow
    split
    · exact r.out (by decide +kernel)
    simp only [loopHeaderWalk, *,Option.isNone_some,Bool.false_eq_true,↓reduceIte,bind] at ok
    apply wordRow r sound ok (by decide +kernel)
    intro t h i
    apply wordRow r sound h (by decide +kernel)
    intro u good j
    simp only
    split
    · exact refs r good fun _ _ _ => r.finish _ _
    · exact r.finish _ _
  split <;> simp only [*,Bool.false_eq_true,↓reduceIte] at ok
  · unfold loopEndRow
    split
    · exact r.out (by decide +kernel)
    simp only [*,Option.isNone_some,Bool.false_eq_true,↓reduceIte] at ok
    apply wordRow r sound ok (by decide +kernel)
    intro _ _ _
    exact r.put (r.finish _ _)
  split
  · exact r.jump
  simp only [*,Bool.false_eq_true,↓reduceIte] at ok
  exact source final r sound law ok

end Kernel.RowProgress
