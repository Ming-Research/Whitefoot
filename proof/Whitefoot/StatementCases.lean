module

public import Whitefoot.BranchProgress

/-! # The phases of a source statement -/

@[expose] public section


namespace Kernel.RowProgress
variable {T : Type} [Journal T] {tc : TypeCells T} {x : SourceTypes T} {prm : RowParams} {src : Source}
  {R : WalkState T → Row SourcePt → Prop} {s : WalkState T} {after : Unit → WalkState T → Prop}
  {scope : List (String × String)} {fuel : Nat} {act : ActId}

variable [DecidableEq T]

local macro "followEval " final:ident r:ident snd:ident law:ident act:ident ok:ident : tactic =>
  `(tactic| (
    unfold Walk.evalThen at $ok:ident
    split <;> simp only [*] at $ok:ident
    · exact call $final $r $snd $law $ok
    · unfold Walk.object at $ok:ident
      split
      · simp only [*,bind] at $ok:ident
        apply ((operands ($r).toRules $snd $law $act _ _).1 _).use $ok
        intro _ _ good _ fit
        exact objectApply $final $r $law good fit
      · exact ($r).out (by decide +kernel)
      · split at $ok:ident
        · grind
        · exact ($r).stop $ok
    split <;> simp only [*] at $ok:ident
    · exact targetCall $final $r $snd $law $ok
    rw [bind] at $ok:ident
    apply (expr ($r).toRules $snd $law $act _ _ _).use $ok))

local macro "endRow " r:ident : tactic =>
  `(tactic| (repeat' first | exact ($r).finish _ _ | exact ($r).jump | exact ($r).out (by decide +kernel) | apply ($r).put | apply ($r).writes | dsimp only | split))

set_option maxHeartbeats 5000000 in
theorem statement (final : Bounded after) (r : Ends tc R) (sound : x.Sound tc prm src) (law : RowTypeTables x tc prm src)
    {pt f pi} (ok : Check (Walk.stmt x tc prm src pt act f pi) s after) :
    R s (stmtRow (fun q _ => q) prm src posInfo pt act f pi) := by
  simp only [Walk.stmt] at ok
  simp only [stmtRow]
  split
  · exact r.jump
  rename_i before
  simp only [before,↓reduceIte] at ok
  split
  all_goals first | exact r.finish _ _ | exact r.jump | exact r.out (by decide +kernel) | skip
  all_goals try simp only [*] at ok
  case h_1 =>
    apply takeList final r _ ok
    · intro _ _ _ _
      endRow r
    · exact keptMap _ _ _
  case h_6 =>
    simp only [*]
    split
    · simp only [*] at ok
      apply takeList final r _ ok
      · intro _ _ _ _
        endRow r
      · exact keptMap _ _ _
    · exact r.finish _ _
  case h_27 =>
    split
    · simp only [*] at ok
      split <;> simp only [*] at ok
      · exact call final r sound law ok
      · exact targetCall final r sound law ok
      · exact r.out (by decide +kernel)
    · exact r.out (by decide +kernel)
  case h_28 =>
    split
    · simp only [*] at ok
      rw [bind] at ok
      apply (Gives.read r.toRules _).use ok
      intro a t good v fit
      split at good
      · subst a
        obtain ⟨v,rfl,is⟩ := Kind.admits_value fit
        rcases sound.truth v is with rfl | rfl
        · exact r.out (by decide +kernel)
        · exact r.finish _ _
      · exact absurd (by decide +kernel) ((outside ..).mp good).1
    · exact r.out (by decide +kernel)
  case h_29 =>
    split
    · simp only [*] at ok
      exact r.stop ok
    · exact r.out (by decide +kernel)
    · simp only [*] at ok
      apply handles final r sound law ok
      intro _ _ _
      endRow r
  case h_2 => endRow r
  case h_3 => endRow r
  case h_10 => endRow r
  case h_15 => endRow r
  case h_16 => endRow r
  case h_24 => endRow r
  case h_25 => endRow r
  case h_12 | h_20 =>
    split <;> simp only [*,↓reduceIte] at ok
    · split <;> simp only [*] at ok
      · followEval final r sound law act ok
        intro a t good v fit
        apply branch r sound good fit <;> split <;> first | exact r.finish _ _ | exact r.out (by decide +kernel)
      · exact r.stop ok
    · apply resumed final r ok
      intro a t good v fit
      apply branch r sound good fit <;> split <;> first | exact r.finish _ _ | exact r.out (by decide +kernel)
  case h_13 =>
    split <;> simp only [*] at ok
    · split
      · simp only [*,↓reduceIte] at ok
        exact update final r sound law ok
      · exact r.jump
    split <;> simp only [*] at ok
    · split
      · simp only [*,↓reduceIte] at ok
        exact targetUpdate final r sound law ok
      · exact r.jump
    split <;> simp only [*,↓reduceIte] at ok
    · split <;> simp only [*] at ok
      · followEval final r sound law act ok
        intro a t good v fit
        split <;> simp only [*,bind,Walk.assign] at good
        · apply ((operands r.toRules sound law act _ _).2.1 _).use good
          intro _ _ h q _
          split <;> simp only [*] at h
          · exact r.stop h
          · exact r.put r.jump
          · exact r.skipped h fun _ _ _ => r.put (r.put r.jump)
        · exact r.out (by decide +kernel)
      · exact r.stop ok
    · apply resumed final r ok
      intro a t good v fit
      split <;> simp only [*,bind,Walk.assign] at good
      · apply ((operands r.toRules sound law act _ _).2.1 _).use good
        intro _ _ h q _
        split <;> simp only [*] at h
        · exact r.stop h
        · exact r.put r.jump
        · exact r.skipped h fun _ _ _ => r.put (r.put r.jump)
      · exact r.out (by decide +kernel)
  case h_18 =>
    split <;> simp only [*,Bool.false_eq_true,↓reduceIte] at ok
    · split
      · simp only [*] at ok
        split <;> simp only [*] at ok
        · split
          · exact r.out (by decide +kernel)
          · split
            · exact r.finish _ _
            · simp only [*] at ok
              exact tail final r sound law ok
        · followEval final r sound law act ok
          intro a t good v fit
          unfold Walk.returns at good
          split at good
          · split
            · rename_i mismatch
              simp only [List.length_cons,List.length_nil,List.length_map,List.length_range,bne_iff_ne] at mismatch
              exact (mismatch (by assumption)).elim
            · unfold routeReturn
              endRow r
          · exact absurd (by decide +kernel) ((outside ..).mp good).1
      · split at ok
        · grind
        rw [bind] at ok
        apply (exprs r sound law act _ _ _).use ok
        intro as t good vs fit
        unfold Walk.returns at good
        split at good
        · split
          · rename_i mismatch
            simp only [List.length_map,List.length_range,bne_iff_ne] at mismatch
            exact (mismatch (fit.length.symm.trans (by assumption))).elim
          · unfold routeReturn
            endRow r
        · exact absurd (by decide +kernel) ((outside ..).mp good).1
    · split <;> simp only [*,↓reduceIte] at ok
      · rw [bind] at ok
        apply takeList (by boundPost) r _ ok
        · intro t good vs len
          unfold Walk.returns at good
          split at good
          · split
            · rename_i mismatch
              simp only [List.length_map,List.length_range,bne_iff_ne] at mismatch
              rw [List.length_range] at len
              exact (mismatch (len.trans (by assumption))).elim
            · unfold routeReturn
              endRow r
          · exact absurd (by decide +kernel) ((outside ..).mp good).1
        · simp [List.map_map,Function.comp_def]
      · apply resumed final r ok
        intro a t good v fit
        unfold Walk.returns at good
        split at good
        · split
          · rename_i mismatch
            simp only [List.length_cons,List.length_nil,List.length_map,List.length_range,bne_iff_ne] at mismatch
            exact (mismatch (by assumption)).elim
          · unfold routeReturn
            endRow r
        · exact absurd (by decide +kernel) ((outside ..).mp good).1
  case h_23 =>
    split <;> simp only [*,Bool.false_eq_true,↓reduceIte] at ok
    · split <;> simp only [*] at ok
      · split
        · simp only [*,bind] at ok
          apply ((operands r.toRules sound law act _ _).1 _).use ok
          intro a t good v fit
          split at good
          · subst a
            obtain ⟨i,rfl,_⟩ := word sound fit
            rw [bind] at good
            apply ((operands r.toRules sound law act _ _).1 _).use good
            intro b u h w g
            split at h
            · subst b
              obtain ⟨j,rfl,_⟩ := word sound g
              simp only
              exact r.put (r.put (r.skipped h fun _ _ _ => r.put (r.finish _ _)))
            · rw [bind] at h; exact absurd (by decide +kernel) ((outside ..).mp h).1
          · rw [bind] at good; exact absurd (by decide +kernel) ((outside ..).mp good).1
        · exact r.out (by decide +kernel)
      · exact r.out (by decide +kernel)
    · rw [bind] at ok
      split <;> simp only [*,Bool.false_eq_true,↓reduceIte] at ok
      · apply wordRow r sound ok (by decide +kernel)
        intro t h i
        apply wordRow r sound h (by decide +kernel)
        intro u _ j
        simp only
        endRow r
      · apply wordRow r sound ok (by decide +kernel)
        intro t h i
        unfold Walk.assign at h
        simp only
        split <;> simp only [*] at h
        · exact r.stop h
        · exact r.put (r.finish _ _)
        · exact r.skipped h fun _ _ _ => r.put (r.put (r.finish _ _))
  case h_21 =>
    split <;> simp only [*,↓reduceIte] at ok
    · split <;> simp only [*] at ok
      · unfold Walk.matchOn at ok
        split <;> simp only [*] at ok
        · split <;> simp only [*,Bool.false_eq_true,↓reduceIte,bind] at ok
          · apply (expr r.toRules sound law act _ _ _).use ok
            intro _ _ good _ fit
            obtain ⟨w,rfl⟩ := dispatch good fit
            simp only
            split
            · exact r.out (select (by assumption))
            · apply r.writes
              split <;> first | exact r.finish _ _ | exact r.out (by decide +kernel)
          · apply ((operands r.toRules sound law act _ _).2.1 _).use ok
            intro _ _ h q _
            apply (Gives.read r.toRules q.place).use h
            intro _ _ good _ fit
            obtain ⟨w,rfl⟩ := dispatch good fit
            simp only
            split
            · exact r.out (select (by assumption))
            · apply r.writes
              split <;> first | exact r.finish _ _ | exact r.out (by decide +kernel)
        · followEval final r sound law act ok
          intro _ _ good _ fit
          obtain ⟨w,rfl⟩ := dispatch good fit
          simp only
          split
          · exact r.out (select (by assumption))
          · apply r.writes
            split <;> first | exact r.finish _ _ | exact r.out (by decide +kernel)
      · exact r.stop ok
    · apply resumed final r ok
      intro _ _ good _ fit
      obtain ⟨w,rfl⟩ := dispatch good fit
      simp only
      split
      · exact r.out (select (by assumption))
      · apply r.writes
        split <;> first | exact r.finish _ _ | exact r.out (by decide +kernel)
  case h_19 =>
    split <;> simp only [*] at ok
    · split
      · exact r.jump
      simp only [*,Bool.false_eq_true,↓reduceIte,Walk.evalThen] at ok
      split <;> simp only [*] at ok
      · exact call final r sound law ok
      · rename_i op args _ _
        match args with
        | [a] =>
          simp only [Walk.object,bind] at ok
          split
          · rename_i b n eq _
            cases eq
            apply ((operands r.toRules sound law act _ _).1 _).use ok
            intro _ _ good _ fit
            exact objectApply final r law good fit
          · exact r.out (by decide +kernel)
          · rename_i empty no
            exact (empty (Option.eq_none_iff_forall_not_mem.mpr fun n => no a n rfl)).elim
        | [] | _ :: _ :: _ =>
          simp only [Walk.object] at ok
          exact absurd (by decide +kernel) ((outside ..).mp ok).1
      · split <;> simp only [*] at ok
        · exact targetCall final r sound law ok
        · rw [bind] at ok
          apply (expr r.toRules sound law act _ _ _).use ok
          intro _ _ _ _ _
          exact r.put r.jump
    · exact r.stop ok
    · exact r.out (by decide +kernel)
  case h_17 =>
    split <;> simp only [*] at ok
    · split <;> simp only [*,Walk.evalThen] at ok
      · split <;> exact call final r sound law ok
      · simp only [Walk.start,bind] at ok
        apply (takeArgs r sound law act _ _ _).use ok
        intro as _ good args fit
        split at good
        · exact absurd (by decide +kernel) ((outside ..).mp good).1
        rename_i no
        have has : (Walk.valueTypes as).isSome = true := by
          cases e : Walk.valueTypes as <;> first | rfl | exact absurd (by simp [e]) no
        obtain ⟨_,e⟩ := Option.isSome_iff_exists.mp has
        obtain ⟨_,eq,_⟩ := fit.owned e
        simp only [eq]
        endRow r
      · split <;> simp only [*] at ok
        · unfold Walk.object at ok
          split
          · simp only [*,bind] at ok
            apply ((operands r.toRules sound law act _ _).1 _).use ok
            intro _ _ good _ fit
            exact objectApply final r law good fit
          · exact r.out (by decide +kernel)
          · split at ok
            · grind
            · exact r.stop ok
        · split <;> simp only [*] at ok
          · exact targetCall final r sound law ok
          · exact startTarget final r sound law ok
          · rw [bind] at ok
            apply (expr r.toRules sound law act _ _ _).use ok
            intro _ _ _ _ _
            exact r.jump
    · exact r.stop ok
  case h_11 =>
    split
    · simp only [*] at ok
      split <;> simp only [*,Bool.false_eq_true,↓reduceIte] at ok
      · split <;> simp only [*] at ok
        · split <;> simp only [*] at ok
          · simp only [List.length_map]
            split <;> simp only [*,Bool.false_eq_true,↓reduceIte] at ok
            · exact r.stop ok
            · exact call final r sound law ok
          · simp only [*]
            split <;> simp only [*] at ok
            · exact targetCall final r sound law ok
            · exact r.out (by decide +kernel)
        · exact r.out (by decide +kernel)
      · split
        · simp only [*,↓reduceIte] at ok
          apply resumed final r ok
          intro a t good v fit
          obtain ⟨w,rfl,len⟩ := spread good fit
          simp only [List.length_map,len,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
          exact r.writes r.jump
        · exact r.jump
    · simp only [*] at ok
      split <;> simp only [*] at ok
      · exact r.out (by decide +kernel)
      · simp only [bind] at ok
        apply ((operands r.toRules sound law act _ _).2.1 _).use ok
        intro _ t good q _
        split <;> first | apply (Gives.read r.toRules q.place).use good | apply (Gives.consume r.toRules q.place).use good
        all_goals
          intro a u h v fit
          split at h
          · obtain ⟨w,rfl,_⟩ := Kind.admits_value fit
            split
            · exact r.writes r.jump
            · grind
          · exact absurd (by decide +kernel) ((outside ..).mp h).1
    · simp only [*] at ok
      split <;> simp only [*,↓reduceIte] at ok
      · split <;> simp only [*] at ok
        · split <;> simp only [*,Bool.false_eq_true,↓reduceIte] at ok
          · followEval final r sound law act ok
            intro _ _ good _ fit
            apply branch r sound good fit <;> split <;> first | exact r.finish _ _ | exact r.out (by decide +kernel)
          · unfold Walk.matchOn at ok
            split <;> simp only [*] at ok
            · split <;> simp only [*,Bool.false_eq_true,↓reduceIte,bind] at ok
              · apply (expr r.toRules sound law act _ _ _).use ok
                intro _ _ good _ fit
                obtain ⟨w,rfl⟩ := dispatch good fit
                simp only
                split
                · exact r.out (select (by assumption))
                · apply r.writes
                  split <;> first | exact r.finish _ _ | exact r.out (by decide +kernel)
              · apply ((operands r.toRules sound law act _ _).2.1 _).use ok
                intro _ _ h q _
                apply (Gives.read r.toRules q.place).use h
                intro _ _ good _ fit
                obtain ⟨w,rfl⟩ := dispatch good fit
                simp only
                split
                · exact r.out (select (by assumption))
                · apply r.writes
                  split <;> first | exact r.finish _ _ | exact r.out (by decide +kernel)
            · followEval final r sound law act ok
              intro _ _ good _ fit
              obtain ⟨w,rfl⟩ := dispatch good fit
              simp only
              split
              · exact r.out (select (by assumption))
              · apply r.writes
                split <;> first | exact r.finish _ _ | exact r.out (by decide +kernel)
        · exact r.stop ok
      · apply resumed final r ok
        intro _ _ good _ fit
        split at good <;> simp only [*,Bool.false_eq_true,↓reduceIte]
        · apply branch r sound good fit <;> split <;> first | exact r.finish _ _ | exact r.out (by decide +kernel)
        · obtain ⟨w,rfl⟩ := dispatch good fit
          simp only
          split
          · exact r.out (select (by assumption))
          · apply r.writes
            split <;> first | exact r.finish _ _ | exact r.out (by decide +kernel)
    · simp only [*] at ok
      split <;> simp only [*] at ok
      · split
        · exact r.jump
        simp only [*,Bool.false_eq_true,↓reduceIte] at ok
        split <;> simp only [*] at ok
        · split <;> simp only [*,Walk.evalThen] at ok
          · exact call final r sound law ok
          · simp only [Walk.start,bind] at ok
            apply (takeArgs r sound law act _ _ _).use ok
            intro as _ good args fit
            split at good
            · exact absurd (by decide +kernel) ((outside ..).mp good).1
            rename_i no
            have has : (Walk.valueTypes as).isSome = true := by
              cases e : Walk.valueTypes as <;> first | rfl | exact absurd (by simp [e]) no
            obtain ⟨_,e⟩ := Option.isSome_iff_exists.mp has
            obtain ⟨_,eq,_⟩ := fit.owned e
            simp only [eq]
            endRow r
          · rename_i op args _ _ _
            match args with
            | [a] =>
              simp only [Walk.object,bind] at ok
              split
              · rename_i b n eq _
                cases eq
                apply ((operands r.toRules sound law act _ _).1 _).use ok
                intro _ _ good _ fit
                exact objectApply final r law good fit
              · exact r.out (by decide +kernel)
              · rename_i empty no
                exact (empty (Option.eq_none_iff_forall_not_mem.mpr fun n => no a n rfl)).elim
            | [] | _ :: _ :: _ =>
              simp only [Walk.object] at ok
              exact absurd (by decide +kernel) ((outside ..).mp ok).1
          · split <;> simp only [*] at ok
            · exact targetCall final r sound law ok
            · exact startTarget final r sound law ok
            · rw [bind] at ok
              apply (expr r.toRules sound law act _ _ _).use ok
              intro _ _ _ _ _
              exact r.put r.jump
        · exact r.out (by decide +kernel)
      · split <;> simp only [*,↓reduceIte] at ok
        · split <;> simp only [*] at ok
          · followEval final r sound law act ok
            intro _ _ good _ _
            apply r.propagate sound
            · intro _; endRow r
            · intro _
              unfold Walk.returns at good
              split at good
              · split
                · rename_i mismatch
                  simp only [List.length_cons,List.length_nil,List.length_map,List.length_range,bne_iff_ne] at mismatch
                  exact (mismatch (by assumption)).elim
                · unfold routeReturn
                  endRow r
              · exact absurd (by decide +kernel) ((outside ..).mp good).1
          · exact r.out (by decide +kernel)
        · apply resumed final r ok
          intro _ _ good _ _
          apply r.propagate sound
          · intro _; endRow r
          · intro _
            unfold Walk.returns at good
            split at good
            · split
              · rename_i mismatch
                simp only [List.length_cons,List.length_nil,List.length_map,List.length_range,bne_iff_ne] at mismatch
                exact (mismatch (by assumption)).elim
              · unfold routeReturn
                endRow r
            · exact absurd (by decide +kernel) ((outside ..).mp good).1
      · exact r.out (by decide +kernel)

end Kernel.RowProgress
