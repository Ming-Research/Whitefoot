module

public import Whitefoot.ConcurrencyProof.MemberLineage.Allocation

/-! # Overlap members executed on the starter's own strand -/

@[expose] public section


namespace Kernel.Lineage

variable {C P : Type} [Code C P] {c : C} {env : Env} {last m n u v : Machine P}
  {st : Strand P} {f : Frame P} {fs gs : List (Frame P)}
  {entries : List (P × List (String × Held))} {cells : List Cell} {pt : P}
  {site : Nat} {eff : List Effect}

theorem Executing.inputs
    (r : Executing c env last m n u st f fs (.overlap entries cells pt)) :
    Inputs f.origin entries := by
  intro e he d hd
  exact r.operands.args _ (List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨d, hd, rfl⟩⟩)

def frameEvents (gs : List (Frame P)) (entries : List (P × List (String × Held))) :=
  (gs.zip entries).flatMap fun (g, (_, args)) => bindEvents g.act args

theorem Executing.order
    (r : Executing c env last m n u st f fs (.overlap entries cells pt))
    (batch : inOrderMembers (siteStep u f.origin) f.origin site 0 entries = (v, gs))
    (eq : n = commit (((v.emit st.id (frameEvents gs entries)).noteLaunch f.origin site f.point).setStrand
      (resumeWith st (gs ++ { f with point := pt } :: fs))) eff) :
    Advance c env last m n st.id := by
  let t := resumeWith st (gs ++ { f with point := pt } :: fs)
  let w := (v.emit st.id (frameEvents gs entries)).noteLaunch f.origin site f.point
  have roots := (r.quiet.store r.turn.state.roots).1
  obtain ⟨alloc, strands, nd, fresh⟩ :=
    orderBatch (N := Any) (m := siteStep u f.origin) roots r.inputs batch
  have q : Quiet Any f.origin [] v w := by
    refine .trans (.emit _ _ _ ?_) (.noteLaunch _ _ _ _)
    intro k hk
    obtain ⟨⟨g, _, args⟩, mem, h⟩ := List.mem_flatMap.mp hk
    obtain ⟨first, new⟩ := fresh g (List.of_mem_zip mem).1
    have passed : Args g.act.1 args := by
      obtain ⟨i, id⟩ := new.child
      rw [first.1]
      exact (r.inputs _ (List.of_mem_zip mem).2).extend ⟨[i], id.symm⟩
    exact bindKinds g.act args passed (.inr ⟨by rw [first.1]; exact new.child, trivial⟩) k h
  rw [r.base] at fresh
  have a := r.allocate alloc q eq
  have upd : Update m n t [] := by
    refine ⟨?_, r.turn.present, by simp⟩
    have same : w.strands = m.strands :=
      q.strands.trans (strands.trans r.quiet.strands)
    rw [eq]
    change (w.strands.map _) = _
    rw [same, List.append_nil]
  have g := a.growth upd
  have stack : Stack n st.id (gs ++ { f with point := pt } :: fs) := by
    have old := r.stack.point pt
    refine ⟨?_, ?_⟩
    · rw [List.map_append]
      refine List.nodup_append.mpr ⟨nd, old.nodup, ?_⟩
      intro x hx y hy same
      obtain ⟨newFrame, hn, rfl⟩ := List.mem_map.mp hx
      obtain ⟨oldFrame, ho, rfl⟩ := List.mem_map.mp hy
      obtain ⟨first, new⟩ := fresh _ hn
      have used := (old.frame oldFrame ho).act.used
      rw [← same, first.1] at used
      exact used.excludes new (self _)
    · intro frame mem
      rcases List.mem_append.mp mem with left | right
      · obtain ⟨first, new⟩ := fresh _ left
        have absent : ¬ Present n frame.origin := by
          rintro ⟨child, hc⟩
          have was : Present m frame.origin := by
            rcases upd.classify hc with rfl | ⟨prev, _⟩ | added
            · rw [← foundId hc]; exact upd.existing
            · exact ⟨_, prev⟩
            · cases added
          exact (r.turn.state.used was).excludes new (self _)
        exact firstFrame (Nat.lt_of_lt_of_le (r.turn.state.positive _) (g.numbers _))
          (g.inOrder r.stack.head.owner a.next new absent) (a.live new) first
      · exact (old.move g (a.keep _)).frame _ right
  have sound : Sound n t := by
    unfold t
    cases gs with
    | nil => exact r.turn.ok.resumed r.turn.live g stack
    | cons => exact r.turn.ok.resumed r.turn.live g stack
  refine r.batch a upd (resumed _ _) sound ⟨by simp, ?_⟩
  intro x k hx absent
  obtain ⟨new, key, _⟩ := a.newRecord hx absent
  refine ⟨g.fresh r.stack.head.owner.used a.next new, ?_⟩
  intro taken
  have inOrder : k.taken = false := congrArg MemberKey.taken key
  exact False.elim (Bool.false_ne_true (inOrder.symm.trans taken))

end Kernel.Lineage
