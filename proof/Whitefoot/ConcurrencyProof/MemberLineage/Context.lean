module

public import Whitefoot.ConcurrencyProof.MemberLineage.Allocation

/-! # Explicit context starts and joins

A context start uses the child counter of the executing frame, even
when this frame is itself an in-order member. The child has no taken
record. Its result destination was selected in the starter.
-/

@[expose] public section


namespace Kernel.Lineage

variable {C P : Type} [Code C P] {c : C} {env : Env} {last m n u : Machine P}
  {st : Strand P} {f : Frame P} {fs : List (Frame P)} {ctl : Control P}
  {accs : List Access} {eff : List Effect}

theorem Executing.start {entry pt : P} {args : List (String × Held)} {dest : Option Place}
    {walk : Option (Owned → List ObjId)}
    (r : Executing c env last m n u st f fs (.start entry args dest pt walk))
    (run : Yields n (applyControl env u (running st) f fs (.start entry args dest pt walk) accs eff)) :
    Advance c env last m n st.id := by
  let o := f.origin
  let counts := u.counts o
  let x := o ++ [counts.started]
  let child : Strand P := {
    id := x, frames := [{ point := entry, act := (x, 0), origin := x }], resultTo := dest,
    resultRelease := walk }
  let v : Machine P := { u with
    store := bindArgs u.store (x, 0) args, strands := u.strands ++ [child] }
  let w := v.setCounts o { counts with started := counts.started + 1 }
  let out := w.emit st.id (.start x :: bindEvents (x, 0) args)
  let head := { f with point := pt, children := f.children ++ [x] }
  let parent := resumeWith st (head :: fs)
  change n = commit (out.setStrand parent) eff at run
  have sub : f.origin <+: x := ⟨[counts.started], rfl⟩
  have argsOk : Args x args := by
    apply Args.extend (x := f.origin) _ sub
    intro d hd
    exact r.operands.args _ (List.mem_map.mpr ⟨d, hd, rfl⟩)
  have pre := r.quiet.store r.turn.state.roots
  have init := bind (a := (x, 0)) pre.1 argsOk
  have q : Quiet Any st.origin [] w out := by
    refine .emit _ _ _ ?_
    intro kind hk
    rcases List.mem_cons.mp hk with rfl | tail
    · exact ⟨⟨counts.started, congrArg (· ++ [counts.started]) r.origin.symm⟩, trivial⟩
    · exact bindKinds _ _ argsOk
        (.inr ⟨⟨counts.started, congrArg (· ++ [counts.started]) r.origin.symm⟩, trivial⟩) kind tail
  have post := q.store init.1
  have fresh : Fresh f.origin (m.counts f.origin).started 1 x :=
    ⟨0, by decide, by simp [x, counts, o, r.quiet.count]⟩
  have upd : Update m n parent [child] := by
    refine ⟨?_, r.turn.present, ?_⟩
    · rw [run]
      simp only [commit, Machine.setStrand, q.strands, w, Machine.setCounts, v, r.quiet.strands]
    · intro d hd reserved
      obtain rfl := List.mem_singleton.mp hd
      exact reserved.excludes fresh (self _)
  have count : ∀ y, n.counts y = if y = o then
      { counts with started := counts.started + 1 } else m.counts y := by
    intro y
    rw [run]
    change out.counts y = _
    rw [q.count]
    unfold w
    rw [countsSet]
    change (if y = o then _ else u.counts y) = _
    rw [r.quiet.count]
  have growth : Growth m n := by
    apply upd.growth
    · intro y
      rw [count]
      split
      · subst y; simp [counts, r.quiet.count]
      · exact Nat.le_refl _
    · intro y
      rw [count]
      split
      · subst y; simp [counts, r.quiet.count]
      · exact Nat.le_refl _
  have used : Reserved n x := by
    apply growth.fresh r.stack.head.owner.used _ fresh
    change (m.counts o).started + 1 ≤ (n.counts o).started
    simp [count, counts, r.quiet.count]
  have acts : n.store.acts = (x, 0) :: m.store.acts := by
    rw [run]
    change out.store.acts = _
    rw [post.2]
    change (bindArgs u.store (x, 0) args).acts = _
    rw [init.2, pre.2]
  have keep : ∀ y, Survives m n y := by
    intro y a _ live
    rw [acts]
    exact List.mem_cons_of_mem _ live
  have edge : Child n f.origin x := ⟨upd.present List.mem_cons_self, _, rfl⟩
  have old := (r.stack.point pt).move growth (keep _)
  have newHead : FrameAt n st.id head := by
    refine old.head.withChildren ?_
    intro y hy
    rcases List.mem_append.mp hy with earlier | new
    · exact old.head.children _ earlier
    · obtain rfl := List.mem_singleton.mp new
      exact edge
  have sound : Sound n parent :=
    r.turn.ok.resumed r.turn.live growth (old.change newHead rfl)
  have result : Result x child := by
    refine ⟨?_, by simp [child]⟩
    intro p hp
    change dest = some p at hp
    exact (r.operands.places p (by simp [Control.places, hp])).extend sub
  have stack := singleton entry (Nat.lt_of_lt_of_le (r.turn.state.positive x) (growth.numbers x))
    used (by rw [acts]; exact List.mem_cons_self)
  have childOk : Sound n child := by
    refine ⟨used, by simp [child], result, ?_, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, stack, by simp [child],
      ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [child, Redirects, Queue]
  have members : n.members = m.members := by
    rw [run]
    exact q.members.trans r.quiet.members
  refine r.turn.finish upd (resumed _ _) (fun a ha => by rw [members]; exact ha)
    growth (by rw [run]; exact post.1) sound (fun _ _ _ => keep _) ⟨?_, ?_⟩ ?_
  · intro d hd
    obtain rfl := List.mem_singleton.mp hd
    refine ⟨childOk, fun _ => ⟨r.waits rfl, ?_⟩, by simp [child]⟩
    rw [r.origin]
    exact edge
  · intro y k hy absent
    exact False.elim (absent (members ▸ hy))
  · have trace : Trace Any st.origin [] m n := by
      rw [run]
      exact r.quiet.trace.trans ((Trace.same (m := u) (n := w) rfl).trans q.trace)
    have changed : Changes m n st.origin [] := by
      rw [r.origin]
      intro a
      by_cases e : a = (x, 0)
      · subst a
        exact .inr (.inr (.inr ⟨1, fresh⟩))
      · exact .inl (by simp [acts, e])
    exact ⟨[], trace, changed, by simp, by simp [Clear]⟩

theorem Executing.joinMode (r : Executing c env last m n u st f fs ctl)
    (pt : P) (js rest : List StrandId)
    (joining : ∀ j ∈ js, j ∈ f.children) (remaining : ∀ j ∈ rest, j ∈ f.children) :
    Edit m st { running st with
      mode := .joining js [] pt, frames := { f with children := rest } :: fs } := by
  have frame := r.stack.head.withChildren
    (xs := rest) (fun j hj => r.stack.head.children j (remaining j hj))
  have stack := r.stack.change frame rfl
  have ok := r.turn.ok
  refine ⟨⟨rfl, rfl, fun h => h, fun _ => rfl, rfl⟩, ok.used, ok.windowOwners, ok.result, ok.redirects, ok.within,
    ok.empty, stack, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro done
    exact False.elim (Bool.false_ne_true (r.turn.live.symm.trans done))
  · simp [running, Queue]
  · simp
  · simp
  · intro ids cells next mode
    cases mode
    exact ⟨fun j hj => r.stack.head.children j (joining j hj), by simp⟩

end Kernel.Lineage
