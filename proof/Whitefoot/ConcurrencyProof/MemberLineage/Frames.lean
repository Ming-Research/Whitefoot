import Whitefoot.ConcurrencyProof.MemberLineage.Rows

/-! # Calls and returns

Calls use the next activation number of the running origin. A return
with a caller drops exactly the top frame. At the last return the
strand completes and leaves its initial activation for the join.
-/

namespace Kernel.Lineage

variable {C P : Type} [Code C P] {c : C} {env : Env} {last m n u : Machine P}
  {st : Strand P} {f : Frame P} {fs : List (Frame P)} {ctl : Control P}
  {accs : List Access} {eff : List Effect}

def resumeWith (st : Strand P) (fs : List (Frame P)) : Strand P :=
  { running st with frames := fs }

theorem resumed (st : Strand P) (fs : List (Frame P)) : Continues st (resumeWith st fs) :=
  ⟨rfl, rfl, fun e => e, fun _ => rfl, rfl⟩

theorem Sound.resumed (h : Sound m st) (live : st.completed = false)
    (g : Growth m n) (stack : Stack n st.id (f :: fs)) :
    Sound n (resumeWith st (f :: fs)) := by
  refine ⟨g.reserved h.used, h.result, h.redirects, h.within, h.empty, stack,
    fun _ => ⟨f, fs, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro done
    exact False.elim (Bool.false_ne_true (live.symm.trans done))
  · simp [Queue, resumeWith, Lineage.running]
  all_goals simp [resumeWith, Lineage.running]

theorem Stack.nextAct {s : StrandId} (stack : Stack m s fs) (o : StrandId) :
    (o, (m.counts o).acts) ∉ fs.map Frame.act := by
  intro mem
  obtain ⟨g, hg, eq⟩ := List.mem_map.mp mem
  have ok := stack.frame _ hg
  have lt := ok.number
  rw [← ok.origin, eq] at lt
  exact Nat.lt_irrefl _ lt

theorem Executing.call {entry pt : P} {args : List (String × Held)} {dest : Option Place}
    (r : Executing c env last m n u st f fs (.call entry args dest pt))
    (run : Yields n (applyControl env u (running st) f fs (.call entry args dest pt) accs eff)) :
    Advance c env last m n st.id := by
  let o := f.origin
  let counts := u.counts o
  let a : ActId := (o, counts.acts)
  let v : Machine P := { u with store := bindArgs u.store a args }
  let w := v.emit st.id (bindEvents a args)
  let top : Frame P := { point := entry, act := a, dest, origin := o }
  let t := resumeWith st (top :: { f with point := pt } :: fs)
  change n = commit ((w.setCounts o { counts with acts := counts.acts + 1 }).setStrand t) eff at run
  have q : Quiet st.origin [] v w := .emit _ _ _ (bindKinds _ _)
  have argsOk : Args a.1 args := by
    intro d hd
    exact r.operands.args _ (List.mem_map.mpr ⟨d, hd, rfl⟩)
  have pre := r.quiet.store r.turn.state.roots
  have init := bind (a := a) pre.1 argsOk
  have post := q.store init.1
  have upd : Update m n t [] := by
    refine ⟨?_, r.turn.present, by simp⟩
    rw [run]
    simp only [commit, Machine.setStrand, Machine.setCounts, q.strands, v,
      r.quiet.strands, List.append_nil]
  have countsAt : ∀ x, n.counts x =
      if x = o then { counts with acts := counts.acts + 1 } else m.counts x := by
    intro x
    rw [run]
    change (w.setCounts o _).counts x = _
    rw [countsSet, q.count]
    change (if x = o then _ else u.counts x) = _
    rw [r.quiet.count]
  have g : Growth m n := by
    apply upd.growth
    · intro x
      rw [countsAt]
      split
      · subst x; simp [counts, r.quiet.count]
      · exact Nat.le_refl _
    · intro x
      rw [countsAt]
      split
      · subst x; simp [counts, r.quiet.count]
      · exact Nat.le_refl _
  have acts : n.store.acts = a :: m.store.acts := by
    rw [run]
    change w.store.acts = _
    rw [post.2]
    change (bindArgs u.store a args).acts = _
    rw [init.2, pre.2]
  have keep : ∀ x, Survives m n x := by
    intro x b _ hb
    rw [acts]
    exact List.mem_cons_of_mem _ hb
  have frame : FrameAt n st.id top := by
    refine ⟨g.owner r.stack.head.owner, rfl, ?_, ?_, ?_, by simp [top]⟩
    · change counts.acts < (n.counts o).acts
      simp [countsAt]
    · rw [acts]; exact List.mem_cons_self
    · intro p hp
      change dest = some p at hp
      exact r.operands.places p (by simp [Control.places, hp])
  have callers := r.stack.point pt
  have fresh : a ∉ ({ f with point := pt } :: fs).map Frame.act := by
    unfold a counts
    rw [r.quiet.count]
    exact callers.nextAct o
  have sound : Sound n t :=
    r.turn.ok.resumed r.turn.live g ((callers.move g (keep _)).cons frame fresh)
  have members : n.members = m.members := by
    rw [run]
    exact q.members.trans r.quiet.members
  refine r.turn.finish upd (resumed _ _) (fun d hd => by rw [members]; exact hd) g
    (by rw [run]; exact post.1) sound (fun _ _ _ => keep _) (.none members) ?_
  intro x live outside
  have trace : Trace st.origin [] m n := by
    rw [run]
    exact r.quiet.trace.trans ((Trace.same (m := u) (n := v) rfl).trans q.trace)
  have changed : Changes m n st.origin [] := by
    rw [r.origin]
    exact .call acts
  exact protect trace changed (by simp) (by simp [Clear]) live (r.turn.state.used live.present) outside

theorem Turn.notEnded (d : Turn c env last m n st) (openEnd : last.ended = none) :
    n.ended = none := by
  cases h : n.ended with
  | none => rfl
  | some value =>
    cases d.after with
    | refl => rw [h] at openEnd; contradiction
    | step a b z s step tail =>
      simp [stepBy, stepStrand, h] at step

theorem endedImpossible {value : Held} {s : StrandId} {ks : List EvKind}
    (openEnd : n.ended = none)
    (run : n = commit (({ u with ended := some value } : Machine P).emit s ks) eff) : False := by
  rw [run] at openEnd
  unfold Machine.emit at openEnd
  split at openEnd <;> cases openEnd

def popped (u : Machine P) (s : StrandId) (a : ActId) : Machine P :=
  let w := u.emit s (activationEnd u.store a)
  { w with store := w.store.dropActivation a }

theorem Executing.pop {g : Frame P} {w : Machine P}
    (r : Executing c env last m n u st f (g :: fs) ctl)
    (q : Quiet st.origin [] (popped u st.id f.act) w)
    (eq : n = commit (w.setStrand (resumeWith st (g :: fs))) eff) :
    Advance c env last m n st.id := by
  let v := u.emit st.id (activationEnd u.store f.act)
  have first : Quiet st.origin [] m v :=
    r.quiet.trans (.emit _ _ _ (scopeKinds _ _))
  have pre := first.store r.turn.state.roots
  have post := q.store (pre.1.drop f.act)
  have upd : Update m n (resumeWith st (g :: fs)) [] := by
    refine ⟨?_, r.turn.present, by simp⟩
    rw [eq]
    simp only [commit, Machine.setStrand, q.strands, List.append_nil]
    change (v.strands.map _) = _
    rw [first.strands]
  have counts : ∀ x, n.counts x = m.counts x := by
    intro x
    rw [eq]
    exact (q.count x).trans (first.count x)
  have growth := upd.growth (fun x => by simp [counts]) (fun x => by simp [counts])
  have members : n.members = m.members := by
    rw [eq]
    exact q.members.trans first.members
  have keep : ∀ a, a ≠ f.act → (a ∈ m.store.acts ↔ a ∈ n.store.acts) := by
    intro a ne
    rw [eq]
    change _ ↔ a ∈ w.store.acts
    rw [post.2]
    change _ ↔ a ∈ (v.store.dropActivation f.act).acts
    simp [Store.dropActivation, pre.2, ne]
  have stack := r.stack.pop growth (fun a ne => (keep a ne).mp)
  refine r.turn.finish upd (resumed _ _) (fun d hd => by rw [members]; exact hd) growth
    (by rw [eq]; exact post.1) (r.turn.ok.resumed r.turn.live growth stack)
    (fun _ live ne => survivesPop r.stack.head r.turn.present live.present ne keep)
    (.none members) ?_
  intro x live outside
  have trace : Trace st.origin [] m n := by
    rw [eq]
    exact first.trace.trans ((Trace.same (m := v) (n := popped u st.id f.act) rfl).trans q.trace)
  have changed : Changes m n st.origin [] := by
    rw [r.origin]
    exact .pop (f := f) r.stack.head.origin keep
  exact protect trace changed (by simp) (by simp [Clear]) live (r.turn.state.used live.present) outside

theorem Edit.complete (h : Sound m st) (result : Option Owned) :
    Edit m st { running st with
      completed := true, frames := [],
      result := if st.resultTo.isSome then result.map Held.owned else none } := by
  refine ⟨⟨rfl, rfl, by simp, fun _ => rfl, rfl⟩, h.used, ⟨h.result.1, ?_⟩,
    h.redirects, h.within, h.empty, ⟨by simp, by simp⟩, by simp, by simp, ?_, ?_, ?_, ?_⟩
  · intro v hv
    split at hv
    · obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp hv
      rfl
    · cases hv
  all_goals simp [running, Queue]

theorem Executing.ret {result : Option Owned}
    (r : Executing c env last m n u st f fs (.ret result)) (openEnd : last.ended = none)
    (run : Yields n (applyControl env u (running st) f fs (.ret result) accs eff)) :
    Advance c env last m n st.id := by
  simp only [applyControl] at run
  split at run
  · cases run
  · split at run
    · exact False.elim (endedImpossible (r.turn.notEnded openEnd) run)
    · split at run
      · cases run
      · split at run
        · cases run
        · cases fs with
          | nil => exact r.turn.quiet r.quiet (.complete r.turn.ok result) run
          | cons g gs =>
            dsimp only at run
            split at run
            · rename_i dest v hd _
              split at run
              · rename_i w write
                have localDest := r.stack.head.dest dest hd
                have target : Local st.origin (st.reached dest) := by
                  rw [r.origin]
                  exact localDest.redirect r.safe
                exact r.pop (Quiet.write (.inl target) rfl write) run
              · cases run
            · exact r.pop (.refl _) run

end Kernel.Lineage
