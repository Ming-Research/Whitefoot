module

public import Whitefoot.ConcurrencyProof.MemberLineage.Ordinary

/-! # Dispatch of a scheduled step

An unfinished child in the waiting list rules out a step by a
suspended parent. A completed join drops only the first activations of
the listed children. Pending work takes precedence over the mode.
-/

@[expose] public section


namespace Kernel.Lineage

variable {C P : Type} [Code C P] {c : C} {env : Env} {last m n u : Machine P}
  {st t : Strand P} {ids : List StrandId} {cells : List Cell} {next : P}

theorem Turn.joined (d : Turn c env last m n st) (edit : Edit m st t)
    (children : ∀ x ∈ ids, Child m st.origin x) (done : Clear m ids)
    (changes : Joined Any m u st.origin ids) {eff : List Effect}
    (eq : n = commit (u.setStrand t) eff) : Advance c env last m n st.id := by
  obtain ⟨roots, trace, strands, origins, records, acts⟩ := changes
  have upd : Update m n t [] := by
    refine ⟨?_, ?_, by simp⟩
    · simp only [eq, commit, Machine.setStrand, strands, List.append_nil]
    · rw [edit.same.id]; exact d.present
  have numbers : ∀ x, n.counts x = m.counts x := by
    intro x
    change n.counts x = _
    rw [eq]
    change u.counts x = _
    simp only [Machine.counts, origins]
  have g := upd.growth (fun x => by simp [numbers]) (fun x => by simp [numbers])
  have keep : ∀ x, Active m x → Survives m n x := by
    intro x active
    rw [eq]
    exact survivesJoin (n := commit (u.setStrand t) eff)
      (fun j hj => (children j hj).1) done active acts
  have same : n.members = m.members := by rw [eq]; exact records
  refine d.finish upd edit.same (fun a ha => by rw [same]; exact ha) g (by rw [eq]; exact roots)
    (edit.sound.move g (fun _ => by rw [edit.same.id]; exact keep _ ⟨_, d.get, d.live⟩))
    (fun x live _ => keep x live) (.none same) ?_
  rw [eq]
  refine ⟨ids, trace, ?_, children, done⟩
  intro a
  by_cases h : a.1 ∈ ids
  · exact .inr (.inr (.inl h))
  · exact .inl (acts _ h)

theorem Turn.joining (d : Turn c env last m n st) (mode : st.mode = .joining ids cells next)
    (pending : st.pending = []) (a b : Machine P)
    (reduced : reduceCells (m.emit st.id (ids.map EvKind.join)) st.id st.reach
      (ids.map fun j => (j, 0)) 0 cells = .ok a)
    (results : joinResults a st.id st.reach ids = .ok b)
    (eq : let acts := ids.map fun j => ((j, 0) : ActId)
          let w := b.emit st.id (acts.flatMap (activationEnd b))
          let v := w.dropActivations acts
          n = commit (v.setStrand (Strand.goto
            { st with steps := st.steps + 1, mode := .run } next)) []) :
    Advance c env last m n st.id := by
  obtain ⟨children, targets⟩ := d.ok.joining _ _ _ mode
  have values : ∀ j ∈ ids, ∀ t, m.strand? j = some t → Result j t := by
    intro j _ t ht
    rw [← foundId ht]
    exact (d.state.get ht).result
  have joined := Lineage.join (N := Any) d.state.roots d.ok.safe
    targets values reduced results
  exact d.joined (.resume d.ok d.live pending _) children (d.clear _ _ _ mode pending) joined eq

theorem Turn.atomic (d : Turn c env last m n st) (localRows : RowsStayLocalIn c env last)
    {o : ObjId} {h : Atomic} {seen : List (Held × Nat)}
    (mode : st.mode = .atomic o h seen next) (pending : st.pending = [])
    (run : Yields n (atomicStep m { st with steps := st.steps + 1 } o h seen next)) :
    Advance c env last m n st.id := by
  obtain ⟨ctx, bound⟩ := d.ok.atomic _ _ _ _ mode
  unfold atomicStep at run
  dsimp only at run
  split at run
  · rename_i p someSeen
    have lt := (List.getElem?_eq_some_iff.mp someSeen).1
    split at run
    · rename_i w root _ _
      refine d.quiet (.emit m st.id [.access {kind := .read, place := p}] ?_)
        (.atomic d.ok ctx o h (seen ++ [(_, _)]) next (by simp; omega)) run
      simp [Kind, Allowed, Local, root]
    · cases run
  · rename_i noneSeen
    split at run
    · cases run
    · split at run
      · split at run
        · cases run
        · split at run
          · cases run
          · rename_i f fs frames
            have queue := d.ok.pending
            simp only [Strand.origin, frames, pending] at queue
            simp only [Strand.goto, frames, pending, Yields] at run
            exact d.quiet (.refl m)
              (Edit.hold d.ok frames _ _ _ _ _ _ (by simp [ctx]) queue) run
      · split at run
        · cases run
        · rename_i reads test
          obtain ⟨f, fs, frames⟩ := d.ok.running d.live pending
          have len : seen.length = h.words.length := by
            have le := List.getElem?_eq_none_iff.mp noneSeen
            exact Nat.le_antisymm bound le
          have selected := (localRows.2.2.2 m st f fs o h seen next true reads d.path
            (List.mem_of_find?_eq_some d.get) mode frames len test).2
          have origin : st.origin = f.origin := by rw [Strand.origin, frames]
          have act := (d.ok.stack.frame f (by rw [frames]; exact List.mem_cons_self)).origin
          have queue := d.ok.pending
          rw [origin, frames] at queue
          have go : Edit m st (Strand.goto
              { st with steps := st.steps + 1, mode := .run, holding := h.held o, readOnly := h.readOnly }
              next) := by
            unfold Strand.goto
            simp only [frames]
            exact Edit.hold d.ok frames _ _ _ _ _ _ (by simp [ctx]) queue
          refine d.quiet (.emit m st.id (h.effects o ++ reads.map EvKind.access) ?_) go run
          intro k hk
          rcases List.mem_append.mp hk with taken | tail
          · obtain ⟨_, _, _, rfl⟩ := Atomic.effects_of taken
            trivial
          · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp tail
            left
            have safe := d.ok.safe
            rw [origin, ← act] at safe ⊢
            exact d.state.roots.localTo safe (selected r hr)
        · split at run
          · exact d.quiet (.refl m) (.atomic d.ok ctx o h [] next (by simp)) run
          · cases run

theorem Turn.dispatch (d : Turn c env last m n st) (localRows : RowsStayLocalIn c env last)
    (row : st.mode = .run → st.pending = [] →
      Yields n (rowStep c env m { st with steps := st.steps + 1 }) →
      Advance c env last m n st.id)
    (run : Yields n (stepStrand c env m st.id)) : Advance c env last m n st.id := by
  unfold stepStrand at run
  rw [d.get] at run
  cases ended : m.ended with
  | some => simp [ended, Yields] at run
  | none =>
    simp only [ended] at run
    split at run
    · cases run
    · split at run
      · cases run
      · split at run
        · rename_i p ps pending
          exact d.pending pending run
        · rename_i pending
          split at run
          · rename_i mode
            exact row mode pending run
          · rename_i js cs pt mode
            split at run
            · cases run
            · split at run
              · rename_i a reduce
                split at run
                · rename_i b results
                  exact d.joining mode pending a b reduce results run
                · cases run
              · cases run
          · rename_i k dest writes pt produced mode
            obtain ⟨target, _, value, _⟩ := d.ok.host _ _ _ _ _ mode
            split at run
            · cases run
            · rename_i v
              split at run
              · rename_i a write
                exact d.quiet (.trans (.emit m st.id [.hostResume k] (by simp [Kind]))
                  (.write (.inl (target.redirect d.ok.safe)) (value v rfl) write))
                  (.resume d.ok d.live pending pt) run
              · cases run
          · rename_i o header seen pt mode
            exact d.atomic localRows mode pending run

theorem scheduled {s : StrandId} (run : stepBy c env m s = some n) :
    Yields n (stepStrand c env m s) := by
  unfold stepBy at run
  cases raw : stepStrand c env m s with
  | next u eff =>
    rw [raw] at run
    dsimp only at run
    split at run
    · exact (Option.some.inj run).symm
    · cases run
  | _ => simp [raw] at run

theorem turnOfStep {s : StrandId} (h : State c env last m)
    (before : Reaches c env (Machine.start c) m) (run : stepBy c env m s = some n)
    (after : Reaches c env n last) : ∃ t : Strand P, t.id = s ∧ Turn c env last m n t := by
  have raw := scheduled run
  unfold stepStrand at raw
  split at raw
  · cases raw
  · split at raw
    · cases raw
    · rename_i t get
      have idt := foundId get
      split at raw
      · cases raw
      · rename_i live
        split at raw
        · cases raw
        · refine ⟨t, idt, h, before, by rw [idt]; exact .inl run, after, lookupSelf get,
            by simpa using live, ?_⟩
          intro js cs pt mode pending
          apply clear
          cases wait : waitingAtJoin m js with
          | none => rfl
          | some x => simp [pending, mode, wait, Yields] at raw

/-- Production writes through the arguments at the waiting strand's
origin. Its result remains in the mode until that strand resumes. -/
theorem production {s : StrandId} (localRows : RowsStayLocalIn c env last)
    (state : State c env last m) (before : Reaches c env (Machine.start c) m)
    (step : stepAt c env m (.host s) = some n) (after : Reaches c env n last) :
    Advance c env last m n s := by
  have run := step
  simp only [stepAt] at run
  split at run <;> try contradiction
  unfold produceStep at run
  split at run <;> try contradiction
  rename_i t get
  split at run <;> try contradiction
  rename_i k dest writes pt mode
  split at run <;> try contradiction
  rename_i allowed
  have live : t.completed = false := by
    simp only [Bool.and_eq_true] at allowed
    simpa using allowed.1
  have idt := foundId get
  have host : stepAt c env m (.host t.id) = some n := by rw [idt]; exact step
  have d : Turn c env last m n t :=
    ⟨state, before, .inr ⟨host, by simp [mode]⟩, after, lookupSelf get, live, by simp [mode]⟩
  have values := localRows.2.1 m n t k dest writes pt before host after d.get mode
  obtain ⟨target, places, _, context⟩ := d.ok.host _ _ _ _ _ mode
  let v := env.inputs.hostOutcome t.origin k
  have edit : Edit m t { t with mode := .host k dest writes pt (some v) } := by
    have ok := d.ok
    refine ⟨⟨rfl, rfl, fun h => h, fun _ => rfl, rfl⟩, ok.used, ok.windowOwners, ok.result, ok.redirects, ok.within,
      ok.empty, ok.stack, ok.draining, ok.finished, ok.pending, ?_, by simp, by simp⟩
    intro _ _ _ _ _ eq
    cases eq
    refine ⟨target, places, ?_, context⟩
    intro z hz
    cases hz
    exact outcomeValue values
  dsimp only at run
  split at run <;> try contradiction
  rename_i b made
  unfold produce at made
  generalize hw : writePairs _ _ _ _ = result at made
  cases result with
  | error => contradiction
  | ok u =>
    change (Except.ok (u.markHost m.trace.size) : Except String (Machine P)) = .ok b at made
    cases made
    have argsWritten := Quiet.hostWrites (N := Any) (st := t)
      (fun p hp => (places p hp).redirect d.ok.safe) values hw
    have q : Quiet Any t.origin [] m u := by
      refine Quiet.trans ?_ argsWritten
      exact .emit _ _ _ (by simp [Kind])
    rw [← idt]
    exact d.quiet q.mark edit (eff := [.host]) (Option.some.inj run).symm

theorem preservesOfRows (localRows : RowsStayLocalIn c env last) (openEnd : last.ended = none)
    (row : ∀ m n st, Turn c env last m n st → st.mode = .run → st.pending = [] →
      Yields n (rowStep c env m { st with steps := st.steps + 1 }) →
      Advance c env last m n st.id) : Preserves c env last := by
  intro m n src before step after state
  cases src with
  | strand s =>
    change Advance c env last m n s
    obtain ⟨t, idt, d⟩ := turnOfStep (s := s) state before step after
    rw [← idt]
    exact d.dispatch localRows (row m n t d) (scheduled (s := t.id) (by rw [idt]; exact step))
  | host s => exact production (s := s) localRows state before step after
  | terminate =>
    have live := openOfReaches after openEnd
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold terminateStep at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    cases live

end Kernel.Lineage
