import Whitefoot.ConcurrencyProof.MemberLineage.Ordinary

/-! # Dispatch of a scheduled step

An unfinished child in the waiting list rules out a step by a
suspended parent. A completed join drops only the first activations of
the listed children. Pending work takes precedence over the mode.
-/

namespace Kernel.Lineage

variable {C P : Type} [Code C P] {c : C} {env : Env} {last m n u : Machine P}
  {st t : Strand P} {ids : List StrandId} {cells : List Cell} {next : P}

theorem Turn.joined (d : Turn c env last m n st) (edit : Edit m st t)
    (children : ∀ x ∈ ids, Child m st.origin x) (done : Clear m ids)
    (changes : Joined m u st.origin ids) {eff : List Effect}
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
  have g := upd.growth (fun x => by rw [numbers]) (fun x => by rw [numbers])
  have keep : ∀ x, Active m x → Survives m n x := by
    intro x active
    rw [eq]
    exact survivesJoin (n := commit (u.setStrand t) eff)
      (fun j hj => (children j hj).1) done active acts
  have same : n.members = m.members := by rw [eq]; exact records
  refine d.finish upd edit.same (fun a ha => by rw [same]; exact ha) g (by rw [eq]; exact roots)
    (edit.sound.move g (fun _ => by rw [edit.same.id]; exact keep _ ⟨_, d.get, d.live⟩))
    (fun x live _ => keep x live) (.none same) ?_
  intro x live outside
  rw [eq]
  refine protect (m := m) (n := commit (u.setStrand t) eff) trace ?_ children done live
    (d.state.used live.present) outside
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
          let w := b.emit st.id (acts.flatMap (activationEnd b.store))
          let v := { w with store := acts.foldl Store.dropActivation w.store }
          n = commit (v.setStrand (Strand.goto
            { st with steps := st.steps + 1, mode := .run } next)) []) :
    Advance c env last m n st.id := by
  obtain ⟨children, targets⟩ := d.ok.joining _ _ _ mode
  have values : ∀ j ∈ ids, ∀ t, m.strand? j = some t → Result j t := by
    intro j _ t ht
    rw [← foundId ht]
    exact (d.state.get ht).result
  have joined := Lineage.join d.state.roots d.ok.safe
    (fun cl hc => (targets cl hc).redirect d.ok.safe) values reduced results
  exact d.joined (.resume d.ok d.live _) children (d.clear _ _ _ mode pending) joined eq

theorem Turn.atomic (d : Turn c env last m n st) (localRows : RowsStayLocalIn c env last)
    {o : ObjId} {h : Atomic} {seen : List (Held × Nat)}
    (mode : st.mode = .atomic o h seen next)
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
      · cases run
      · rename_i reads test
        obtain ⟨f, fs, frames⟩ := d.ok.running d.live
        have len : seen.length = h.words.length := by
          have le := List.getElem?_eq_none_iff.mp noneSeen
          exact Nat.le_antisymm bound le
        have selected := (localRows.2.2.2 m st f fs o h seen next true reads d.path
          (List.mem_of_find?_eq_some d.get) mode frames len test).2
        have origin : st.origin = f.origin := by rw [Strand.origin, frames]
        have act := (d.ok.stack.frame f (by rw [frames]; exact List.mem_cons_self)).origin
        have queue := d.ok.pending
        rw [origin] at queue
        have go : Edit m st (Strand.goto
            { st with steps := st.steps + 1, mode := .run, holding := [o], readOnly := h.readOnly }
            next) := by
          unfold Strand.goto
          simp only [frames]
          exact Edit.hold d.ok frames _ _ _ (by simp [ctx]) queue
        refine d.quiet (.emit m st.id (.atomicEffect o :: reads.map EvKind.access) ?_) go run
        intro k hk
        rcases List.mem_cons.mp hk with rfl | tail
        · trivial
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp tail
          left
          have safe := d.ok.safe
          rw [origin, ← act] at safe ⊢
          exact d.state.roots.localTo safe (selected r hr)
      · dsimp only at run
        split at run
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
    simp only [ended, d.live, Bool.false_eq_true, if_false] at run
    split at run
    · cases run
    · dsimp only at run
      cases pending : st.pending with
      | cons p ps =>
        rw [pending] at run
        exact d.pending pending run
      | nil =>
        rw [pending] at run
        cases mode : st.mode with
        | run =>
          rw [mode] at run
          exact row mode pending run
        | joining js cs pt =>
          rw [mode] at run
          dsimp only at run
          split at run
          · cases run
          · dsimp only at run
            split at run
            · rename_i a reduce
              split at run
              · rename_i b results
                exact d.joining mode pending a b reduce results run
              · cases run
            · cases run
        | host dest pt =>
          rw [mode] at run
          dsimp only at run
          split at run
          · rename_i a write
            have val := localRows.2.1 m st dest pt d.taken
              (List.mem_of_find?_eq_some d.get) mode pending
            have target := (d.ok.host _ _ mode).redirect d.ok.safe
            exact d.quiet (.trans (.emit m st.id [.hostOutcome] (by simp [Kind]))
              (.write (.inl target) val write)) (.resume d.ok d.live pt) run
          · cases run
        | atomic o header seen pt =>
          rw [mode] at run
          exact d.atomic localRows mode run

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
        · refine ⟨t, idt, h, before, by rw [idt]; exact run, after, lookupSelf get,
            by simpa using live, ?_⟩
          intro js cs pt mode pending
          apply clear
          cases wait : waitingAtJoin m js with
          | none => rfl
          | some x => simp [pending, mode, wait, Yields] at raw

theorem preservesOfRows (localRows : RowsStayLocalIn c env last)
    (row : ∀ m n st, Turn c env last m n st → st.mode = .run → st.pending = [] →
      Yields n (rowStep c env m { st with steps := st.steps + 1 }) →
      Advance c env last m n st.id) : Preserves c env last := by
  intro m n s before step after state
  obtain ⟨t, idt, d⟩ := turnOfStep state before step after
  rw [← idt]
  exact d.dispatch localRows (row m n t d) (scheduled d.run)

end Kernel.Lineage
