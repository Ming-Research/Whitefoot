import Whitefoot.ConcurrencyProof.MemberOtherStepsLaunch

/-! # Preservation across a successful row -/

namespace Kernel.OtherStep

variable {P Q : Type} {J : Judges Q} {V : Views Q} {m n u : Machine P}
  {x : Strand P} {env : Env} {f : Frame P} {fs : List (Frame P)} {eff : List Effect}

def tick (x : Strand P) := { x with steps := x.steps + 1 }

theorem Turn.unchanged (a : Turn J V m x) (q : Quiet m n) : Result J V m n x := by
  have g : Growth J V m n x.origin := .sameLists q.origins q.members
  have eq : ∀ i, n.strand? i = m.strand? i := by intro i; simp only [Machine.strand?, q.strands]
  refine finish a.valid a.here a.active a.ready g (fun i _ _ h => (eq i).trans h) q.life ?_
  intro b hb
  rw [eq] at hb
  by_cases e : b.id = x.id
  · rw [e, a.here] at hb
    cases hb
    exact .inr (.inl ⟨rfl, rfl, g.frames a.loc.frames, q.life.queue a.loc.queue, a.loc.done⟩)
  · exact .inl ⟨hb, e⟩

private theorem site (a : Turn J V m x) (q : Quiet m n) (empty : x.pending = [])
    (stack : x.frames = f :: fs) {xs : List (P × List (String × Held))} {cs : List Cell}
    {pt : P} {accs : List Access} {es : List Effect}
    (allowed : env.overlap f.origin (m.counts f.origin).sites = true →
      ∀ i, i < xs.length → ((V f.origin (m.counts f.origin).sites).member i).mayWait = false)
    (h : applyControl env n (tick x) f fs (.overlap xs cs pt) accs es = .next u eff) :
    Result J V m u x := by
  have eo : f.origin = x.origin := by simp [Strand.origin, stack]
  let c := n.counts x.origin
  let base := n.setCounts x.origin { c with sites := c.sites + 1 }
  have g : Growth J V n base x.origin := count_growth (c := { c with sites := c.sites + 1 })
    rfl (Nat.le_refl _) rfl
  have pre : Growth J V m base x.origin :=
    (Growth.sameLists q.origins q.members).trans g
  have issued := pre.issued a.route.issued
  simp only [applyControl, eo] at h
  rw [eo, ← q.counts] at allowed
  by_cases take : env.overlap x.origin c.sites = true
  · obtain ⟨v, ids, e⟩ : ∃ v ids,
        startMembers base x.id x.origin c.sites cs x.reach 0 xs = (v, ids) :=
      ⟨_, _, rfl⟩
    have batch : Batch J V base v x.origin x.reach ids :=
      start_batch issued (by simpa using allowed take) e
    have full : Batch J V n v x.origin x.reach ids :=
      ⟨g.trans batch.growth, batch.objects, batch.strands⟩
    change (if env.overlap x.origin c.sites then
      let p := startMembers base x.id x.origin c.sites cs x.reach 0 xs
      StrandStep.next (p.1.setStrand { tick x with mode := .joining p.2 cs pt }) es
      else _) = _ at h
    rw [ite_eq_left take, e] at h
    cases h
    refine a.launch q full rfl rfl a.loc.frames empty a.active rfl ?_
    intro i hi
    simpa [Mode.joins] using hi
  · obtain ⟨v, frames, e⟩ : ∃ v frames, inOrderMembers base x.origin c.sites 0 xs = (v, frames) :=
      ⟨_, _, rfl⟩
    have seen : ∀ y, Taken base y → Issued base y := by
      intro y ty
      have old : Taken m y := by
        obtain ⟨k, mem, tk⟩ := ty
        exact ⟨k, q.members ▸ (show (y,k) ∈ n.members from mem), tk⟩
      exact pre.issued (a.seen y old)
    obtain ⟨grow, hs, ho, order⟩ := order_batch (J := J) (V := V) issued seen e
    let events := (frames.zip xs).flatMap fun (b, (_, args)) => bindEvents b.act args
    have qe := quiet_emit v x.id events
    have finish : Growth J V n (v.emit x.id events) x.origin :=
      (g.trans grow).trans (.sameLists qe.origins qe.members)
    have objects : (v.emit x.id events).objects = n.objects := by
      unfold Machine.emit; split <;> exact ho
    have caller : Frames m x.id ({ f with point := pt, origin := x.origin } :: fs) := by
      have all := a.loc.frames
      rw [stack] at all
      intro b hb
      rcases List.mem_cons.mp hb with rfl | mem
      · exact a.route
      · exact all b (List.mem_cons_of_mem _ mem)
    rw [ite_eq_right take] at h
    change (let p := inOrderMembers base x.origin c.sites 0 xs
            StrandStep.next ((p.1.emit x.id ((p.2.zip xs).flatMap fun (b, (_, args)) =>
              bindEvents b.act args)).setStrand
                { tick x with frames := p.2 ++ { f with point := pt, origin := x.origin } :: fs }) es) = _ at h
    rw [e] at h
    cases h
    refine a.ordered q finish (qe.strands.trans hs) objects (fs := frames) ?_ caller rfl rfl rfl empty
    intro b hb
    obtain ⟨ib, eq, no⟩ := order b hb
    have eh : Growth J V v (v.emit x.id events) x.origin := .sameLists qe.origins qe.members
    exact ⟨eh.issued ib, eq, fun taken => no (eh.old ib taken)⟩

private theorem spawn (a : Turn J V m x) (q : Quiet m n) (empty : x.pending = [])
    (stack : x.frames = f :: fs) {args : List (String × Held)} {dest : Option Place}
    {entry pt : P} {accs : List Access} {es : List Effect}
    (noWait : ∀ y, Taken m y → ¬ y <+: f.origin)
    (h : applyControl env n (tick x) f fs (.start entry args dest pt) accs es = .next u eff) :
    Result J V m u x := by
  have eo : f.origin = x.origin := by simp [Strand.origin, stack]
  rw [eo] at noWait
  let c := n.counts x.origin
  let child := x.origin ++ [c.started]
  let act : ActId := (child, 0)
  let b : Strand P :=
    { id := child, frames := [{ point := entry, act, origin := child }], resultTo := dest }
  let v := ({ n with store := bindArgs n.store act args, strands := n.strands ++ [b] } :
    Machine P).setCounts x.origin { c with started := c.started + 1 }
  let es' := EvKind.start child :: bindEvents act args
  have qe := quiet_emit v x.id es'
  simp only [applyControl, eo] at h
  cases h
  refine a.context (u := v.emit x.id es') q noWait b rfl (by simp [b]) rfl rfl rfl rfl ?_
    empty qe.strands qe.members qe.origins ?_
  · have all := a.loc.frames
    rw [stack] at all
    intro g hg
    rcases List.mem_cons.mp hg with rfl | mem
    · exact a.route
    · exact all g (List.mem_cons_of_mem _ mem)
  · unfold Machine.emit; split <;> rfl


set_option maxHeartbeats 1600000 in
theorem row_control (a : Turn J V m x) (q : Quiet m n) (empty : x.pending = [])
    (stack : x.frames = f :: fs) {ctl : Control P} {accs : List Access} {es : List Effect}
    (noWait : ctl.waits = true → ∀ y, Taken m y → ¬ y <+: f.origin)
    (allowed : ∀ xs cs pt, ctl = .overlap xs cs pt →
      env.overlap f.origin (m.counts f.origin).sites = true →
      ∀ i, i < xs.length → ((V f.origin (m.counts f.origin).sites).member i).mayWait = false)
    (h : applyControl env n (tick x) f fs ctl accs es = .next u eff) : Result J V m u x := by
  have eo : f.origin = x.origin := by simp [Strand.origin, stack]
  have all := a.loc.frames
  rw [stack] at all
  have tail : Frames m x.id fs := fun g hg => all g (List.mem_cons_of_mem _ hg)
  have here : ∀ b : Frame P, b.origin = f.origin → Frames m x.id (b :: fs) := by
    intro b eq g hg
    rcases List.mem_cons.mp hg with rfl | mem
    · rw [eq]; exact all _ List.mem_cons_self
    · exact tail _ mem
  have bound : (m.counts x.origin).started ≤ (n.counts x.origin).started := by
    rw [q.counts]; exact Nat.le_refl _
  cases ctl with
  | start => exact spawn a q empty stack (noWait rfl) h
  | overlap => exact site a q empty stack (allowed _ _ _ rfl) h
  | goto => cases h; exact a.quiet q rfl rfl (here _ rfl) empty
  | join => cases h; exact a.quiet q rfl rfl (here _ rfl) empty
  | joinOne =>
    simp only [applyControl] at h
    split at h <;> try contradiction
    cases h
    exact a.quiet q rfl rfl (here _ rfl) empty
  | call =>
    simp only [applyControl, eo] at h
    cases h
    refine a.count ?_ ?_ rfl rfl ?_ empty
    · apply Quiet.trans _ (quiet_emit _ _ _)
      exact q.trans (.same rfl rfl rfl rfl)
    · exact bound
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | mem
      · exact a.route
      · rcases List.mem_cons.mp mem with rfl | rest
        · exact a.route
        · exact tail _ rest
  | ret =>
    simp only [applyControl] at h
    split at h <;> try contradiction
    split at h
    · cases h
      apply a.unchanged
      apply Quiet.trans _ (quiet_emit _ _ _)
      exact q.trans (.same rfl rfl rfl rfl)
    · split at h <;> try contradiction
      split at h <;> try contradiction
      cases fs with
      | nil =>
        simp only at h
        cases h
        exact a.quiet q rfl rfl (by intro _ mem; contradiction) empty
      | cons g gs =>
        simp only at h
        have qe := q.trans (quiet_emit n x.id (activationEnd n.store f.act))
        split at h
        · split at h <;> try contradiction
          rename_i v hv
          cases h
          refine a.quiet (Quiet.trans ?_ (quiet_write hv)) rfl rfl tail empty
          exact qe.trans (.same rfl rfl rfl rfl)
        · cases h
          exact a.quiet (qe.trans (.same rfl rfl rfl rfl)) rfl rfl tail empty
  | create =>
    simp only [applyControl, eo] at h
    split at h <;> try contradiction
    rename_i v hv
    cases h
    exact a.count (q.trans (quiet_create hv)) bound rfl rfl (here _ eo.symm) empty
  | share =>
    simp only [applyControl] at h
    split at h <;> try contradiction
    rename_i v hv
    cases h
    exact a.quiet (q.trans (quiet_share hv)) rfl rfl (here _ rfl) empty
  | close =>
    unfold applyControl at h
    simp only at h
    split at h <;> try contradiction
    rename_i v ps hv
    cases h
    obtain ⟨g, ends⟩ := quiet_close hv
    have l := q.trans g
    refine a.put (.sameLists l.origins l.members) l.life l.strands rfl rfl (here _ rfl) ?_ ?_
    · simp only [tick, empty, List.append_nil]; exact ends _
    · exact fun e => absurd e (by change x.completed ≠ true; simp [a.active])
  | scopeExit ends rel pt =>
    simp only [applyControl] at h
    split at h <;> try contradiction
    rename_i adm
    cases h
    have g : Quiet m (if ends.isEmpty then n else n.emit x.id [.scopeEnd ends]) := by
      split
      · exact q
      · exact q.trans (quiet_emit _ _ _)
    refine a.put (.sameLists g.origins g.members) g.life g.strands rfl rfl (here _ rfl) ?_ ?_
    · intro p hp
      simp only [tick, empty, List.nil_append] at hp
      obtain ⟨⟨place, walk⟩, mem, rfl⟩ := List.mem_map.mp hp
      exact Or.inl (List.all_eq_true.mp adm _ mem)
    · exact fun e => absurd e (by change x.completed ≠ true; simp [a.active])
  | atomicBegin =>
    simp only [applyControl] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i v hv
    cases h
    exact a.quiet (q.trans (quiet_begin hv)) rfl rfl a.loc.frames empty
  | atomicEnd =>
    simp only [applyControl] at h
    split at h <;> try contradiction
    rename_i v ps hv
    cases h
    obtain ⟨g, ends⟩ := quiet_complete hv
    have l := q.trans g
    refine a.put (.sameLists l.origins l.members) l.life l.strands rfl rfl (here _ rfl) ?_ ?_
    · simp only [tick, empty, List.append_nil]; exact ends _
    · exact fun e => absurd e (by change x.completed ≠ true; simp [a.active])
  | host =>
    simp only [applyControl, eo] at h
    split at h <;> try contradiction
    cases h
    exact a.count (q.trans (quiet_emit _ _ _)) bound rfl rfl a.loc.frames empty
  | hostNow =>
    simp only [applyControl, eo] at h
    split at h <;> try contradiction
    rename_i v hv
    cases h
    exact a.count ((q.trans (quiet_emit _ _ _)).trans (quiet_write hv)) bound rfl rfl
      (here _ eo.symm) empty
  | input =>
    simp only [applyControl, eo] at h
    split at h <;> try contradiction
    rename_i v hv
    cases h
    exact a.count (q.trans (quiet_write hv)) bound rfl rfl (here _ eo.symm) empty
  | endExecution =>
    cases h
    apply a.unchanged
    apply Quiet.trans _ (quiet_emit _ _ _)
    exact q.trans (.same rfl rfl rfl rfl)

end Kernel.OtherStep
