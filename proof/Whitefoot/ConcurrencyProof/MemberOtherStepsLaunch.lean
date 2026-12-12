import Whitefoot.ConcurrencyProof.MemberOtherStepsInstall

/-! # Installing contexts, taken members and in-order frames -/

namespace Kernel.OtherStep

variable {P Q : Type} {J : Judges Q} {V : Views Q} {m n u : Machine P}
  {x t : Strand P} {o : StrandId}

theorem Quiet.counts (q : Quiet m n) (i : StrandId) : n.counts i = m.counts i := by
  simp only [Machine.counts, q.origins]

theorem Turn.context (a : Turn J V m x) (q : Quiet m n)
    (noWait : ∀ y, Taken m y → ¬ y <+: x.origin)
    (child : Strand P) (cid : child.id = x.origin ++ [(n.counts x.origin).started])
    (cf : ∀ f ∈ child.frames, f.origin = child.id) (cw : child.within = [])
    (cp : child.pending = [])
    (same : t.id = x.id) (within : t.within = x.within)
    (fs : Frames m x.id t.frames) (empty : t.pending = [])
    (hs : u.strands = n.strands ++ [child]) (members : u.members = n.members)
    (counts : u.origins = (n.setCounts x.origin
      { n.counts x.origin with started := (n.counts x.origin).started + 1 }).origins)
    (objs : u.objects = n.objects) : Result J V m (u.setStrand t) x := by
  have before : Growth J V m n x.origin := .sameLists q.origins q.members
  have add : Growth J V n u x.origin ∧ Issued u child.id := by
    rw [cid]
    exact issue (before.issued a.route.issued) counts (fun _ _ h _ => .inl (members ▸ h))
  have g := before.trans add.1
  have life : Life m u := by
    intro i
    have e : u.obj? i = n.obj? i := by simp only [Machine.obj?, objs]
    rw [e]; exact q.life _
  refine a.install g life (hs.trans (by rw [q.strands]))
    ⟨same, within, g.frames fs, by rw [empty]; intro _ h; contradiction, fun _ => empty⟩ ?_
  intro _ b hb
  obtain rfl := List.mem_singleton.mp hb
  have after : Growth J V m (u.setStrand t) x.origin := g.trans (.sameLists rfl rfl)
  refine ⟨add.2, ?_, fun _ => .inl ⟨cw, ?_⟩, ?_, fun _ => cp⟩
  · intro f hf
    rw [cf _ hf]
    exact ⟨add.2, ⟨[], List.append_nil _⟩, fun _ _ p => p⟩
  · intro y ty pre
    rw [cid] at pre ⊢
    rcases snoc pre with inside | eq
    · exact absurd inside (noWait _ (after.old (a.route.issued.pre inside) ty))
    · exact eq
  · rw [cp]; intro _ h; contradiction

theorem Turn.launch (a : Turn J V m x) (q : Quiet m n) {ids : List StrandId}
    (batch : Batch J V n u x.origin x.reach ids)
    (same : t.id = x.id) (within : t.within = x.within)
    (fs : Frames m x.id t.frames) (empty : t.pending = [])
    (active : t.completed = false) (holds : t.reach.holding = x.reach.holding)
    (joined : ∀ i ∈ ids, t.mode.joins i = true) : Result J V m (u.setStrand t) x := by
  have before : Growth J V m n x.origin := .sameLists q.origins q.members
  have g := before.trans batch.growth
  obtain ⟨added, hs, good⟩ := batch.strands
  have life : Life m u := by
    intro i
    have e : u.obj? i = n.obj? i := by simp only [Machine.obj?, batch.objects]
    rw [e]; exact q.life _
  refine a.install g life (hs.trans (by rw [q.strands]))
    ⟨same, within, g.frames fs, by rw [empty]; intro _ h; contradiction, fun _ => empty⟩ ?_
  intro self b hb
  obtain ⟨mem, ⟨i, eq⟩, ib, frames, inherited, pending⟩ := good b hb
  refine ⟨ib, ?_, fun _ => .inr ⟨t, self, active, empty, joined _ mem,
    inherited.trans holds.symm, ?_, ?_⟩, ?_, fun _ => pending⟩
  · intro f hf
    rw [frames _ hf]
    exact ⟨ib, ⟨[], List.append_nil _⟩, fun _ _ p => p⟩
  · rw [same, eq, List.length_append]
    have := a.route.above.length_le
    simp only [List.length_cons, List.length_nil]
    omega
  · intro y ty pre ne
    rw [eq] at pre ne
    rw [same]
    have sub := (snoc pre).resolve_right ne
    have after : Growth J V m (u.setStrand t) x.origin := g.trans (.sameLists rfl rfl)
    exact (after.route a.route).below y ty sub
  · rw [pending]; intro _ h; contradiction

theorem Turn.ordered (a : Turn J V m x) (q : Quiet m n)
    (g : Growth J V n u x.origin) (hs : u.strands = n.strands) (ho : u.objects = n.objects)
    {fs rest : List (Frame P)}
    (order : ∀ f ∈ fs, Issued u f.origin ∧ (∃ i, f.origin = x.origin ++ [i]) ∧ ¬ Taken u f.origin)
    (caller : Frames m x.id rest)
    (same : t.id = x.id) (within : t.within = x.within)
    (stack : t.frames = fs ++ rest) (empty : t.pending = []) : Result J V m (u.setStrand t) x := by
  have before : Growth J V m n x.origin := .sameLists q.origins q.members
  have grow := before.trans g
  have life : Life m u := by
    intro i
    have e : u.obj? i = n.obj? i := by simp only [Machine.obj?, ho]
    rw [e]; exact q.life _
  refine a.install (added := []) grow life (by simp [hs, q.strands])
    ⟨same, within, ?_, by rw [empty]; intro _ h; contradiction, fun _ => empty⟩ (by simp)
  rw [stack]
  intro f hf
  rcases List.mem_append.mp hf with mem | mem
  · obtain ⟨issued, ⟨i, e⟩, untaken⟩ := order f mem
    refine ⟨issued, a.route.above.trans ⟨[i], e.symm⟩, ?_⟩
    intro y ty pre
    rw [e] at pre
    apply (grow.route a.route).below y ty
    exact (snoc pre).resolve_right fun eq => untaken ((eq.trans e.symm) ▸ ty)
  · exact grow.frames caller _ mem

end Kernel.OtherStep
