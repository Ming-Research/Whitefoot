import Whitefoot.ConcurrencyProof.MemberOtherStepsStarts

/-! # Replacing the running strand after a step -/

namespace Kernel.OtherStep

variable {P Q : Type} {J : Judges Q} {V : Views Q} {m n u : Machine P}
  {x t : Strand P} {s o : StrandId}

structure Turn (J : Judges Q) (V : Views Q) (m : Machine P) (x : Strand P) : Prop where
  valid : Valid J V m
  here : m.strand? x.id = some x
  active : x.completed = false
  ready : Ready m x

theorem Turn.loc (a : Turn J V m x) : Local m x := a.valid.strand _ a.here

theorem Turn.route (a : Turn J V m x) : Route m x.id x.origin := a.valid.route a.here

theorem Turn.seen (a : Turn J V m x) : ∀ y, Taken m y → Issued m y := by
  rintro y ⟨k, hk, tk⟩
  exact (a.valid.views y k hk tk).1

private theorem set_other (n : Machine P) (t : Strand P) (ne : s ≠ t.id) :
    (n.setStrand t).strand? s = n.strand? s := by
  simp only [Machine.setStrand, Machine.strand?]
  induction n.strands with
  | nil => rfl
  | cons b bs ih =>
    by_cases e : b.id = t.id
    · have d : (t.id == s) = false := by simp [Ne.symm ne]
      simp only [List.map_cons, List.find?_cons, e, beq_self_eq_true, ite_true, d, ih]
    · have d : (b.id == t.id) = false := by simp [e]
      simp only [List.map_cons, List.find?_cons, d, Bool.false_eq_true, ite_false, ih]

private theorem set_self_lookup (h : n.strand? t.id = some x) :
    (n.setStrand t).strand? t.id = some t := by
  simp only [Machine.setStrand, Machine.strand?] at *
  revert h
  induction n.strands with
  | nil => intro h; contradiction
  | cons b bs ih =>
    intro h
    cases e : b.id == t.id with
    | true => simp only [List.map_cons, e, ite_true, List.find?_cons, beq_self_eq_true]
    | false =>
      simp only [List.map_cons, List.find?_cons, e, Bool.false_eq_true, ite_false] at h ⊢
      exact ih h

private theorem extended {added : List (Strand P)} (hs : n.strands = m.strands ++ added)
    (h : m.strand? s = some x) : n.strand? s = some x := by
  simp only [Machine.strand?] at *
  simp [hs, List.find?_append, h]

theorem Turn.install (a : Turn J V m x) {added : List (Strand P)}
    (g : Growth J V m n x.origin) (life : Life m n)
    (hs : n.strands = m.strands ++ added) (upd : Update n x t)
    (new : (n.setStrand t).strand? t.id = some t →
      ∀ b ∈ added, Local (n.setStrand t) b) :
    Result J V m (n.setStrand t) x := by
  have self := set_self_lookup (t := t) (extended hs (upd.id.symm ▸ a.here))
  have grow : Growth J V m (n.setStrand t) x.origin := g.trans (.sameLists rfl rfl)
  refine finish a.valid a.here a.active a.ready grow ?_ life ?_
  · intro i ne b h
    rw [set_other _ _ (by rw [upd.id]; exact ne)]
    exact extended hs h
  · intro b hb
    by_cases e : b.id = t.id
    · rw [e, self] at hb
      cases hb
      exact .inr (.inl ⟨upd.id, upd.within, (Growth.sameLists (J := J) (V := V)
        (o := x.origin) (m := n) (n := n.setStrand t) rfl rfl).frames upd.frames,
        upd.queue, upd.done⟩)
    · rw [set_other _ _ e] at hb
      cases old : m.strand? b.id with
      | none =>
        simp only [Machine.strand?] at hb old
        rw [hs, List.find?_append, old] at hb
        exact .inr (.inr (new self b (List.mem_of_find?_eq_some hb)))
      | some r =>
        have hr := extended hs old
        rw [hr] at hb
        cases hb
        exact .inl ⟨rfl, fun eq => e (eq.trans upd.id.symm)⟩

theorem Turn.put (a : Turn J V m x) (g : Growth J V m n x.origin)
    (life : Life m n) (hs : n.strands = m.strands)
    (same : t.id = x.id) (within : t.within = x.within)
    (frames : Frames m x.id t.frames) (queue : Queue n t.writes t.pending)
    (done : t.completed = true → t.pending = []) : Result J V m (n.setStrand t) x :=
  a.install (added := []) g life (by simpa using hs)
    ⟨same, within, g.frames frames, queue, done⟩ (by simp)

theorem Turn.quiet (a : Turn J V m x) (q : Quiet m n)
    (same : t.id = x.id) (within : t.within = x.within)
    (frames : Frames m x.id t.frames) (empty : t.pending = []) :
    Result J V m (n.setStrand t) x :=
  a.put (.sameLists q.origins q.members) q.life q.strands same within frames
    (by rw [empty]; intro _ h; contradiction) (fun _ => empty)

theorem Turn.count (a : Turn J V m x) (q : Quiet m n) {c : Counts}
    (le : (m.counts x.origin).started ≤ c.started)
    (same : t.id = x.id) (within : t.within = x.within)
    (frames : Frames m x.id t.frames) (empty : t.pending = []) :
    Result J V m ((n.setCounts x.origin c).setStrand t) x := by
  refine a.put (count_growth ?_ le q.members) q.life q.strands same within frames
    (by rw [empty]; intro _ h; contradiction) (fun _ => empty)
  simp only [Machine.setCounts, q.origins]

theorem Turn.go (a : Turn J V m x) (q : Quiet m n) {pt : P}
    (same : t.id = x.id) (within : t.within = x.within)
    (fs : t.frames = x.frames) (empty : t.pending = []) :
    Result J V m (n.setStrand (t.goto pt)) x := by
  unfold Strand.goto
  split
  · rename_i f rest e
    refine a.quiet (t := { t with frames := { f with point := pt } :: rest })
      q same within ?_ empty
    intro g hg
    have frames := a.loc.frames
    rw [← fs, e] at frames
    rcases List.mem_cons.mp hg with rfl | mem
    · exact frames f List.mem_cons_self
    · exact frames _ (List.mem_cons_of_mem _ mem)
  · exact a.quiet q same within (fs.symm ▸ a.loc.frames) empty

theorem Result.commit (res : Result J V m n x) (e : List Effect) :
    Result J V m (Kernel.commit n e) x := by
  refine ⟨⟨?_, res.valid.views, res.valid.dead⟩, res.kept, res.same, res.life⟩
  intro b hb
  have l := res.valid.strand b hb
  have g : Growth J V n (Kernel.commit n e) x.origin := .sameLists rfl rfl
  exact ⟨l.issued, g.frames l.frames, l.linked, l.queue, l.done⟩

end Kernel.OtherStep
