import Whitefoot.CallProof.MemberRoots

/-! # Redirects inherited from a member's starter [PAR-4] -/

namespace Kernel.CallProof

variable {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j t : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y : StrandId} {k : MemberKey}

private theorem outside_unchanged {m n : Machine SourcePt} {src : StepSource}
    (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (present : Lineage.Present m y) (outside : ¬ y <+: src.concerns)
    {s : StrandId} {z : Strand SourcePt} (below : y <+: s) (found : n.strand? s = some z) :
    m.strand? s = some z := by
  by_cases same : n.strand? s = m.strand? s
  · exact same.symm.trans found
  have ne : s ≠ src.concerns := fun eq => outside (eq ▸ below)
  have inv := FrameStep.inv_reaches reach (FrameStep.inv_start c)
  have absent := ((FrameStep.stepAt_rel inv step).strands s ne same).1
  rcases HeldLive.stepRecords step with ⟨x, _, get, _⟩ | eq
  · have going : src ≠ .terminate := by
      rintro rfl
      exact same (ChildWrites.strand?_of (HeldLive.terminateStrands step) s)
    obtain ⟨i, child⟩ := StrandOrigins.started reach step going ne absent found
    rw [child] at below
    rcases Lineage.lastChild below with sub | self
    · exact absurd ((MemberBeside.ownerOf reach get).longest y present sub) outside
    · obtain ⟨_, here⟩ := present
      rw [child, ← self, here] at absent
      cases absent
  · exact absurd (ChildWrites.strand?_of eq s) same

/-- Every redirect added after this launch goes to a root owned by
the member. An external destination therefore came from its starter. -/
theorem MemberLaunch.inherited_redirect (L : MemberLaunch c env ms p j st g members cells next y k)
    (run : RunTo c env ms p) (jt : j < t) (tp : t ≤ p)
    (z : Strand SourcePt) (look : (ms t).strand? z.id = some z) (below : y <+: z.id)
    (e : CellPlaces × Place) (mem : e ∈ z.redirect) (outside : ¬ OwnRoot y e.2.root) :
    e ∈ st.redirect := by
  induction t generalizing z with
  | zero => omega
  | succ u ih =>
    have up := Nat.le_of_lt tp
    have reach := run.started up
    have old (w : Strand SourcePt) (hw : w ∈ (ms u).strands) (sub : y <+: w.id)
        (entry : e ∈ w.redirect) : e ∈ st.redirect := by
      by_cases first : u = j
      · subst u
        have used := (FrameStep.inv_reaches reach (FrameStep.inv_start c)).ids w hw
        rw [L.id] at sub
        have := used _ _ sub
        omega
      apply ih (z := w) <;> first
        | exact up
        | exact strand?_of_nodup (strandIds_nodup reach) hw
        | exact sub
        | exact entry
        | omega
    have choose : ∃ src, stepAt c env (ms u) src = some (ms (u + 1)) ∧
        (u = j → src.concerns = st.id) := by
      by_cases first : u = j
      · subst u
        exact ⟨.strand st.id, L.begins.begins.step, fun _ => rfl⟩
      obtain ⟨src, step⟩ := run.2 u tp
      exact ⟨src, step, fun eq => (first eq).elim⟩
    obtain ⟨src, step, starter⟩ := choose
    have parent (x : Strand SourcePt) (get : (ms u).strand? src.concerns = some x)
        (entry : e ∈ x.redirect) : e ∈ st.redirect := by
      by_cases first : u = j
      · rw [starter first, first, L.site.1] at get
        cases get
        exact entry
      by_cases under : y <+: src.concerns
      · exact old x (List.mem_of_find?_eq_some get) (by rw [Lineage.foundId get]; exact under) entry
      have present := (StrandTrace.growth (run.started L.begins.lt)
        (run.reaches (show j < u by omega) up)).present y L.child
      exact old z (List.mem_of_find?_eq_some (outside_unchanged reach step present under below look)) below mem
    rcases HeldLive.stepRecords step with ⟨x, X, get, _, _, fol, all⟩ | same
    · rcases all z (List.mem_of_find?_eq_some look) with was | rfl | born
      · exact old z was below mem
      · rw [fol.same.redirect] at mem
        exact parent x get mem
      · rcases born.copies e mem with prev | ⟨_, eq⟩
        · rw [ReplayPlaces.redirectOf, fol.same.redirect] at prev
          exact parent x get prev
        · apply False.elim
          apply outside
          rw [eq]
          exact List.isPrefixOf_iff_prefix.mpr below
    · have was := List.mem_of_find?_eq_some look
      rw [same] at was
      exact old z was below mem

end Kernel.CallProof
