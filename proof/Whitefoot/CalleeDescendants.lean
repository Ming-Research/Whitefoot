module

public import Whitefoot.CalleeReading
public import Whitefoot.ConcurrencyProof.Invariants

/-! # A taken descendant inherits the call row from its waiting starter -/

@[expose] public section


namespace Kernel.CalleeRows

open FrameStep

variable {c : Started SiteCode} {E : Env → Prop} {s y : StrandId} {a : ActId}
  {x X : Strand SourcePt} {m n : Machine SourcePt} {ty : SourceTyping}
  {env : Env} {src : StepSource} {t : Table}

/-- A function with a longer origin intervenes. It can be on any
starter, including one beyond the strand currently running. -/
def Behind (m : Machine SourcePt) (y : StrandId) (a : ActId) (s : StrandId) : Prop :=
  ∃ fuel f, f ∈ m.frameLine fuel s ∧ f.act.2 ≠ 0 ∧
    a.1.length < f.origin.length ∧ y <+: f.origin

private theorem longer {i j : Nat} (le : i ≤ j) :
    m.frameLine i s <+: m.frameLine j s := by
  induction i generalizing s j with
  | zero => simp [Machine.frameLine]
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases look : m.strand? s with
      | none => simp [Machine.frameLine, look]
      | some st =>
        simp only [Machine.frameLine, look]
        split
        · obtain ⟨rest, eq⟩ := ih (s := st.starter) (Nat.le_of_succ_le_succ le)
          exact ⟨rest, by rw [List.append_assoc, eq]⟩
        · exact List.prefix_refl _

private theorem blocked {xs rest : Frames} {g : Frame SourcePt}
    (chain : Chain c (xs ++ rest)) (org : ∀ f ∈ xs, f.act.1 = f.origin)
    (mem : g ∈ xs ++ rest) (body : g.point.memberOf = none)
    (short : a.1.length < g.origin.length) (inside : y <+: g.origin)
    (present : ∃ f ∈ xs.filter (fun f => y.isPrefixOf f.origin), f.act = a)
    (pass : ((xs.filter fun f => y.isPrefixOf f.origin).takeWhile
      (·.act != a)).all (·.point.memberRole) = true) : False := by
  induction xs with
  | nil => simp at present
  | cons f fs ih =>
    rw [List.cons_append] at chain mem
    have ne : f.act ≠ a := by
      intro eq
      have pre := (chain.below g mem body).length_le
      rw [← org f List.mem_cons_self, eq] at pre
      exact Nat.not_lt_of_ge pre short
    have tail : ∃ h ∈ fs.filter (fun h => y.isPrefixOf h.origin), h.act = a := by
      obtain ⟨h, found, eq⟩ := present
      obtain ⟨here, sel⟩ := List.mem_filter.mp found
      exact ⟨h, List.mem_filter.mpr ⟨(List.mem_cons.mp here).resolve_left
        (fun e => ne (e ▸ eq)), sel⟩, eq⟩
    rw [List.filter_cons] at pass
    have next : g ∈ fs ++ rest := by
      rcases List.mem_cons.mp mem with rfl | below
      · simp only [ite_eq_left (List.isPrefixOf_iff_prefix.mpr inside), List.takeWhile_cons,
          bne_iff_ne.mpr ne, ↓reduceIte, List.all_cons, Bool.and_eq_true] at pass
        exact (role_iff.mp pass.1 body).elim
      · exact below
    refine ih chain.rest (fun v hv => org v (List.mem_cons_of_mem _ hv)) next tail ?_
    split at pass
    · simp only [List.takeWhile_cons, bne_iff_ne.mpr ne, ↓reduceIte,
        List.all_cons, Bool.and_eq_true] at pass
      exact pass.2
    · exact pass

theorem Behind.noRow (h : Behind m y a s) (shape : FrameReach.Struct m)
    (aligned : Aligned m.members c m) (look : m.strand? s = some x) (live : x.completed = false) :
    m.beginning? y a s = none := by
  cases hit : m.beginning? y a s with
  | none => rfl
  | some b =>
    obtain ⟨_, _, row, _⟩ := beginning_iff.mp hit
    simp only [Machine.rowOf, Machine.memberLine, Bool.and_eq_true, List.any_eq_true,
      beq_iff_eq] at row
    obtain ⟨k, g, mem, pos, short, pre⟩ := h
    have plain : g.point.memberOf = none := by
      apply Classical.byContradiction
      intro role
      exact pos (((aligned.tag mem).mp role).1)
    let j := m.strands.length + 1
    have chain := aligned.line (j + k) look live
    have there := (longer (m := m) (s := s) (Nat.le_add_left k j)).subset mem
    obtain ⟨rest, eq⟩ := longer (m := m) (s := s) (Nat.le_add_right j k)
    rw [← eq] at chain there
    exact (blocked chain (fun _ h => line_origin shape h) there plain short pre row.1.2 row.2).elim

/-- The whole line of a waiting starter stays put, including any
further ancestors waiting for that starter. -/
private theorem fixed (shape : FrameReach.Struct m) (ok : Aligned m.members c m)
    (step : stepAt c env m src = some n) (look : m.strand? s = some x)
    (live : x.completed = false) (member : x.member = true) (k : Nat) :
    n.frameLine k x.starter = m.frameLine k x.starter := by
  induction k generalizing s x with
  | zero => rfl
  | succ k ih =>
    obtain ⟨_, waits, _⟩ := ok s x look
    obtain ⟨_, p, _, _, _, _, _, parent, active, empty, _, _, mode, joined⟩ := waits.2 member live
    have holds : p.mode.joins x.id = true := by
      rw [mode]
      exact List.contains_iff_mem.mpr joined
    have kept := Invariants.starterKept shape.inv step
      (show m.strand? x.id = some x by rw [found_id look]; exact look) live parent empty holds
    simp only [Machine.frameLine, kept, parent]
    split
    · rename_i yes
      rw [ih parent active yes]
    · rfl


/-- When an intervening function is on the starter's line, both slots
still name the same row. A member executing the body's own statements
has no such constraint. -/
def Inherited (m : Machine SourcePt) (y : StrandId) (a : ActId) (t : Table) : Prop :=
  ∀ x ∈ m.strands, x.member = true → x.completed = false → Behind m y a x.starter →
    t x.id = t x.starter

private theorem records (step : stepAt c env m src = some n) (shape : FrameReach.Struct m)
    (mem : X ∈ n.strands) :
    (∃ x ∈ m.strands, HeldLive.Same x X ∧ (X.completed = false → x.completed = false)) ∨
    (∃ s, src = .strand s ∧ m.strand? X.id = none ∧ (X.member = true → X.starter = s)) := by
  have old : X ∈ m.strands → _ := fun h =>
    show (∃ x ∈ m.strands, HeldLive.Same x X ∧ (X.completed = false → x.completed = false)) ∨
      (∃ s, src = .strand s ∧ m.strand? X.id = none ∧ (X.member = true → X.starter = s)) from
      .inl ⟨X, h, .refl _, id⟩
  rcases HeldLive.stepRecords step with ⟨x, z, look, live, after, follows, all⟩ | eq
  · rcases all X mem with was | rfl | born
    · exact old was
    · exact .inl ⟨_, List.mem_of_find?_eq_some look, follows.same, fun _ => live⟩
    by_cases was : X ∈ m.strands
    · exact old was
    have nd := (structural shape step).nd
    by_cases same : X.id = src.concerns
    · have changed := strand?_of_nodup nd mem
      rw [same, after] at changed
      have ex := Option.some.inj changed
      subst X
      exact .inl ⟨_, List.mem_of_find?_eq_some look, follows.same, fun _ => live⟩
    have fresh : m.strand? X.id = none := by
      cases pre : m.strand? X.id with
      | none => rfl
      | some w =>
        have changed := strand?_of_nodup nd mem
        have rel := stepAt_rel shape.inv step
        by_cases diff : n.strand? X.id = m.strand? X.id
        · rw [diff, pre] at changed
          have hw := List.mem_of_find?_eq_some pre
          exact (was ((Option.some.inj changed) ▸ hw)).elim
        exact pre.symm.trans (rel.strands _ same diff).1
    cases src with
    | strand s =>
      refine .inr ⟨s, rfl, fresh, fun member => ?_⟩
      exact (born.starter member).1.trans (found_id after)
    | host _ | terminate =>
      have ids := OwnStep.host_ids (fun _ e => by cases e) step
      have h : X.id ∈ n.strands.map (·.id) := List.mem_map.mpr ⟨X, mem, rfl⟩
      rw [ids] at h
      obtain ⟨w, hw, e⟩ := List.mem_map.mp h
      have got := strand?_of_nodup shape.nd hw
      rw [e, fresh] at got
      cases got
  · exact old (eq ▸ mem)

theorem Inherited.next {t' : Table} (h : Inherited m y a t)
    (shape : FrameReach.Struct m) (ok : Aligned m.members c m)
    (step : stepAt c env m src = some n)
    (kept : ∀ z st, m.strand? z = some st → m.beginning? y a z = none → t' z = t z)
    (new : ∀ z k, src = .strand k → m.strand? z = none → t' z = t' k) :
    Inherited n y a t' := by
  intro X mem member live behind
  rcases records step shape mem with ⟨x, old, same, alive⟩ | ⟨s, eq, fresh, starter⟩
  · rw [same.starter] at behind
    have look := strand?_of_nodup shape.nd old
    have isMember := same.member.symm.trans member
    have active := alive live
    obtain ⟨k, g, line, data⟩ := behind
    rw [fixed shape ok step look active isMember k] at line
    have parent : Behind m y a x.starter := ⟨k, g, line, data⟩
    have child : Behind m y a x.id := by
      refine ⟨k + 1, g, ?_, data⟩
      simp only [Machine.frameLine, look, isMember, ↓reduceIte]
      exact List.mem_append_right _ line
    obtain ⟨_, waits, _⟩ := ok _ _ look
    obtain ⟨_, _, _, _, _, _, _, found, ready, _⟩ := waits.2 isMember active
    rw [same.id, same.starter, kept _ _ look (child.noRow shape ok look active),
      kept _ _ found (parent.noRow shape ok found ready)]
    exact h _ old isMember active parent
  · rw [starter member]
    exact new X.id s eq fresh

theorem Inherited.follow {start : Machine SourcePt} {initial : Table} {who : StrandId → Prop}
    (h : Inherited start y a initial) (account : Account c E y a start initial)
    (inputs : Inputs c ty) (allow : E env)
    (path : FollowedRuns c env (Machine.beginning? y a) who start initial m t) :
    Inherited m y a t := by
  induction path with
  | refl => exact h
  | @step u w pre z path _ step ih =>
    have old := account.follow allow path
    refine ih.next old.shape ((old.ready inputs).2 (Future.refl u))
      (src := .strand z) (env := env) step ?_ ?_
    · intro b st look no
      by_cases eq : b = z
      · subst b
        simp [stillExecuting, no]
      · simp [stillExecuting, eq, look]
    · intro b k eq fresh
      cases eq
      simp [stillExecuting, fresh]
  | @host u w pre what path other step ih =>
    have old := account.follow allow path
    exact ih.next old.shape ((old.ready inputs).2 (Future.refl u)) step
      (fun _ _ _ _ => rfl) (fun _ k eq => (other k eq).elim)

theorem inheritedRun (inputs : Inputs c ty)
    (path : FollowedRuns c env (Machine.beginning? y a) (fun _ => True)
      (Machine.start c) (fun _ => none) m t) : Inherited m y a t :=
  Inherited.follow (fun _ _ _ _ _ => rfl) Account.initial inputs (E := (· = env)) rfl path

theorem inheritedAlone {now : Table} (inputs : Inputs c ty)
    (pre : FollowedRuns c env (Machine.beginning? y a) (fun _ => True)
      (Machine.start c) (fun _ => none) m t)
    (path : FollowedRuns c env.solo (Machine.beginning? y a) (· = s) m t n now) :
    Inherited n y a now :=
  (inheritedRun inputs pre).follow
    (E := fun e => e = env ∨ e = env.solo) (Account.initial.follow (.inl rfl) pre)
    inputs (.inr rfl) path

#print axioms inheritedRun
#print axioms inheritedAlone

end Kernel.CalleeRows
