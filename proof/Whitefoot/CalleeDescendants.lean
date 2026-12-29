import Whitefoot.CalleeReading
import Whitefoot.ConcurrencyProof.Invariants

/-! # A taken descendant inherits the call row from its waiting starter -/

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

theorem Behind.none (h : Behind m y a s) (shape : FrameReach.Struct m)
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
    obtain ⟨_, p, _, _, _, _, _, parent, active, empty, _, _, mode, joined⟩ := waits member live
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

end Kernel.CalleeRows
