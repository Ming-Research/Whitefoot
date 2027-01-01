module

public import Whitefoot.JoinFrames
public import Whitefoot.CalleeCover
public import Whitefoot.CallProof.StrandTurns
public import Whitefoot.CallProof.Standing

/-! # A binding named at a launch is storage of each function the launch runs under (#2409)

A call numbers its activation after every one of its origin, so the frames of one
strand that run in one origin have falling numbers from the top (`strand_falls`),
and so do those of a strand with its waiting starters' (`Aligned.line_falls`). The
binding a name stands for at the top frame is of the activation of the function that
runs there, or of a member begun under it (`Aligned.home_reach`). So it is storage,
as `ActId.holds` says it, of every function on the line (`Aligned.holds_home`).
-/

@[expose] public section


namespace Kernel.CalleeRows

open CallProof DescribeProof.MemberStacks

variable {ms : Ledger} {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {s : StrandId}
  {st : Strand SourcePt} {f h : Frame SourcePt} {fs : Frames}

/-- Of two frames of one origin the upper one has the greater number. -/
def Falls (fs : Frames) : Prop := fs.Pairwise fun f g => g.act.1 = f.act.1 → g.act.2 < f.act.2

private theorem falls_cons (top : ∀ g ∈ fs, g.act.1 = f.act.1 → g.act.2 < f.act.2) (rest : Falls fs) : Falls (f :: fs) :=
  List.pairwise_cons.mpr ⟨top, rest⟩

/-- The frames of each strand fall. -/
theorem strand_falls (reach : Reaches c env (Machine.start c) m) : ∀ x ∈ m.strands, Falls x.frames := by
  refine reaches_invariant (c := c) (env := env) (fun u : Machine SourcePt => ∀ x ∈ u.strands, Falls x.frames) ?_ ?_ reach
  · intro x mem
    rw [show x = { id := [], frames := [{ point := Code.entry c, act := (Code.entryStart (P := SourcePt) c).act, origin := [] }] }
      from List.mem_singleton.mp mem]
    exact falls_cons (fun _ no => by cases no) .nil
  intro a b src past ih step y hy
  rcases step_turn past step with same | ⟨x, here, same | ⟨X, _, _, _, turn, all⟩⟩
  · exact ih y (same y hy)
  · exact ih y (same y hy)
  rcases all y hy with eq | ⟨old, _⟩ | ⟨_, _, _, g, frames, _⟩
  · rw [eq] at hy ⊢
    have mem := List.mem_of_find?_eq_some here
    have old := ih x mem
    -- An activation that is new is numbered after each frame's of its origin.
    have after : ∀ g : Frame SourcePt, ¬ FrameStep.Allocated a g.act → ∀ v ∈ x.frames, v.act.1 = g.act.1 →
        v.act.2 < g.act.2 := by
      intro g new v hv one
      obtain ⟨low, used⟩ := frame_allocated past mem (mem_framed.mpr ⟨v, hv, rfl⟩)
      refine Nat.lt_of_not_ge fun le => new ⟨?_, one ▸ used⟩
      rw [← one]
      exact Nat.lt_of_le_of_lt le low
    rcases turn with ⟨f, fs, store, evs, ctl, ran, row⟩ | late
    · have distinct : (X.frames.map Frame.act).Nodup := by
        have now := past.tail step
        have found := strand?_of_nodup (FrameReach.struct_reaches now).nd hy
        exact (List.nodup_append.mp (StrandOrigins.everyone now _ _ found).nodup).1
      have moved := row.frames
      rw [ran.frames] at old after
      obtain ⟨top, rest⟩ := List.pairwise_cons.mp old
      have under : ∀ v ∈ fs, v ∈ f :: fs := fun v hv => List.mem_cons_of_mem _ hv
      have stays : ∀ pt : SourcePt, Falls ({ f with point := pt } :: fs) := fun _ => falls_cons top rest
      have above : ∀ g : Frame SourcePt, ¬ FrameStep.Allocated a g.act → ∀ pt : SourcePt,
          ∀ v ∈ ({ f with point := pt } : Frame SourcePt) :: fs, v.act.1 = g.act.1 → v.act.2 < g.act.2 := by
        intro g new pt v hv one
        rcases List.mem_cons.mp hv with rfl | hv
        · exact after g new f List.mem_cons_self one
        · exact after g new v (under v hv) one
      generalize X.frames = L at moved distinct ⊢
      cases moved with
      | goes pt kids _ => exact falls_cons top rest
      | called g pt new _ _ _ => exact falls_cons (above g new pt) (stays pt)
      | members gs pt each _ first =>
        refine List.pairwise_append.mpr ⟨?_, stays pt, fun g hg v hv => above g (each g hg).1 pt v hv⟩
        rw [List.map_append] at distinct
        have apart : gs.Pairwise fun g v => g.act ≠ v.act := List.pairwise_map.mp (List.nodup_append.mp distinct).1
        refine apart.imp_of_mem fun {g v} hg hv ne one => (ne ?_).elim
        exact Prod.ext one.symm ((first g hg).trans (first v hv).symm)
      | returned _ => exact rest
      | replaced g new _ _ _ => exact falls_cons (fun v hv => after g new v (under v hv)) rest
    · rcases late.frames with same | ⟨f, fs, pt, was, now⟩
      · rw [same]
        exact old
      · rw [was] at old
        rw [now]
        obtain ⟨top, rest⟩ := List.pairwise_cons.mp old
        exact falls_cons top rest
  · exact ih y old
  · rw [frames]
    exact falls_cons (fun _ no => by cases no) .nil

/-- Each frame of a line is of a strand no further from the root than the line's. -/
theorem Aligned.line_strand (ok : Aligned ms c m) (reach : Reaches c env (Machine.start c) m) :
    ∀ (fuel : Nat) {s : StrandId} {st : Strand SourcePt}, m.strand? s = some st → st.completed = false →
      ∀ g ∈ m.frameLine fuel s, ∃ t x, m.strand? t = some x ∧ g ∈ x.frames ∧ shorter m t ≤ shorter m s := by
  intro fuel
  induction fuel with
  | zero => exact fun _ _ g mem => by simp [Machine.frameLine] at mem
  | succ k ih =>
    intro s st look live g mem
    simp only [Machine.frameLine, look] at mem
    rcases List.mem_append.mp mem with here | more
    · exact ⟨s, st, look, here, Nat.le_refl _⟩
    · split at more
      · rename_i member
        obtain ⟨p, wait, _⟩ := ok s st look
        obtain ⟨_, _, _, get, active, _, _, less⟩ := Aligned.starter reach look live member wait
        obtain ⟨t, x, found, inside, le⟩ := ih get active g more
        exact ⟨t, x, found, inside, Nat.le_trans le (Nat.le_of_lt less)⟩
      · cases more

/-- The frames of a line fall: those of one origin are of one strand. -/
theorem Aligned.line_falls (ok : Aligned ms c m) (reach : Reaches c env (Machine.start c) m) :
    ∀ (fuel : Nat) {s : StrandId} {st : Strand SourcePt}, m.strand? s = some st → st.completed = false →
      Falls (m.frameLine fuel s) := by
  intro fuel
  induction fuel with
  | zero => exact fun _ _ => by simp [Machine.frameLine, Falls]
  | succ k ih =>
    intro s st look live
    have own := strand_falls reach st (List.mem_of_find?_eq_some look)
    simp only [Machine.frameLine, look]
    split
    · rename_i member
      obtain ⟨p, wait, _⟩ := ok s st look
      obtain ⟨_, _, _, get, active, _, _, less⟩ := Aligned.starter reach look live member wait
      refine List.pairwise_append.mpr ⟨own, ih get active, fun a ha b hb one => ?_⟩
      obtain ⟨t, x, found, inside, le⟩ := ok.line_strand reach k get active b hb
      have origins : a.origin = b.origin :=
        (StrandOrigins.homes reach _ _ look a ha).symm.trans (one.symm.trans (StrandOrigins.homes reach _ _ found b inside))
      have same := StrandOrigins.originsApart reach look found ha inside origins
      subst same
      exact absurd (Nat.lt_of_le_of_lt le less) (Nat.lt_irrefl _)
    · rw [List.append_nil]
      exact own

/-- A function on a falling chain is numbered no later than the activation the head
reads in, where both are of one origin. -/
theorem Chain.body_number (ch : Chain c (h :: fs)) (falls : Falls (h :: fs)) :
    ∀ g ∈ h :: fs, g.point.memberOf = none → g.act.1 = h.readAct.1 → g.act.2 ≤ h.readAct.2 := by
  induction fs generalizing h with
  | nil =>
    intro g mem body _
    obtain rfl := List.mem_singleton.mp mem
    rw [readAct_of_none body]
    exact Nat.le_refl _
  | cons next rest ih =>
    intro g mem body one
    obtain ⟨top, lower⟩ := List.pairwise_cons.mp falls
    by_cases plain : h.point.memberOf = none
    · rw [readAct_of_none plain] at one ⊢
      rcases List.mem_cons.mp mem with rfl | mem
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (top g mem one)
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact absurd body plain
      · rw [ch.2.2.1 plain next rest rfl] at one ⊢
        exact ih ch.rest lower g mem body one

/-- A name at a frame stands for a binding of the activation the frame's function
runs as, or of a member begun under it. -/
theorem Aligned.home_reach (ok : Aligned ms c m) (reach : Reaches c env (Machine.start c) m)
    (look : m.strand? s = some st) (live : st.completed = false) (r : String) :
    ∀ (n : Nat) (h : Frame SourcePt), h.origin.length < n → h ∈ lineOf m s →
      homeIn h.point.inside h.act r = reaching h.point.inside h.act ∨
        (reaching h.point.inside h.act).1.length < (homeIn h.point.inside h.act r).1.length := by
  intro n
  induction n with
  | zero => exact fun _ lt => absurd lt (Nat.not_lt_zero _)
  | succ n ih =>
    intro h bound mem
    have org := line_origin (FrameReach.struct_reaches reach) mem
    cases here : h.point.inside with
    | none => exact .inl rfl
    | some w =>
      obtain ⟨g, there, ⟨d, at_⟩, _, made, _⟩ := ok.launcher reach _ look live (shorter_room m s) h mem
        (member_inside here)
      have launched := made w here
      have small : g.origin.length < n := by
        rw [at_, List.length_append] at bound
        simp only [List.length_cons, List.length_nil] at bound
        omega
      show w.home h.act r = w.base ∨ w.base.1.length < (w.home h.act r).1.length
      rw [launched.base]
      rcases launched.home h.act r with eq | eq
      · refine .inr ?_
        have up := (ok.reaching_above reach look live _ g (Nat.lt_succ_self _) there).1.length_le
        rw [eq, org, at_, List.length_append, List.length_singleton]
        omega
      · rw [eq]
        exact ih g small there

/-- The binding a name stands for at the running frame is storage of every function
the strand runs under, as far up as its starters reach. -/
theorem Aligned.holds_home (ok : Aligned ms c m) (reach : Reaches c env (Machine.start c) m)
    (look : m.strand? s = some st) (live : st.completed = false) (frames : st.frames = h :: fs)
    (reads : h.readAct = reaching h.point.inside h.act) (mem : f ∈ lineOf m s) (body : f.point.memberOf = none)
    (r : String) : f.act.holds (.binding (homeIn h.point.inside h.act r) r) = true := by
  have chain := ok.line (m.strands.length + 1) look live
  have falls := ok.line_falls reach (m.strands.length + 1) look live
  have org : ∀ g ∈ lineOf m s, g.act.1 = g.origin := fun _ mem => line_origin (FrameReach.struct_reaches reach) mem
  have shape : lineOf m s = h :: (fs ++ if st.member then m.frameLine m.strands.length st.starter else []) := by
    show m.frameLine (m.strands.length + 1) s = _
    simp only [Machine.frameLine, look, frames, List.cons_append]
  have head : h ∈ lineOf m s := by
    rw [shape]
    exact List.mem_cons_self
  have own := org f mem
  have near := ok.home_reach reach look live r _ h (Nat.lt_succ_self _) head
  have above := (ok.reaching_above reach look live _ h (Nat.lt_succ_self _) head).2 r
  change Chain c (lineOf m s) at chain
  change Falls (lineOf m s) at falls
  rw [shape] at chain falls org mem
  have pre := chain.body_short org f mem body
  have number := chain.body_number falls f mem body
  rw [reads, ← own] at pre
  rw [reads] at number
  generalize homeIn h.point.inside h.act r = o at near above ⊢
  obtain ⟨o, n⟩ := o
  show ((o == f.act.1 && decide (f.act.2 ≤ n)) || (o != f.act.1 && f.act.1.isPrefixOf o)) = true
  by_cases same : o = f.act.1
  · have long := pre.length_le
    have whole : ((o, n) : ActId) = reaching h.point.inside h.act := near.resolve_right fun less => by
      have less : (reaching h.point.inside h.act).1.length < o.length := less
      rw [same] at less
      omega
    rw [← whole] at number
    have le : f.act.2 ≤ n := number same.symm
    simp [same, le]
  · have under : f.act.1.isPrefixOf o = true := List.isPrefixOf_iff_prefix.mpr (pre.trans above)
    simp [same, under]

#print axioms strand_falls
#print axioms Aligned.holds_home

end Kernel.CalleeRows
