module

public import Whitefoot.CallProof.MemberStart
public import Whitefoot.ConcurrencyProof.MemberSharedHandles

/-! # Joins while a call member is still running [WAIT-2] -/

@[expose] public section


namespace Kernel.CallProof

variable {c : Started SiteCode} {env : Env}
  {ms : Nat → Machine SourcePt} {p t j u : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {v y w : StrandId} {k l : MemberKey} {src : StepSource} {e : Event}

/-- Along the chosen path up to a turn that actually happens, completion
cannot have been followed by another turn of that strand. -/
theorem keeps_to_turn (run : RunTo c env ms p) (le : u ≤ t) (lt : t < p) :
    MemberBeside.Keeps (ms u) (ms t) := by
  induction t with
  | zero =>
    have : u = 0 := by omega
    subst u
    exact .refl _
  | succ t ih =>
    by_cases eq : u = t + 1
    · rw [eq]
      exact .refl _
    have tp : t < p := by omega
    have reach := run.started (Nat.le_of_lt tp)
    obtain ⟨_, step⟩ := run.2 t tp
    obtain ⟨_, after⟩ := run.2 (t + 1) lt
    exact (ih (by omega) tp).trans (MemberBeside.keepsStep reach step
      (MemberSharedHandles.not_terminate reach step (LateSteps.goingBefore after)))

/-- A join event identifies a child of an origin owned by its strand.
Only the machine's strand records are needed. -/
theorem join_owner (run : RunTo c env ms p) (up : u < p)
    (step : stepAt c env (ms u) src = some (ms (u + 1)))
    (mem : e ∈ stepEvents (ms u) (ms (u + 1))) (kind : e.kind = .join w) :
    (∃ z, (ms u).strand? src.concerns = some z ∧ z.pending = [] ∧ z.mode.joins w = true) ∧
      ∃ o i, w = o ++ [i] ∧ Lineage.Owner (ms u) src.concerns o := by
  have reach := run.started (Nat.le_of_lt up)
  obtain ⟨_, low, seen⟩ := HandleOrder.step_index mem
  rcases StepUses.sources reach step with ⟨s, z, rfl, look, path⟩ | ⟨_, _, es, tr, each⟩
  · obtain ⟨_, here, _⟩ := StepUses.eventAt path low seen
    have from_ := here.src
    rw [kind] at from_
    cases from_ with
    | idle _ _ join =>
      have joins := (join w rfl).2
      refine ⟨⟨z, look, join w rfl⟩, (StepKeeps.sound reach _ _ look).kids w (List.mem_append_right _ ?_)⟩
      cases mode : z.mode with
      | joining ids cells next =>
        exact List.contains_iff_mem.mp (show ids.contains w = true by simpa [mode, Mode.joins] using joins)
      | _ => simp [mode, Mode.joins] at joins
  · rw [StepCounts.stepEvents_append tr] at mem
    exact absurd kind ((each e mem).2.2 w)

/-- The starter cannot take a step until the live member has
completed. This applies even if another member has already returned. -/
theorem MemberLaunch.starter_waits (L : MemberLaunch c env ms p j st g members cells next y k)
    (run : RunTo c env ms p) (ju : j < u) (ut : u < t) (lt : t < p)
    (busy : ∃ z, (ms t).strand? y = some z ∧ z.completed = false)
    (step : stepAt c env (ms u) src = some (ms (u + 1)))
    (present : Lineage.Present (ms u) src.concerns) :
    ¬ Lineage.Owner (ms u) src.concerns g.origin := by
  intro owner
  obtain ⟨_, _, _, ready⟩ := L.running
  have ok := Launch.reachedValid L.begins.begins.running.1
  have left := Launch.takenExact ready L.choice L.begins.begins.step
  have child := left.childAt ok (ok.strands _ (List.mem_of_find?_eq_some ready.lookup)).1
    (List.getElem?_eq_getElem L.index)
  rw [← L.id] at child
  have up := Nat.lt_trans ut lt
  obtain ⟨z, look, same, _⟩ := (keeps_to_turn run ju up).records _ _ child
  have member : z.member = true := same.member
  obtain ⟨later, found, _, back⟩ := (keeps_to_turn run (Nat.le_of_lt ut) lt).records _ _ look
  obtain ⟨_, here, active⟩ := busy
  cases Option.some.inj (found.symm.trans here)
  have reach := run.started (Nat.le_of_lt up)
  have log := StrandTrace.logged reach
  obtain ⟨_, _, edge, parent⟩ := log.parent look member
  obtain ⟨rfl, _⟩ := Lineage.sameEdge (edge.symm.trans L.id)
  obtain ⟨_, _, began⟩ := log.begun y z look (log.apart look member).2.1
  have starter := parent.unique owner (began.starter member ▸ log.known _ _ began.here) present
  obtain ⟨_, after⟩ := run.2 (u + 1) (by omega)
  have live := MemberSharedHandles.not_terminate reach step (LateSteps.goingBefore after)
  have eq := MemberBeside.noneBelow reach step live
    (.member look member (by rw [starter]; exact .self)) look (back active)
  have pre := owner.under
  rw [← eq, L.id] at pre
  have := Lineage.lengthLe pre
  simp at this
  omega

/-- A join taking a result from below the sibling must be internal to
that sibling. A join of the sibling itself would resume the starter. -/
theorem MemberLaunch.join_below (L : MemberLaunch c env ms p j st g members cells next y k)
    (V : MemberLaunch c env ms p j st g members cells next v l)
    (run : RunTo c env ms p) (ju : j < u) (ut : u < t) (lt : t < p)
    (busy : ∃ z, (ms t).strand? y = some z ∧ z.completed = false)
    (step : stepAt c env (ms u) src = some (ms (u + 1)))
    (mem : e ∈ stepEvents (ms u) (ms (u + 1))) (kind : e.kind = .join w)
    (under : v <+: w) : v <+: src.concerns := by
  have up := Nat.lt_trans ut lt
  obtain ⟨⟨z, look, _⟩, o, i, edge, owner⟩ := join_owner run up step mem kind
  rw [edge] at under
  rcases Lineage.lastChild under with pre | eq
  · have here := (StrandTrace.growth (run.started V.begins.lt)
      (run.reaches ju (Nat.le_of_lt up))).present v V.child
    exact owner.longest v here pre
  · have same := (Lineage.sameEdge (eq.symm.trans V.id)).1
    rw [same] at owner
    exact (L.starter_waits run ju ut lt busy step ⟨z, look⟩ owner).elim

#print axioms MemberLaunch.join_below

end Kernel.CallProof
