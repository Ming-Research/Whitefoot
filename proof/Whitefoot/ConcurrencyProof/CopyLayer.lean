module

public import Whitefoot.ConcurrencyProof.CopyRedirect
public import Whitefoot.CallProof.MemberFrozen

/-! # Recovering the statement for a physical copy access [WAIT-2]

Number the history through both the launch and the turn. The endpoint
of the access induction is the successor of that turn. In particular
there is no need to assume anything about a later reduction to get the
statement of the write.
-/

@[expose] public section


namespace Kernel.JoinCopies
open CallProof

variable {T K Q : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
  {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
  {view : LaunchReading SourcePt Q T} {b : MemberSite SourcePt} {z : StrandId} {k : MemberKey}
  {last m n : Machine SourcePt} {src : StepSource} {e : Event} {a : Access} {i : Nat}

/-- Number both edges on one run, keeping the entries of this launch. -/
theorem IntervalStep.numbered (h : IntervalStep c env last b z k m n src) :
    ∃ ms t j, RunTo c env ms (t + 1) ∧ ms t = m ∧ ms (t + 1) = n ∧
      ms j = b.before ∧ ms (j + 1) = b.start ∧ j < t ∧
      MemberLaunch c env ms (t + 1) j b.starter b.frame b.entries b.cells b.next z k := by
  obtain ⟨reach, look, mode, idle, frames, row, _, launch, _⟩ := h.launch
  obtain ⟨path, t, j, ran, atTurn, early, start, after⟩ :=
    path_through (src := .strand b.starter.id) reach launch h.path
  obtain ⟨ms, run, end_, same⟩ := append_step ran atTurn h.step
  have before := (same t (Nat.le_refl _)).trans atTurn
  have atLaunch := (same j (Nat.le_of_lt early)).trans start
  have edge : stepAt c env (ms j) (.strand b.starter.id) = some (ms (j+1)) := by
    rw [atLaunch, same (j+1) early, after]
    exact launch
  have site : AtSite c (ms j) b.starter b.frame b.entries b.cells b.next := by
    rw [atLaunch]
    exact ⟨look, idle, mode, frames, b.store, row⟩
  have listed := h.taken.1
  rw [← before] at listed
  obtain ⟨l, st, g, entries, cells, next, L⟩ :=
    member_launched (run.before (Nat.le_succ t)) listed h.taken.2
  obtain ⟨eq, frame⟩ := launch_index run (Nat.lt_succ_of_lt early) site edge
    (L.within (Nat.lt_succ_of_lt L.begins.lt)) h.starts.1.symm (by rw [atLaunch]; exact h.starts.2.1.symm)
  subst l
  subst g
  have sameStarter := (LaunchViews.atSite_unique (run.started (Nat.le_of_lt
    (Nat.lt_succ_of_lt early))) site L.site rfl).1
  subst st
  obtain ⟨store, events, actual⟩ := L.site.2.2.2.2
  obtain ⟨_, evs, expected⟩ := site.2.2.2.2
  rw [expected] at actual
  cases actual
  exact ⟨ms, t, j, run, before, end_, atLaunch, (same (j + 1) early).trans after,
    early, L.within (Nat.lt_succ_of_lt early)⟩

theorem IntervalStep.layer (h : IntervalStep c env last b z k m n src)
    (free : RaceFreeRuns c env)
    (joint : ∀ ms t, RunTo c env ms (t + 1) → ms t = m → ms (t + 1) = n →
      MemberResult prog c env r view ms (t + 1))
    (mem : e ∈ stepEvents m n) (kind : e.kind = .access a)
    (root : a.place.root = (copyPlace (z, 0) i).root) :
    LayerRecord c env view n b.before m b.frame z e.strand k a := by
  have under := (h.actor mem kind root).2
  obtain ⟨ms, t, j, run, before, end_, atLaunch, _, early, launch⟩ := h.numbered
  have lt := Nat.lt_succ_self t
  rw [← before, ← end_] at mem
  obtain ⟨idx, seen⟩ := List.getElem?_of_mem mem
  rw [stepEvents, List.getElem?_drop, Array.getElem?_toList] at seen
  have turn : AtTurn ms t ((ms t).trace.size + idx) e := ⟨Nat.le_add_right _ _, seen⟩
  obtain ⟨_, _, _, made, _⟩ := turn.made run lt kind
  have named : ¬ OwnRelease (ms t) e.strand a := by
    rintro ⟨_, ⟨obj, _, place, _⟩, _⟩
    rw [place] at root
    cases obj <;> cases root
  have layers := ((joint ms t run before end_).accesses t lt _ _ _ _ made named).2
  have record := layers j b.starter b.frame b.entries b.cells b.next z k launch
    early (free _ (run.started (Nat.le_of_lt (Nat.lt_succ_of_lt early)))) under
  rwa [end_, atLaunch, before] at record

end Kernel.JoinCopies
