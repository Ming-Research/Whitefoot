module

public import Whitefoot.SafetyPremises.Ownership
public import Whitefoot.ViewsProof.Realized
public import Whitefoot.ReadyArrivalsProof
public import Whitefoot.OwnProofs.Stops

@[expose] public section


namespace Kernel

variable {R : Reader} {w : Witness R} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- The code realizes chapter 7's bodies: the conjuncts other chapters judge,
from the two views' agreement. -/
theorem codeRealizes (accepts : R.Accepts src) (h : OwnershipPremises w src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (never : LaunchesNone (R.started src start received) env) :
    RealizesProgram (R.started src start received) env (R.cells src) (R.answers src) (R.bodies src) w.nodeOf w.ownVal :=
  letI := R.bodyTypes src
  viewsRealize (Started SiteCode) SourcePt R.BodyTy R.Clause (R.started src start received) env (R.cells src) (R.answers src) (R.bodies src)
    (R.functions src) (R.nodeStates src) w.views w.nodeOf w.ownVal accepts.ownership accepts.calls h.views
    (h.realizes free never)

/-- Classify the actual failing step before consulting the source row. -/
theorem orderedOwnership {c : Started SiteCode} {e : Env}
    (checks : ∀ m xs, Execution c e (m :: xs) → NoneTaken m → OrderedChecks c e m) :
    OwnershipStopsIn c e NoneTaken := by
  intro m s why reach limit step owned
  obtain ⟨xs, run⟩ := ReadyArrivalsProof.execution_of_reaches reach
  have h := checks m xs run limit
  obtain ⟨site, here⟩ := Stops.site_of_stop step owned
  by_cases machine : siteGroup site why = .machine
  · exact machineStopsExcluded _ _ c e m s why reach ⟨step, owned, site, here, machine⟩
  by_cases row : site = .row
  · subst site
    obtain ⟨live, st, hs, hc, hx⟩ := Stops.stuck_at step
    simp only [siteAt, hs] at here
    cases hp : st.pending with
    | cons p rest =>
      cases p with
      | release | endOfLife => simp [hp] at here
      | drop => simp only [hp] at here; split at here <;> contradiction
    | nil =>
      simp only [hp] at here
      cases hm : st.mode with
      | host | atomic => simp [hm] at here
      | joining => simp only [hm] at here; split at here <;> contradiction
      | run =>
        simp only [hm] at here
        cases hf : st.frames with
        | nil => simp [hf] at here
        | cons f rest =>
          simp only [hf] at here
          cases hr : execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
          | ok store events ctl =>
            simp only [hr] at here
            cases ctl <;> simp [controlSite] at here
          | stuck reason =>
            simp only [stepStrand, live, hs, hc, hx, Bool.false_eq_true, ↓reduceIte, hp, hm, rowStep, hf] at step
            simp only [Strand.reach] at step hr
            simp only [hr] at step
            cases step
            exact h.row s st f ⟨reach, live, hs, hp, hm, rest, hf⟩ _ hr owned
  · exact h.other s why site here row machine step owned

end Kernel
