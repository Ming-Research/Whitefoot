module

public import Whitefoot.SafetyProof.JointInduction
public import Whitefoot.SafetyProof.LaunchOrder
public import Whitefoot.ConcurrencyProof.PlainPoints

/-! # The race step for a Reader history without launches -/

@[expose] public section


namespace Kernel.JointInduction
open PrefixInduction ReadyArrivalsProof

variable {c : Started SiteCode} {env : Env} {Q T : Type} [DecidableEq T]
  {J : Judges Q} {r : LaunchReading SourcePt Q T} {m u : Machine SourcePt}

/-- A strict predecessor has a next step. This matters because `LaunchingAt`
by itself does not exclude a machine that has already ended. -/
theorem launchesBefore (past : Before c env (PlainPoints.LaunchFreeAt c env) m) :
    Before c env (AtLaunch c env J r) m := by
  intro a b source reach step rest f launch
  obtain ⟨st, members, cells, next, found, pending, mode, frames, store, events, row⟩ := launch.site
  exact (past a b source reach step rest st.id st f store events members cells next
    ⟨reach, running_of_stepAt step, found, pending, mode, frames⟩ row).elim

/-- Project the count, order and launch evidence at every strict
predecessor. The path to the endpoint transports only `NoneTaken`. -/
theorem readerPrior {σ : StateSetting} {D : Parts SourcePt σ}
    (plain : ∀ a ys, Execution c env (a :: ys) → D.outgoing a ys → PlainPoints.LaunchFreeAt c env a)
    (none : NoneTaken m) (past : Past D c env m) : Before c env (Prior c env J r) m := by
  have launches : Before c env (AtLaunch c env J r) m :=
    launchesBefore (past.project fun a ys h prior => plain a ys h prior.outgoing)
  intro a b src reach edge rest
  obtain ⟨ys, run⟩ := execution_of_reaches reach
  have old := past a b src reach edge rest ys run
  exact ⟨fun x mem => none x (members_of_reaches reach (.step a b m src edge rest) mem),
    old.counted, ⟨old.free, old.order⟩, launches a b src reach edge rest⟩

/-- Read the predecessor's race result on the exact supplied history.
The destination needs no row, query answer or handle count for this stage. -/
theorem readerRace {σ : StateSetting} {D : Parts SourcePt σ}
    (sites : SiteInputs c env J r)
    (plain : ∀ a ys, Execution c env (a :: ys) → D.outgoing a ys → PlainPoints.LaunchFreeAt c env a)
    {source : StepSource} {xs : List (Machine SourcePt)}
    (ex : Execution c env (m :: u :: xs)) (edge : stepAt c env u source = some m)
    (none : NoneTaken m) (past : Past D c env m) :
    RaceInputs c env J (viewsAt c r.views m) (denotesAt c env (launchDenotes r) m) m := by
  obtain ⟨_, run⟩ : (∃ s, stepAt c env u s = some m) ∧ Execution c env (u :: xs) := id ex
  have reach := execution_reaches run _ u (fromStart_last u xs)
  have old := past u m source reach edge (.refl _) xs run
  have before : Before c env (Prior c env J r) m := readerPrior plain none past
  exact raceInputsAtEdge sites.choice sites.formed sites.views sites.names sites.plain reach edge
    before (sites.cells u m source reach old.free edge)
    (sites.waits u m source reach old.free edge fun _ _ _ a b d => (before _ _ _ a b d).counted)
    (sites.places u m source reach old.free edge)

#print axioms readerRace

end Kernel.JointInduction
