import Whitefoot.SafetyProof.SelectedLanding
import Whitefoot.SafetyProof.JointInduction
import Whitefoot.SafetyProof.EdgeFacts

/-! # The incoming frame stage on each choice of actual sources -/

namespace Kernel.JointInduction
open PrefixInduction ReadyArrivalsProof

variable {C P T : Type} [Code C P] [DecidableEq T] {Q : Realized C P T}
  {σ : StateSetting} {D : Parts P σ} {m : Machine P} {xs : List (Machine P)}

/-- Only choices on the given list are quantified here. In particular no
row at the last machine is required. -/
def FramesOn (Q : Realized C P T) (m : Machine P) (xs : List (Machine P)) : Prop :=
  ∀ ms ss n, SelectedPrefix Q.code Q.env ms ss n → ms n = m → prior ms n = xs → Q.LandedOn ms ss n

theorem FramesOn.counted (h : FramesOn Q m xs) (ex : Execution Q.code Q.env (m :: xs)) :
    HandlesCountedIn m := by
  obtain ⟨ms, run, last, hist⟩ := indexed ex
  obtain ⟨ss, path⟩ := SelectedPrefix.select run
  have land := h ms ss _ path last hist
  rw [← last]
  exact Realized.BalanceOn.counted (land.arrivals _ (Nat.le_refl _)).balance

/-- Inputs to the non-termination step of #2281. The destination's
liveness is available before its frame and count proofs. -/
structure FrameStep (Q : Realized C P T) (ms : Nat → Machine P) (ss : Nat → StepSource) (i : Nat) : Prop where
  before : Q.LandedOn ms ss i
  row : Q.RealizesAt (ms i)
  facts : Q.SourceFacts (ms i)
  taken : stepAt Q.code Q.env (ms i) (ss i) = some (ms (i + 1))
  carries : Q.Carries (ms i) (ss i) (ms (i + 1))
  entry : Q.EntryNodes (ms (i + 1))
  live : (ms (i + 1)).statementsLive
  ordinary : ss i ≠ .terminate

/-- The construct table supplies the row and exit walks. Host results
owe their handle restriction independently. Starts supply the walks of
the children whose results will later be joined. These are the local
inputs of CountSteps.SourceEvidence, without its all-path reachability. -/
structure CountSource (Q : Realized C P T) (u : Machine P) : Prop where
  keeps : RowsKeepHandlesAt Q u
  exits : ExitsWalkTheirTypeAt Q u
  bare : HostValuesHoldNoHandleAt Q u
  starts : StartsWalkTheirTypeAt Q u

/-- The landing on a longer prefix uses the *same* source function,
including in the return and pending witnesses of the count. -/
structure FrameRules (Q : Realized C P T) : Prop where
  checks : Q.Static
  constants : constantsHeld Q.tc Q.prog (Machine.start Q.code).store = true
  entries : ∀ m, Q.EntryNodes m
  agree : ∀ ms ss i, FrameStep Q ms ss i → Q.AllAgree (ms (i + 1))
  share : ∀ ms ss i, FrameStep Q ms ss i → Q.AllShare (ms (i + 1))
  fits : ∀ ms ss i, FrameStep Q ms ss i → Q.OpenFit (ms (i + 1)) ∧ Q.CallerFit (ms (i + 1))
  count : ∀ ms ss i, FrameStep Q ms ss i →
    (∀ j, j ≤ i → CountSource Q (ms j)) → Q.BalanceOn ms ss (i + 1)

theorem FrameRules.extend (rules : FrameRules Q) {ms : Nat → Machine P} {ss : Nat → StepSource} {i : Nat}
    (sources : ∀ j, j ≤ i → CountSource Q (ms j))
    (old : Q.LandedOn ms ss i) (row : Q.RealizesAt (ms i)) (facts : Q.SourceFacts (ms i))
    (edge : Q.Carries (ms i) (ss i) (ms (i + 1)))
    (taken : stepAt Q.code Q.env (ms i) (ss i) = some (ms (i + 1))) :
    Q.LandedOn ms ss (i + 1) := by
  refine ⟨old.arrived.extend row edge taken, ?_, ?_, fun j _ => rules.entries (ms j)⟩
  · intro j lt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with earlier | rfl
    · exact old.facts j earlier
    · exact facts
  intro j le
  rcases Nat.lt_or_eq_of_le le with earlier | rfl
  · exact old.arrivals j (Nat.le_of_lt_succ earlier)
  have here := old.arrivals i (Nat.le_refl _)
  have entry : Q.EntryNodes (ms (i + 1)) := rules.entries (ms (i + 1))
  by_cases host : ss i = .terminate
  · exact here.terminate rules.checks row facts edge entry taken host
  obtain ⟨inv, live⟩ := here.nextLive taken
  have step : FrameStep Q ms ss i := ⟨old, row, facts, taken, edge, entry, live, host⟩
  exact ⟨inv, live, .step here.agreed row facts taken edge entry live
    (rules.agree _ _ _ step) (rules.share _ _ _ step) (rules.fits _ _ _ step), rules.count _ _ _ step sources⟩

/-- The edge reads the source row and its answers only from a strict
predecessor, with that row's actual history. -/
theorem framesFromPast (rules : FrameRules Q)
    (frames : ∀ u ys, D.frames u ys → FramesOn Q u ys)
    (source : ∀ u ys, D.outgoing u ys → Q.RealizesAt u ∧ Q.SourceFacts u)
    (counts : ∀ u ys, Execution Q.code Q.env (u :: ys) → D.outgoing u ys → CountSource Q u)
    (carries : ∀ u ys src v, Execution Q.code Q.env (u :: ys) → D.outgoing u ys →
      stepAt Q.code Q.env u src = some v → NoneTaken v → Q.Carries u src v)
    (none : NoneTaken m) (past : Past D Q.code Q.env m) : FramesOn Q m xs := by
  intro ms ss n path last hist
  subst m xs
  cases n with
  | zero =>
    exact Realized.LandedOn.initial ⟨path, rules.checks, rules.constants,
      fun _ lt => (Nat.not_lt_zero _ lt).elim, fun _ lt => (Nat.not_lt_zero _ lt).elim⟩ (rules.entries _)
  | succ i =>
    have shorter := path.cut (Nat.le_succ i)
    have taken := path.taken i (Nat.lt_succ_self i)
    have run := actual shorter.run
    have prev := past _ _ _ shorter.reaches taken (.refl _) _ run
    have land := frames _ _ prev.frames ms ss i shorter rfl rfl
    obtain ⟨row, facts⟩ := source _ _ prev.outgoing
    have sources : ∀ j, j ≤ i → CountSource Q (ms j) := by
      intro j le
      exact counts _ _ (actual (shorter.cut le).run)
        (PrefixInduction.Before.along path.run past (Nat.lt_succ_of_le le)).outgoing
    exact rules.extend sources land row facts (carries _ _ _ _ run prev.outgoing taken none) taken

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed}

/-- Range sizes in the store are distinct from the count of handles. -/
theorem readerLanding (h : StaticPremises w permits src env start received)
    (plain : ∀ u, PlainPoints.LaunchFreeAt (R.started src start received) env u)
    (ranges : RangesCounted (R.started src start received) env)
    {ms : Nat → Machine SourcePt} {ss : Nat → StepSource} {n : Nat}
    (path : SelectedPrefix (R.started src start received) env ms ss n)
    (frames : FramesOn (w.realized src env start received) (ms n) (prior ms n)) :
    LandsOn w permits src env start received ms ss n :=
  ⟨h, frames ms ss n path rfl rfl, fun u _ => plain u,
    fun _ le => ranges _ (path.cut le).reaches⟩

#print axioms framesFromPast
#print axioms readerLanding

end Kernel.JointInduction
