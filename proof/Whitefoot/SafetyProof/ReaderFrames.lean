import Whitefoot.SafetyProof.SelectedLanding
import Whitefoot.SafetyProof.JointInduction
import Whitefoot.SafetyProof.EdgeFacts

/-! # The incoming frame stage on each choice of actual sources -/

namespace Kernel
open PrefixInduction ReadyArrivalsProof DescribeProof

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed} {ms : Nat → Machine SourcePt} {ss : Nat → StepSource}
  {n i : Nat} {m : Machine SourcePt} {xs : List (Machine SourcePt)}

/-- Launch freedom reads no valuation. Range counts are separate from
the handle counts supplied by the ownership arrivals. -/
structure LandsOn (w : Witness R) (permits : HostPermits) (src : SourceProgram) (env : Env)
    (start : EntryStart) (received : start.Formed) (ms : Nat → Machine SourcePt)
    (ss : Nat → StepSource) (n : Nat) : Prop extends StaticPremises w permits src env start received where
  landed : (w.realized src env start received).InputsOn ms ss n
  launchFree : PlainPoints.LaunchFree (R.started src start received) env (ms n)
  counted : ∀ i, i ≤ n → ∀ p h, (ms i).store.get? p = some h → h.counted

namespace LandsOn

variable (h : LandsOn w permits src env start received ms ss n)
include h

theorem cut (le : i ≤ n) : LandsOn w permits src env start received ms ss i := by
  refine ⟨h.toStaticPremises, h.landed.cut le, ?_, fun _ upto => h.counted _ (Nat.le_trans upto le)⟩
  rintro u ⟨reach, v, s, step, rest⟩
  have path : Reaches (R.started src start received) env (ms i) (ms n) :=
    h.landed.path.run.reaches le (Nat.le_refl _)
  exact h.launchFree u ⟨reach, v, s, step, rest.trans path⟩

theorem suffix (sub : (m :: xs) <:+ ms n :: prior ms n) :
    ∃ i ≤ n, m = ms i ∧ xs = prior ms i ∧ LandsOn w permits src env start received ms ss i := by
  obtain ⟨i,le,rfl,rfl⟩ := SelectedPrefix.suffix sub
  exact ⟨i, le, rfl, rfl, h.cut le⟩

theorem handles (sub : (m :: xs) <:+ ms n :: prior ms n) : HandlesCountedIn m := by
  obtain ⟨_, _, rfl, _, atTurn⟩ := h.suffix sub
  exact (atTurn.landed.arrival (Nat.le_refl _)).counted

theorem source : ∀ s act made earlier g strand store events c,
    CallRow R src (prior ms n) s act made earlier g strand store events c → R.InSource src g.point := by
  intro s act made earlier g strand store events c row
  obtain ⟨i, lt, eq, _⟩ := SelectedPrefix.strictSuffix row.before
  have atRow := h.cut (Nat.le_of_lt lt)
  subst made
  obtain ⟨live, st, found, _, pending, mode, rest⟩ := row.ready
  apply SiteCode.has_of_ran h.contexts.sites _ row.row
  exact plainPoints_running (c := R.started src start received) (sourceJudged h.accepts) h.contexts.sites
    (sitesFollow_of_formed h.contexts.sites) h.rows.texts h.rows.once atRow.launchFree
    (fun a b f t es members cells next run => h.landed.free.launches (ms i) a b f run t es members cells next) (s := s) (st := st)
    ⟨atRow.landed.path.reaches, live, found, pending, mode, rest⟩

theorem stored : ∀ u ∈ ms n :: prior ms n, ∀ p x, u.store.get? p = some x → x.counted := by
  intro u mem
  obtain ⟨_, _, eq⟩ := List.append_of_mem mem
  obtain ⟨i, le, rfl, _, _⟩ := h.suffix ⟨_, eq.symm⟩
  exact h.counted i le

end LandsOn

end Kernel

namespace Kernel.JointInduction
open PrefixInduction ReadyArrivalsProof

variable {C P T : Type} [Code C P] [PointReading P] [DecidableEq T] {Q : Realized C P T}
  {σ : StateSetting} {D : Parts P σ} {m : Machine P} {xs : List (Machine P)}

/-- Only choices on the given list are quantified here. In particular no
row at the last machine is required. -/
def FramesOn (Q : Realized C P T) (m : Machine P) (xs : List (Machine P)) : Prop :=
  ∀ ms ss n, SelectedPrefix Q.code Q.env ms ss n → ms n = m → prior ms n = xs → Q.InputsOn ms ss n

theorem FramesOn.counted (h : FramesOn Q m xs) (ex : Execution Q.code Q.env (m :: xs)) :
    HandlesCountedIn m := by
  obtain ⟨ms, run, last, hist⟩ := indexed ex
  obtain ⟨ss, path⟩ := SelectedPrefix.select run
  have land := h ms ss _ path last hist
  rw [← last]
  exact (land.arrival (Nat.le_refl _)).counted

abbrev CaptureEdge (Q : Realized C P T) (u : Machine P) (src : StepSource) (v : Machine P) :=
  CapturesKeptOn Q.code Q.env Q.tc Q.pr Q.prog Q.nodeOf Q.val u v src

/-- These are the source obligations before adding the answers derived
from the joint measurement and separation stages. -/
structure RowInputs (Q : Realized C P T) (u : Machine P) : Prop where
  rows : RowsRealizeAt Q.code Q.env Q.tc Q.pr Q.prog Q.nodeOf Q.val u
  walks : CreationsWalkAt Q.code Q.env Q.tc Q.prog Q.nodeOf u
  host : HostValuesFitAt Q.code Q.env Q.tc Q.pr Q.prog Q.nodeOf Q.val u
  machine : MachineFacts Q.code Q.env Q.tc Q.pr Q.prog Q.nodeOf u
  keeps : RowsKeepHandlesAt Q u
  exits : ExitsWalkTheirTypeAt Q u
  bare : HostValuesHoldNoHandleAt Q u
  starts : StartsWalkTheirTypeAt Q u

/-- The landing on a longer prefix uses the *same* source function,
including in the return and pending witnesses of the count. -/
structure FrameRules (Q : Realized C P T) : Prop where
  checks : Q.run.Static
  constants : constantsHeld Q.tc Q.prog (Machine.start Q.code).store = true
  entries : ∀ m, Q.run.EntryNodes m

/-- The same source choice is used for each strict predecessor and its
outgoing edge. The destination has no turn obligation. -/
theorem framesFromPast (rules : FrameRules Q) (free : Q.MemberFree)
    (source : ∀ u ys, D.outgoing u ys → Q.TurnInputs u)
    (carries : ∀ u ys src v, Execution Q.code Q.env (u :: ys) → D.outgoing u ys →
      stepAt Q.code Q.env u src = some v → NoneTaken v → CaptureEdge Q u src v)
    (past : Past D Q.code Q.env m) : FramesOn Q m xs := by
  intro ms ss n path last hist
  subst m xs
  refine ⟨path, free, rules.checks, rules.constants, ?_, ?_, fun _ _ => rules.entries _⟩
  · intro i lt
    exact source _ _ (PrefixInduction.Before.along path.run past lt).outgoing
  intro i lt
  exact carries _ _ _ _ (actual (path.cut (Nat.le_of_lt lt)).run)
    (PrefixInduction.Before.along path.run past lt).outgoing (path.taken i lt)
    (free.noneTaken (path.cut (k := i+1) lt).reaches)

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed}

theorem memberFree (h : StaticPremises w permits src env start received)
    (plain : ∀ u, PlainPoints.LaunchFreeAt (R.started src start received) env u) :
    (w.realized src env start received).MemberFree :=
  ⟨fun _ reach => plainPoints (c := R.started src start received) (sourceJudged h.accepts)
    h.contexts.sites (sitesFollow_of_formed h.contexts.sites) h.rows.texts h.rows.once
    reach (fun u _ => plain u),
    fun m s st f run store evs members cells next => plain m s st f store evs members cells next run⟩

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
