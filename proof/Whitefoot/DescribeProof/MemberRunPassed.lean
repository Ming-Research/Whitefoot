import Whitefoot.DescribeProof.MemberRunPhysical
import Whitefoot.OwnProofs.BegunFrames

/-!
# The actual call behind a fresh reference slot

A new slot cannot have an earlier binding event. Recover the named
argument of the control, ruling out a start, and compare the physical
target with the new activation using the stack order.
-/

namespace Kernel.DescribeProof.MemberStacks

open FrameSteps

variable {Ty : Type} [DecidableEq Ty] {Q : SeqRun (Started SiteCode) SourcePt Ty}
  {m u : Machine SourcePt} {src : StepSource} {b a : ActId} {x n : String}

def CallArgument (Q : SeqRun (Started SiteCode) SourcePt Ty) (m : Machine SourcePt)
    (src : StepSource) (b : ActId) (x : String) (ts : List Place) (support : RefSupport) : Prop :=
  ∃ s st f store es ctl args v, src = .strand s ∧ Q.Running m s st f ∧
    Q.result m st f = .ok store es ctl ∧ b = (f.origin, (m.counts f.origin).acts) ∧
    ((∃ entry dests next, ctl = .call entry args dests next) ∨
     (∃ entry rel, ctl = .tail entry args rel)) ∧
    (x, v) ∈ args ∧ v.targets = some ts ∧ v.support = support

theorem freshArgument {v : Held} {ts : List Place}
    (reach : Q.Reached m) (edge : Q.Edge m src u) (step : stepAt Q.code Q.env m src = some u)
    (fresh : ¬ FrameStep.Allocated m b) (get : u.store.root? (.binding b x) = some v)
    (targets : v.targets = some ts) : CallArgument Q m src b x ts v.support := by
  obtain ⟨i, _, last, _⟩ := ExitHistory.recordedAt edge.arrived _ _ _ get targets
  have before := unrecorded reach b fresh
  by_cases strand : ∃ s, src = .strand s
  · obtain ⟨s, rfl⟩ := strand
    obtain ⟨z, eff, raw⟩ := stepBy_next step
    obtain rfl := ReplaySteps.commitOf step raw
    rcases step_quiet_running reach raw b with quiet |
        ⟨_, st, f, store, es, ctl, args, run, res, passes, passed⟩ | ⟨old, _⟩
    · have absent := (quiet x).trans (before x)
      rw [show lastBind z.trace (.binding b x) = _ from last] at absent
      cases absent
    · obtain ⟨w, mem, refs, support⟩ := passed before x i ts v.support last
      rcases passes with ⟨e, ds, next, ctlEq, eq⟩ | ⟨_, _, _, _, rfl, _⟩ | ⟨e, rel, ctlEq, eq⟩
      · exact ⟨s, st, f, store, es, ctl, args, w, rfl, run, res, eq,
          .inl ⟨e, ds, next, ctlEq⟩, mem, refs, support⟩
      · have outside := BegunFrames.row_arguments reach run res
        have no : w.targets = none := outside _ mem
        rw [no] at refs
        cases refs
      exact ⟨s, st, f, store, es, ctl, args, w, rfl, run, res, eq,
        .inr ⟨e, rel, ctlEq⟩, mem, refs, support⟩
    exact (fresh old).elim
  have silent := other_binds reach step fun s eq => strand ⟨s, eq⟩
  have absent := (silent (.binding b x)).trans (before x)
  rw [last] at absent
  cases absent

theorem freshSelection {p : Place}
    (reach : Q.Reached m) (edge : Q.Edge m src u) (step : stepAt Q.code Q.env m src = some u)
    (live : u.ended = none) (fresh : ¬ FrameStep.Allocated m b)
    (points : Parameters.PointsTo u.store b x p) (root : p.root = .binding a n) :
    Q.order.rank a < Q.order.rank b ∧
      ∃ ts support, CallArgument Q m src b x ts support ∧ (p ∈ ts ∨ p ∈ support.places) := by
  obtain ⟨v, ts, get, targets, selected⟩ := points
  have mem := Parameters.points_place selected
  refine ⟨?_, ts, v.support, freshArgument reach edge step fresh get targets, mem⟩
  have outside := BegunFrames.begun_outside reach.bare edge.arrived step live fresh get targets
  have allowed := StackOrder.targetsAt edge.arrived get targets
  have both : outsideAct b p = true ∧ ExitFacts.accessible Q.order b p.root := by
    rcases mem with h | h
    · exact ⟨List.all_eq_true.mp outside.1 p h, allowed.1 p h⟩
    exact ⟨List.all_eq_true.mp outside.2 p h, allowed.2 p h⟩
  rw [outsideAct, root] at both
  have ne : a ≠ b := bne_iff_ne.mp both.1
  exact both.2.2.resolve_left ne

#print axioms freshArgument
#print axioms freshSelection

end Kernel.DescribeProof.MemberStacks
