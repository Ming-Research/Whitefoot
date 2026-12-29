import Whitefoot.DescribeProof.Returns.SuppliedEdits
import Whitefoot.DescribeProof.Others

/-! # Replaying a supplied call across interleavings

Walk backwards from the actual return. A step that did not move the
strand keeps its readable roots even if the strand is waiting. Only
steps changing the strand have to account for edits and for which of
the caller's states are still held.
-/

namespace Kernel.DescribeProof.Returns.SuppliedInput

open ReadyArrivalsProof

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {b : BodyReturn R src m prior} {env : Env} {start : EntryStart} {sig : EntrySig (R.setting src)}
  {w : Witness R} {permits : HostPermits} {received : start.Formed}

/-- Local obligation on a turn of the strand. The activation may be
waiting. Only a root readable at the return needs to be followed. -/
def Moved (input : SuppliedInput b env start sig) : Prop :=
  ∀ (u v : Machine SourcePt) (l : List (Machine SourcePt)) (y z : Strand SourcePt) (r : Root),
    (input.next :: b.made :: b.earlier) <:+ (u :: l) →
    (v :: u :: l) <:+ (input.last :: input.later) →
    u.strand? b.s = some y → v.strand? b.s = some z → z ≠ y →
    KeptRoot b.s b.under.holding b.k.act r → StrandLocal.Readable b.s z.holding r →
    StrandLocal.Readable b.s y.holding r ∧ FrameStep.Edits (WritesUnder.Under input.Edited) r u.store v.store

theorem between (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (input : SuppliedInput b env start sig) (moves : input.Moved) :
    CallProof.KeptOutside (KeptRoot b.s b.under.holding b.k.act) input.Edited
      input.next.store input.last.store := by
  have ret := input.returns
  have reach := newest_reached (soFar_before so ret.before).execution
  obtain ⟨owned, _⟩ := (h.runsAt free reach).owned
  obtain ⟨live, y, found, _, _, _, rest, frames⟩ := ret.ready
  obtain rfl := Option.some.inj (ret.running.symm.trans found)
  have idK : b.k.act.1 = b.s :=
    (ExitHistory.frame_ids owned live (List.mem_of_find?_eq_some ret.running) b.k
      (by rw [frames]; exact List.mem_cons_self)).trans (ExitOthers.strand_id ret.running)
  intro r kept
  have walk : ∀ (l : List (Machine SourcePt)) (v : Machine SourcePt) (z : Strand SourcePt),
      (input.next :: b.made :: b.earlier) <:+ (v :: l) →
      (v :: l) <:+ (input.last :: input.later) → v.ended = none → v.strand? b.s = some z →
      StrandLocal.Readable b.s z.holding r →
      FrameStep.Edits (WritesUnder.Under input.Edited) r input.next.store v.store := by
    intro l
    induction l with
    | nil =>
      intro v z since
      have len := since.length_le
      simp at len
    | cons u l ih =>
      intro v z since before active lookup read
      rcases List.suffix_cons_iff.mp since with eq | earlier
      · rw [← (List.cons.inj eq).1]
        exact .refl
      have ex := (soFar_before so (before.trans ret.before)).execution
      have landed := (h.lands free ex).landed
      obtain ⟨⟨source, step⟩, prev⟩ :
          (∃ source, stepAt (R.started src start received) env u source = some v) ∧
          Execution (R.started src start received) env (u :: l) := ex
      have earlierLive := running_of_stepAt step
      have sub := (List.suffix_cons v (u :: l)).trans before
      obtain ⟨st, mem, f, top, act⟩ := input.survives u l earlier sub
      have path := newest_reached prev
      obtain ⟨_, atU, agreed, edge⟩ := landed.back path step
      have idSt : st.id = b.s := (ExitHistory.frame_ids atU earlierLive mem f top).symm.trans
        ((congrArg Prod.fst (act.trans input.same)).trans idK)
      have atSt := strand?_of_nodup (strandIds_nodup path) mem
      rw [idSt] at atSt
      by_cases same : z = st
      · subst z
        have stable := Others.unread_kept atU agreed edge step active atSt
          (lookup.trans atSt.symm) (fun empty => by rw [empty] at top; cases top)
        exact .same (ih u st earlier sub earlierLive atSt read) (stable.root r read)
      · obtain ⟨old, edits⟩ := moves u v l st z r earlier before atSt lookup same kept read
        exact (ih u st earlier sub earlierLive atSt old).trans edits
  have endStrand := b.running
  obtain ⟨_, _, _, finish⟩ := ret.row
  rw [finish, ExitOthers.afterRow_strand?] at endStrand
  exact walk _ _ _ input.since (List.suffix_refl _) live endStrand kept.1

end Kernel.DescribeProof.Returns.SuppliedInput
