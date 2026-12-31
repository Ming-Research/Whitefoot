module

public import Whitefoot.DescribeProof.Returns.SuppliedTurn
public import Whitefoot.DescribeProof.Returns.SuppliedEffects
public import Whitefoot.DescribeProof.Others

/-! # Replaying a supplied call across interleavings

Walk backwards from the actual return. A step that did not move the
strand keeps its readable roots even if the strand is waiting. Only
steps changing the strand have to account for edits and for which of
the caller's states are still held.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns.SuppliedInput

open ReadyArrivalsProof

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {b : BodyReturn R src m prior} {env : Env} {start : EntryStart} {sig : EntrySig (R.setting src)}
  {w : Witness R} {permits : HostPermits} {received : start.Formed}

theorem between (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (input : SuppliedInput b env start sig) (controls : Controls R src) :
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
  have walk : ∀ (l : List (Machine SourcePt)) (v : Machine SourcePt) (z : Strand SourcePt),
      (input.next :: b.made :: b.earlier) <:+ (v :: l) →
      (v :: l) <:+ (input.last :: input.later) → v.ended = none → v.strand? b.s = some z →
      Active b z ∧ ∀ r, KeptRoot b.s b.under.holding b.k.act r → StrandLocal.Readable id b.s z.holding r →
      FrameStep.Edits (WritesUnder.Under input.Edited) r input.next.store v.store := by
    intro l
    induction l with
    | nil =>
      intro v z since
      have len := since.length_le
      simp at len
    | cons u l ih =>
      intro v z since before active lookup
      rcases List.suffix_cons_iff.mp since with eq | earlier
      · have first := (List.cons.inj eq).1
        subst v
        obtain ⟨_, _, there, empty, mode, callers, stack⟩ := input.run.began
        obtain rfl := Option.some.inj (there.symm.trans lookup)
        exact ⟨⟨mode, by simp [empty], input.first, callers, stack, input.same, input.run.first⟩,
          fun _ _ _ => .refl⟩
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
      obtain ⟨atStep, past⟩ := ih u st earlier sub earlierLive atSt
      by_cases same : z = st
      · subst z
        have stable := Others.unread_kept atU agreed edge step active atSt
          (lookup.trans atSt.symm) (fun empty => by rw [empty] at top; cases top)
        exact ⟨atStep, fun r kept read => .same (past r kept read) (stable.root r read)⟩
      · obtain ⟨next, edits⟩ := input.advance h free so controls earlier before atSt lookup active same atStep
        refine ⟨next, ?_⟩
        intro r kept read
        obtain ⟨old, changed⟩ := edits r kept read
        exact (past r kept old).trans changed
  have endStrand := b.running
  obtain ⟨_, _, _, finish⟩ := ret.row
  rw [finish, ExitOthers.afterRow_strand?] at endStrand
  intro r kept
  exact (walk _ _ _ input.since (List.suffix_refl _) live endStrand).2 r kept kept.1

/-- Replay one set of edits, fixed before the choice of valuation, from
the vacated caller store to the last row of the supplied activation. -/
theorem kept (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (input : SuppliedInput b env start sig) (controls : Controls R src) :
    CallProof.KeptOutside (KeptRoot b.s b.under.holding b.k.act) input.Edited
      (b.a1.store.emptied (b.control.vacated b.store)) b.atEnd.store :=
  input.through_return h free so (input.between h free so controls)

end Kernel.DescribeProof.Returns.SuppliedInput

namespace Kernel.DescribeProof.Returns

/-- The supplied return at one actual call. The inputs specific to
reading the program are separated from the run and its valuations. -/
theorem supplied_kept {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {env : Env} {start : EntryStart}
    {w : Witness R} {permits : HostPermits} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (b : BodyReturn R src m prior)
    (passes : RowPassesArguments R src env start b.made b.earlier)
    (selects : SelectsReferences R src env start b.made b.earlier)
    (entries : EveryDescribed EntryComparedApart)
    (contexts : SuppliedContexts R src) (modes : CloseModes R src)
    (rows : SuppliedInput.RowsFromSupply R src)
    (slots : WindowSlotsFixed (R.setting src))
    (shapes : ∀ pt, (R.layout src).supplied pt = some b.info.callee →
      ∀ x r, (x, r) ∈ (R.setting src).rowWrites b.info.callee →
        SuppliedRegion ((R.setting src).rowOp b.info.callee) r) :
    b.SuppliedKept := by
  intro inst
  obtain ⟨⟨sig, signed, ⟨input⟩⟩, apart⟩ :=
    supplied_apart h covered free so b passes selects entries contexts modes inst
  have well := (continuation_arguments h covered free so passes b.row b.at_ b.given).2.2.2.1
  exact ⟨⟨⟨sig, signed.signature⟩, apart⟩, input.Edited, fun _ edit => edit.1,
    fun _ edit => edit.2.1, input.kept h free so rows.controls,
    input.listed h signed.entered.formed slots (shapes _ input.run.first) well⟩

/-- Projections of the static declarations (#2169), linked rows (#2301)
and chapter setting used by the return proof. None depends on the
execution prefix, the edit set or a choice of valuation. -/
structure SuppliedWriteReading (R : Reader) (src : SourceProgram) : Prop where
  contexts : SuppliedContexts R src
  modes : CloseModes R src
  rows : SuppliedInput.RowsFromSupply R src
  slots : WindowSlotsFixed (R.setting src)
  regions : ∀ pt name, (R.layout src).supplied pt = some name →
    ∀ x r, (x, r) ∈ (R.setting src).rowWrites name → SuppliedRegion ((R.setting src).rowOp name) r

/-- Apply the argument and reference proofs at the actual caller, and
the separation proof at the successor found by the entry inversion. -/
theorem supplied_kept_at_returns :
    AtBodyReturns (fun {R src m prior} (b : BodyReturn R src m prior) =>
      SuppliedWriteReading R src → b.SuppliedKept) := by
  intro _ _ _ passes apart _ _ covered formed typed others rows ways references
    R w permits src env start received h free m prior so b reading
  have earlier := soFar_before so b.row.before
  exact supplied_kept h covered free so b
    (passes covered formed typed others rows R w permits src env start received h free _ _ earlier)
    (references covered formed ways R w permits src env start received h free _ _ earlier)
    (apart passes covered formed typed others rows ways references)
    reading.contexts reading.modes reading.rows reading.slots
    (fun pt => reading.regions pt b.info.callee)

end Kernel.DescribeProof.Returns
