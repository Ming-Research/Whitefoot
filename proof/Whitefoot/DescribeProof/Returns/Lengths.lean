import Whitefoot.DescribeProof.Returns.NumberTables
import Whitefoot.DescribeProof.Returns.Ancestors
import Whitefoot.DescribeProof.Returns.Reads
import Whitefoot.DescribeProof.Returns.Selection
import Whitefoot.DescribeProof.Returns.Written
import Whitefoot.DescribeProof.Returns.WrittenArguments
import Whitefoot.DescribeProof.WaysKept.SelectedLength

/-! # Paths read at the return of a body call

A restoration can describe the edits by any set. Use the writes listed
for this valuation to compare with the machine at a vacated destination.
-/

namespace Kernel.DescribeProof.Returns

open StateProof.CallWrites

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {b : BodyReturn R src m prior} {D : Place → Prop} {a2 : ArrivalAt (R.setting src)}
  {v : SValuation}

/-- Each listed write lies below an actual argument. Keep the type of
that argument even when a different parameter reads the reference. -/
theorem listed_argument {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart}
    {received : start.Formed} (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (passes : RowPassesArguments R src env start b.made b.earlier)
    (hv : b.args v) (cov : CoversUnder (R.setting src) b.state b.a1 v)
    {x : String} {d : Place} (mem : (x, d) ∈ callPlaces (R.setting src) b.state b.info v b.a1.store) :
    ∃ name c t ts, (name, c) ∈ b.passed ∧ c.targets = some ts ∧
      CallWrites.FitsAcross (R.cells src) b.store b.atEnd.store b.dests t c ts ∧
      ∃ p ∈ ts, p.covers d = true := by
  letI := R.bodyTypes src
  obtain ⟨_, _, _, well, _⟩ := continuation_arguments h covered free so passes b.row b.at_ b.given
  have formed := ClauseReads.continuation_formed (acceptedCodeFormed R src h.accepts h.reads) b.at_.into b.at_.state
  obtain ⟨params, args, passed⟩ := b.given.2.2.2.2.2 v hv cov
  obtain ⟨a, ha, target, _, _, among⟩ := mem_callPlaces.mp mem
  cases hp : rowPlaces (R.setting src) b.state v b.a1.store a.1 target a.2 with
  | none => rw [hp] at among; cases among
  | some ps =>
    rw [hp] at among
    obtain ⟨c, _, _, _, _, hc, _, _, _, _, places, _⟩ := rowPlaces_spec hp
    unfold RowRegion.places at places
    dsimp only at places
    obtain ⟨_, _, mapped⟩ := Option.bind_eq_some_iff.mp places
    obtain ⟨_, _, physical⟩ := StateProof.Extend.mapM_mem _ mapped d among
    obtain ⟨p, inHeld, over⟩ := StateProof.FollowsProof.physical_held physical
    obtain ⟨⟨name, region⟩, writes, _, e, he, eq, _, ty, _, _, refers, tp, held⟩ :=
      write_argument formed args ha
    have canon := StateProof.Growing.canon_of_has well (StateProof.has_of_tyOf tp)
    change contentIn (evalAll (R.setting src) v b.state) (b.state.canon a.1) = some c at hc
    unfold BodyReturn.state at hc
    rw [canon, held] at hc
    cases hc
    change e.name = name at eq
    subst name
    have param : (e.name, e.ty) ∈ b.info.ctx.params := args.1 ▸ List.mem_map_of_mem he
    obtain ⟨_, t, ts, _, targets, fit, _⟩ := written_passed h (acceptedCodeFormed R src h.accepts h.reads)
      free so.execution (ClauseReads.direct_before (h.lands free so.execution) covered so)
      b.row b.at_.into b.at_.state b.ends writes param refers (passed e he)
    have same : heldPlaces e.held = ts := by
      cases val : e.held <;> rw [val] at targets <;> cases targets <;> rfl
    exact ⟨_, _, _, _, passed e he, targets, fit, p, same ▸ inHeld, over⟩

/-- A strict ancestor of a listed write keeps its head. At a place
apart from the entire list the caller retains the whole value. -/
theorem BodyReturn.head_outside (restored : b.Restores D a2) (hv : b.args v)
    (cov : CoversUnder (R.setting src) b.state b.a1 v) (d : Place)
    (free : ∀ q, Listed (callPlaces (R.setting src) b.state b.info v b.a1.store) q → q.covers d = false) :
    RowKept.SameHead (b.a1.store.get? d) (a2.store.get? d) := by
  have taken := restored.taken v hv cov
  by_cases hit : ∃ q, Listed (callPlaces (R.setting src) b.state b.info v b.a1.store) q ∧ d.covers q = true
  · obtain ⟨q, ⟨x, hx⟩, over⟩ := hit
    have ne : d ≠ q := by
      rintro rfl
      exact Bool.false_ne_true ((free d ⟨x, hx⟩).symm.trans over)
    rcases ancestors_agg (taken.around (x, q) hx) over ne (fun y hy => free y ⟨x, hy⟩) with
      ⟨_, _, _, _, left, right, len⟩ | ⟨_, _, left, right, numbers⟩
    · rw [StateProof.ownedAt_get left, StateProof.ownedAt_get right]
      exact .agg len
    · rw [StateProof.ownedAt_get left, StateProof.ownedAt_get right]
      exact .keyed numbers
  · rw [taken.outside d]
    · exact .same _
    rintro ⟨x,q⟩ hx overlap
    rcases Bool.or_eq_true_iff.mp overlap with above | below
    · exact Bool.false_ne_true ((free q ⟨x, hx⟩).symm.trans above)
    · exact hit ⟨q, ⟨x, hx⟩, below⟩

/-- Only a covering listed write needs the machine comparison. This
also protects the base and key sets of a range with no elements. -/
theorem restored_heads {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart}
    {received : start.Formed} (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (passes : RowPassesArguments R src env start b.made b.earlier)
    (restored : b.Restores D a2) (hv : b.args v)
    (cov : CoversUnder (R.setting src) b.state b.a1 v)
    {e : RootEntry (R.setting src).toRelSetting} (he : e ∈ b.params) (read : b.info.readsThrough e.name) :
    WaysKept.HeadsKept b.a1.store a2.store e.held ∧
    refValid b.atEnd.trace (.binding b.k.act (entryName e.name)) = true ∧
    ∃ i, lastBind b.atEnd.trace (.binding b.k.act (entryName e.name)) =
      some (i, heldPlaces e.held, e.held.support) := by
  obtain ⟨roots, _, machine, valid, bound⟩ := read_places h (acceptedCodeFormed R src h.accepts h.reads)
    free so.execution (ClauseReads.direct_before (h.lands free so.execution) covered so)
    b.row b.at_.into b.at_.state b.ends b.running e he read
  refine ⟨heads_after (BodyReturn.head_outside restored hv cov) ?_ ?_
    (restored.kept b.under b.running) roots machine, valid, bound⟩
  · rintro d ⟨x, hx⟩ y hy
    obtain ⟨_, _, _, _, _, _, fit, p, hp, over⟩ := listed_argument h covered free so passes hv cov hx
    change y ∈ b.dests.filter (fun z => (b.store.get? z).isNone) at hy
    obtain ⟨dest, empty⟩ := List.mem_filter.mp hy
    exact ov_apart_of_covers (fit.taken y dest (Option.isNone_iff_eq_none.mp empty) p hp)
      (ov_covers_refl y) over
  · intro d off
    refine b.given.2.2.2.2.1.1 d ?_
    intro x hx gone
    exact off x (List.mem_filter.mpr ⟨hx, by rw [gone]; rfl⟩)

end Kernel.DescribeProof.Returns
