module

public import Whitefoot.DescribeProof.WaysKept.Callers
public import Whitefoot.DescribeProof.SuppliedEntry

/-!
# The library activation from a particular call or start to its return

The caller fixes the entering row and its immediate successor. Use the
last frame to identify the definition throughout that same interval.
-/

@[expose] public section


namespace Kernel.DescribeProof.EntryRows

open ReadyArrivalsProof

/-- Always start at the entering frame on this execution, including when
checking an individual edit before the return. -/
theorem supplied_from_entry {R : Reader} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed}
    {m n : Machine SourcePt} {s t : StrandId} {x y : Strand SourcePt} {f g : Frame SourcePt}
    {fn : String} {sig : EntrySig (R.setting src)} {ty : (R.setting src).Ty}
    {written : List (R.setting src).Ty} {before later : List (Machine SourcePt)}
    (run : SuppliedRuns (R := R) src env start m s x f m s x f fn sig ty written)
    (ex : Execution (R.started src start received) env (n :: later))
    (sub : (m :: before) <:+ (n :: later))
    (running : RunningFrom (R.code src) env (R.startOf src start) n t y g)
    (same : g.act = f.act) (marked : (R.layout src).supplied g.point = some fn) :
    SuppliedRuns (R := R) src env start m s x f n t y g fn sig ty written := by
  obtain ⟨_, _, found, pending, _, top⟩ := run.began
  obtain ⟨_, _, look, empty, _, stack⟩ := id running
  exact run.later ex sub running ((FrameSlot.ordinary ex sub found pending top look empty stack).mpr same) marked

theorem supplied_return {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    {made next n atEnd : Machine SourcePt} {earlier later prior : List (Machine SourcePt)}
    {caller s : StrandId} {g f k : Frame SourcePt} {strand y under : Strand SourcePt}
    {store : Store} {events : List RowEvent} {c : Control SourcePt} {args : List (String × Held)}
    {st : State (R.setting src)} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {inputs values : SValuation → Prop} {a1 : ArrivalAt (R.setting src)} {rs : List Owned}
    (h : DescribePremises w permits src env start received) (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (n :: later))
    (sub : (next :: made :: earlier) <:+ (n :: later))
    (selects : SelectsReferences R src env start made earlier)
    (apart : EntryComparedApart R src env start next (made :: earlier))
    (bound : Bound next store f.act args)
    (passed : PassedTo R src made earlier caller g strand store events c f.point args st before info inputs a1 values)
    (gives : ArgumentsPassed R src st before info (R.reading src made earlier caller g) inputs store f.point args a1 values)
    (ready : Ready next s f) (found : next.strand? s = some y) (fresh : ¬ FrameStep.Allocated made f.act)
    (outside : ¬ R.InSource src f.point)
    (ret : FrameReturns R src prior s under n later k rs atEnd) (same : k.act = f.act)
    (last : ¬ R.InSource src k.point) :
    ∃ sig ty written, Signed R src f.point info sig ∧
      SuppliedRuns src env start next s y f n s under k info.callee sig ty written ∧
      ∀ x v, (x, v) ∈ args → referentBinding x = none →
        (arrivalRead (R.setting src) (R.history src) referentBinding none s f next).place x =
          some (Place.binding f.act x) ∧ next.store.get? (Place.binding f.act x) = some v := by
  have first := execution_suffix _ next (made :: earlier) ex sub
  obtain ⟨_, _, _, sig, ty, written, _, _, _, signed, lookup, runs⟩ :=
    supplied_entry h free first selects apart bound passed gives ready fresh outside
  obtain rfl := Option.some.inj (found.symm.trans lookup)
  obtain ⟨live, lastStrand, here, _, pending, mode, rest, frames⟩ := ret.ready
  have eq := Option.some.inj (ret.running.symm.trans here)
  subst lastStrand
  have running : RunningFrom (R.code src) env (R.startOf src start) n s under k :=
    ⟨reaches_started.1 (newest_reached ex), live, ret.running, pending, mode, rest, frames⟩
  obtain ⟨_, marked, _, kept⟩ := library_frame h free ex (List.mem_of_find?_eq_some ret.running)
    (f := k) (by rw [frames]; exact List.mem_cons_self) last
  obtain ⟨_, points⟩ := kept next (made :: earlier) sub
  obtain ⟨_, _, startFound, _, _, _, _, stack⟩ := id ready
  have entry := (points _ (List.mem_of_find?_eq_some startFound) f (by rw [stack]; exact List.mem_cons_self)
    same.symm).2 ⟨_, runs.entry⟩
  have named := Option.some.inj (entry.symm.trans runs.first)
  rw [named] at marked
  exact ⟨sig, ty, written, signed, supplied_from_entry runs ex sub running same marked,
    fun _ _ mem plain => bound.argument (f := f) _ _ s (Others.read_ready (h.lands free first) ready) mem plain⟩

end Kernel.DescribeProof.EntryRows
