module

public import Whitefoot.DescribeProof.ClauseReads.PassedTyped
public import Whitefoot.DescribeProof.CalleeEnds.Source
public import Whitefoot.DescribeProof.ReturnEntry
public import Whitefoot.DescribeProof.EndedStates
public import Whitefoot.DescribeProof.ClauseReads.Begins
public import Whitefoot.DescribeProof.Returns.Selection

/-!
# Identifying the activation that returned (#2189)

The store witness and the result witness each give a return. Both
activations began in the first machine after the same call, at the top
of the same strand. This identifies the parameters' saved bindings
without assuming that the return witnesses themselves are identical.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open EntryRows ClauseReads StateProof

variable {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
  {env : Env} {start : EntryStart} {received : start.Formed}
  {m made n first atEnd : Machine SourcePt} {prior earlier later : List (Machine SourcePt)}
  {s : StrandId} {act : ActId} {g h f : Frame SourcePt} {strand under : Strand SourcePt}
  {store : Store} {events : List RowEvent} {entry resume : SourcePt} {passed : List (String × Held)}
  {dests : List Place} {rs : List Owned} {params : List (RootEntry (R.setting src).toRelSetting)}

theorem body_parameters (pr : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) (covered : StepStaysCovered)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    (ended : CallEnds R src (m :: prior) s made earlier g store events params atEnd (.call entry passed dests resume))
    (sub : (first :: made :: earlier) <:+ prior) (ready : Ready first s f) :
    ParametersAtEntry f.act params := by
  cases ended with
  | inPlace _ _ _ _ _ _ noCall => exact absurd rfl (noCall entry passed dests resume)
  | body _ _ _ _ k values ends atEntry =>
    obtain ⟨y, n, later, below, callers, ret, lt, frames, waits⟩ := ends.returns
    obtain ⟨next, z, since, there, _, same, _⟩ := returned_entry pr free covered so row ret lt frames waits
    have within := since.trans ret.before
    have equal := (List.suffix_of_suffix_length_le within sub (by simp)).eq_of_length (by simp)
    obtain ⟨rfl, _⟩ := List.cons.inj equal
    obtain ⟨_, a, ha, _, _, _, _, stack⟩ := ready
    obtain ⟨_, b, hb, _, _, _, _, stack'⟩ := there
    cases ha.symm.trans hb
    have eq := (List.cons.inj (stack.symm.trans stack')).1
    rw [eq, same]
    exact atEntry

theorem source_entry (pr : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) (covered : StepStaysCovered)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (ret : FrameReturns R src prior s under n later h rs atEnd)
    (sub : (first :: made :: earlier) <:+ (n :: later)) (ready : Ready first s f)
    (same : f.act = h.act) (fresh : ¬ FrameStep.Allocated made f.act)
    {fn : SourceFn} (hf : fn ∈ (R.source src).fns) (point : f.point = entryOf fn) :
    fn.name = h.point.fn ∧ R.InSource src h.point ∧ (R.reading src n later s h).entry = first.store := by
  have last := soFar_before so ret.before
  have name := EndedStates.one_function covered later.length later n (Nat.le_refl _)
    (pr.runsAt free (newest_reached last.execution)) last s h ret.ready first _ f sub ready same
  rw [point, (Formed.entry_point fn).1] at name
  refine ⟨name, ?_, entry_begins (pr.lands free last.execution) last.execution ret.ready
    (earlier := made :: earlier) ⟨sub, ⟨f, ready, same⟩, ?_⟩⟩
  · show ((R.source src).fn? h.point.fn).isSome = true
    rw [← name, Formed.found_fn pr.reads hf]
    rfl
  · intro u before eq
    cases eq
    rw [← same]
    exact .inr fresh

/-- The constants of any reached machine agree with those of the
caller after argument evaluation. This also applies to a delayed join. -/
theorem argument_constants (reads : R.Reads src)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) first)
    (caller : Reaches (R.started src start received) env (Machine.start (R.started src start received)) made)
    {st : State (R.setting src)} {before : List (Act (R.setting src))} {inputs args : SValuation → Prop}
    {a1 : ArrivalAt (R.setting src)} {v : SValuation}
    (taken : ActsTaken (R.setting src) st before (R.reading src made earlier s g) a1 inputs args)
    (hv : args v) : ConstantsKept (R.setting src).toRelSetting first.store a1.store := by
  intro x ty k hk
  obtain ⟨_, present, _⟩ := constant_there (env := env) (received := received) reads hk
  exact ((present first reach).trans (present made caller).symm).trans ((acts_keepConstants taken hv).2.2 x ty k hk)

theorem final_constants (ret : FrameReturns R src prior s under n later h rs atEnd)
    {a1 a2 : ArrivalAt (R.setting src)}
    (ending : ConstantsKept (R.setting src).toRelSetting n.store a1.store) (same : a1.sameBut a2) :
    ConstantsKept (R.setting src).toRelSetting atEnd.store a2.store := by
  obtain ⟨store, events, row, eq⟩ := ret.row
  rw [eq, Machine.afterRow_store]
  intro x ty k hk
  exact (ConstantsKept.execRow_consts under.reach (Code.rowAt (R.code src) h.point h.act) row x).trans
    ((ending x ty k hk).trans (same.2.2.2 x ty k hk))

variable {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
  {st : State (R.setting src)} {inputs args : SValuation → Prop} {a1 a2 : ArrivalAt (R.setting src)}
  {result : RootEntry (R.setting src).toRelSetting}

theorem body_passed (pr : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) (covered : StepStaysCovered)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (passes : RowPassesArguments R src env start made earlier)
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    (at_ : ArgumentsAt R src made earlier s g q before info after st inputs a1 args)
    (given : ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events
      (.call entry passed dests resume) a1 args) :
    EntryRows.PassedTo R src made earlier s g strand store events (.call entry passed dests resume) entry passed st
      before info inputs a1 args ∧
    ArgumentsPassed R src st before info (R.reading src made earlier s g) inputs store entry passed a1 args := by
  obtain ⟨decl, owed, gives, well, folds, cov⟩ := Returns.continuation_arguments pr covered free so passes row at_ given
  have plain := Others.ready_plain (pr.runsAt free (newest_reached (soFar_before so row.before).execution)) row.ready
  have enters : Entering (.call entry passed dests resume) entry passed := .inl ⟨_, _, rfl⟩
  obtain ⟨pt, entered, names, _⟩ := owed_row pr.accepts pr.reads plain at_.state owed row.row enters.passes
  have point : entry = pt := by
    rcases entered with ⟨_, _, eq⟩ | ⟨_, _, _, bad⟩
    · exact (Control.call.inj eq).1
    · cases bad
  subst pt
  exact ⟨⟨row.ready, row.running, row.row, enters, names, at_.state, at_.traced, owed, decl, given, well, folds, cov⟩, gives⟩

theorem body_source (pr : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) (covered : StepStaysCovered)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (returned : ReturnedReferenceValid R src env start m prior)
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    (at_ : ArgumentsAt R src made earlier s g q before info after st inputs a1 args)
    (handed : EntryRows.PassedTo R src made earlier s g strand store events (.call entry passed dests resume) entry passed
      st before info inputs a1 args)
    (gives : ArgumentsPassed R src st before info (R.reading src made earlier s g) inputs store entry passed a1 args)
    (kept : BodyKept R src (m :: prior) s made earlier g store events (.call entry passed dests resume)
      (st.applyAll before) info a1 args a2 params result atEnd h rs)
    (ret : FrameReturns R src prior s under n later h rs atEnd)
    (sub : (first :: made :: earlier) <:+ (n :: later)) (ready : Ready first s f) (point : f.point = entry)
    (same : f.act = h.act) (fresh : ¬ FrameStep.Allocated made f.act) (bound : EntryRows.Bound first store f.act passed)
    (forms : FormsTake R src env start n later) (inPlace : InPlaceCallDescribed R src env start n later)
    (inside : R.InSource src entry) : ResultGiven R src info a1 a2 params result := by
  obtain ⟨fn, entered, source⟩ := handed.source pr.declarations inside
  obtain ⟨sig, entrySig, _⟩ := pr.reads.entry fn source.mem
  obtain ⟨name, inFn, initial⟩ := source_entry pr free covered so ret sub ready same fresh source.mem (point.trans entered)
  obtain ⟨plain, own, ends⟩ := source_end pr free so ret inFn forms inPlace
  have code := acceptedCodeFormed R src pr.accepts pr.reads
  have formed := continuation_formed code at_.into at_.state
  have argForm := owed_formed pr.accepts handed.owed at_.state
  obtain ⟨v, hv, cover⟩ := handed.covers
  have argsAt := kept.given v hv cover
  obtain ⟨actual, other, listed⟩ := handed.arguments hv cover
  have mem := arguments_mem argForm argsAt other listed
  have signed := source_signed pr.accepts pr.reads source.mem entrySig handed.given source.callee
  have old := entry_agrees gives hv cover argForm argsAt (entered.symm ▸ signed.signature) bound
  have atEntry := body_parameters pr free covered so row kept.ended (sub.trans ret.before) ready
  rw [same] at bound atEntry
  have reach := newest_reached (soFar_before so (sub.trans ret.before)).execution
  have constants := argument_constants pr.reads reach (newest_reached (soFar_before so row.before).execution) at_.taken hv
  have lands := pr.lands free so.execution
  refine source_result covered pr.accepts pr.reads pr.laws pr.counted returned ret plain source.mem name entrySig
    at_.into source.callee formed argsAt kept.named kept.returned atEntry mem bound reach initial own ends ?_
    kept.counts constants kept.same.2.2.2 old (fun _ _ _ => kept.history) kept.reads
  exact passed_in_stores lands code so.execution (direct_before lands covered so)
    s act made earlier g strand store events entry passed dests resume row q before after info st a1 inputs args
    params v at_.into (.inl inside) at_.state handed.taken hv cover argsAt h rs atEnd kept.ends

end Kernel.DescribeProof.CalleeEnds
