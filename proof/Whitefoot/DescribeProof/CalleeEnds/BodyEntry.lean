module

public import Whitefoot.DescribeProof.ClauseReads.PassedTyped
public import Whitefoot.DescribeProof.CalleeEnds.Source
public import Whitefoot.DescribeProof.ReturnEntry
public import Whitefoot.DescribeProof.EndedStates
public import Whitefoot.DescribeProof.ClauseReads.Begins
public import Whitefoot.DescribeProof.Returns.Selection
public import Whitefoot.DescribeProof.Returns.Turns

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

/-- The parameters a call's result is read with are the bindings of the
activation the call began, also where a later one returned. -/
theorem body_parameters
    (ended : CallEnds R src (m :: prior) s made earlier g store events params atEnd (.call entry passed dests resume))
    (began : f.act = (g.origin, (made.counts g.origin).acts)) : ParametersAtEntry f.act params := by
  rw [began]
  cases ended with
  | inPlace _ _ _ _ _ _ noCall => exact absurd rfl (noCall entry passed dests resume)
  | body _ _ _ _ _ _ _ atEntry => exact atEntry

/-- The history a call's contract is read in, at the machine the callee began in. -/
theorem body_history {k : Frame SourcePt} (sub : (first :: made :: earlier) <:+ prior) :
    bodyHistory R src (m :: prior) made earlier g k atEnd =
      R.history src (contractHistory (g.origin, (made.counts g.origin).acts) k.act first.trace atEnd.trace) := by
  have full := sub.trans (List.suffix_cons m prior)
  have len : earlier.length + 1 ≤ prior.length := Nat.le_of_succ_le_succ full.length_le
  have found : (fromStart (m :: prior))[earlier.length + 1]? = some first :=
    (Returns.turn_get m prior len).trans (congrArg some (Returns.turn_eq full))
  simp only [bodyHistory, found, Option.getD_some]

/-- An activation keeps the function it began in and the store it began with up
to a later row of its own, the one that returns or the one that transfers. -/
theorem source_entry (pr : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) (covered : StepStaysCovered)
    (last : DescribedSoFar (R := R) src env start received n later) (ready' : Ready n s h)
    (sub : (first :: earlier) <:+ (n :: later)) (ready : Ready first s f)
    (same : f.act = h.act)
    (unready : ∀ u l, (u :: l) <:+ earlier → ∀ x : Frame SourcePt, Ready u s x → x.act ≠ f.act)
    {fn : SourceFn} (hf : fn ∈ (R.source src).fns) (point : f.point = entryOf fn) :
    fn.name = h.point.fn ∧ R.InSource src h.point ∧ (R.reading src n later s h).entry = first.store := by
  have name := EndedStates.one_function covered later.length later n (Nat.le_refl _)
    (pr.runsAt free (newest_reached last.execution)) last s h ready' first _ f sub ready same
  rw [point, (Formed.entry_point fn).1] at name
  refine ⟨name, ?_, entry_begins (pr.lands free last.execution) last.execution ready'
    (earlier := earlier) ⟨sub, ⟨f, ready, same⟩, ?_⟩⟩
  · show ((R.source src).fn? h.point.fn).isSome = true
    rw [← name, Formed.found_fn pr.reads hf]
    rfl
  · intro u l before x there eq
    exact unready u l before x there (eq.trans same.symm)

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
    rcases entered with ⟨_, _, eq⟩ | ⟨_, _, _, bad⟩ | ⟨_, bad⟩
    · exact (Control.call.inj eq).1
    · cases bad
    · cases bad
  subst pt
  exact ⟨⟨row.ready, row.running, row.row, enters, names, at_.state, at_.traced, owed, decl, given, well, folds, cov⟩, gives⟩

/-- A source callee's guarantee, given the logical end of the activation the call
began (`LogicalEnd`). The clauses are read in that activation's contract view. -/
theorem body_source (pr : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) (covered : StepStaysCovered)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    (at_ : ArgumentsAt R src made earlier s g q before info after st inputs a1 args)
    (handed : EntryRows.PassedTo R src made earlier s g strand store events (.call entry passed dests resume) entry passed
      st before info inputs a1 args)
    (gives : ArgumentsPassed R src st before info (R.reading src made earlier s g) inputs store entry passed a1 args)
    (kept : BodyKept R src (m :: prior) s made earlier g store events (.call entry passed dests resume)
      (st.applyAll before) info a1 args a2 params result atEnd h rs)
    (sub : (first :: made :: earlier) <:+ prior)
    (bound : EntryRows.Bound first store (g.origin, (made.counts g.origin).acts) passed)
    {fn : SourceFn} (source : fn ∈ (R.source src).fns) (point : entry = entryOf fn) (callee : info.callee = fn.name)
    {k : Frame SourcePt} (own : k.readAct = (g.origin, (made.counts g.origin).acts))
    (initial : (R.reading src n later s k).entry = first.store)
    (end_ : LogicalEnd R src (g.origin, (made.counts g.origin).acts) fn.name (R.reading src n later s k) rs
      atEnd.store (bodyHistory R src (m :: prior) made earlier g h atEnd)) :
    ResultGiven R src info a1 { a2 with history := bodyHistory R src (m :: prior) made earlier g h atEnd }
      params result := by
  obtain ⟨sig, entrySig, _⟩ := pr.reads.entry fn source
  have code := acceptedCodeFormed R src pr.accepts pr.reads
  have formed := continuation_formed code at_.into at_.state
  have argForm := owed_formed pr.accepts handed.owed at_.state
  obtain ⟨v, hv, cover⟩ := handed.covers
  have argsAt := kept.given v hv cover
  obtain ⟨actual, other, listed⟩ := handed.arguments hv cover
  have mem := arguments_mem argForm argsAt other listed
  have signed := source_signed pr.accepts pr.reads source entrySig handed.given callee
  have old := entry_agrees gives hv cover argForm argsAt (point.symm ▸ signed.signature) bound
  have atEntry := body_parameters (f := { g with act := (g.origin, (made.counts g.origin).acts) }) kept.ended rfl
  have reach := newest_reached (soFar_before so sub).execution
  have constants := argument_constants pr.reads reach (newest_reached (soFar_before so row.before).execution) at_.taken hv
  have lands := pr.lands free so.execution
  have inside : R.InSource src entry := by
    rw [point]
    show ((R.source src).fn? (entryOf fn).fn).isSome = true
    rw [(Formed.entry_point fn).1, Formed.found_fn pr.reads source]
    rfl
  refine source_result covered pr.accepts pr.reads pr.laws pr.counted source end_ entrySig
    at_.into callee formed argsAt kept.named kept.returned atEntry mem bound.received reach initial own ?_
    (ReturnCounts.viewed kept.counts) constants kept.same.2.2.2 old (fun _ _ _ => rfl) kept.reads
  intro e he through refers begins final hist history earlyStore lastStore early
  refine (passed_in_stores lands code so.execution row at_.into (.inl inside) at_.state handed.taken hv cover argsAt
    kept.ends atEntry e he through refers begins final hist ?_ earlyStore lastStore early).1
  intro first' sub'
  rw [history, body_history sub']

end Kernel.DescribeProof.CalleeEnds
