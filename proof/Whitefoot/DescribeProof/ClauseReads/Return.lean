module

public import Whitefoot.DescribeProof.Returns.Turns
public import Whitefoot.DescribeProof.ClauseReads.ReturnUses
public import Whitefoot.DescribeProof.ClauseReads.Joined
public import Whitefoot.StateProof.RunConstants
public import Whitefoot.DescribeStatements.ClauseReads

/-!
# What a call's return reads is there (part L8)

For any class of callees, the clauses of the continuation
are read where the call ended (`ReturnReadsOf`). They are formed in the callee's context, since the
continuation is (`continuation_formed`), and the named constants they read hold
their values, which the caller's acts and the call keep (`constants_after`).

Where the row carried the call out in place, or joins a started call
(`joined_passes_none`), each parameter holds a value and no clause reads through a
reference. Where the callee's body ran, what is left is that each reference
parameter a clause reads through is there at the end (`PassedAtReturn`), and
`returnReads_of_passed` gives the reads from it.
-/

@[expose] public section


namespace Kernel

namespace ClauseReads

open StateProof

variable {R : Reader} {src : SourceProgram}

/-- The clauses of a call's return are formed where the call is. -/
theorem returnShape_of {σ : StateSetting} {info : CallInfo σ} {st : State σ} (h : info.formedIn st = true) :
    ReturnShape info := by
  unfold CallInfo.formedIn CallInfo.returnsFormed at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.2.1, List.isEmpty_iff.1 h.2.2.1, Option.isNone_iff_eq_none.1 h.2.2.2⟩

/-- A continuation of an accepted program's code from a point with a state is
formed in that state after the acts that evaluate the arguments. -/
theorem continuation_formed (code : CodeFormed (R.setting src) (R.symbolic src) (R.derives src)) {q p : SPt}
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {st : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p before info after)
    (state : R.stateAt src p = some st) : info.formedIn (st.applyAll before) = true := by
  have state : stateAt (R.symbolic src) (R.derives src) p = some st := state
  have listed : p ∈ SymCode.order (R.symbolic src) :=
    (DescribeProof.Formed.states_fed (R.symbolic src) (R.derives src) p st state).1
  have next : q ∈ SymCode.order (R.symbolic src) := by
    refine code.1.2.2 q (.inr ⟨p, ?_, listed⟩)
    rw [into]
    exact List.mem_singleton.2 rfl
  have here := code.2 q next
  simp only [SymCode.formedAt, Bool.and_eq_true] at here
  have here := here.2
  rw [into] at here
  simp only [Into.formedIn] at here
  rw [state] at here
  simp only [Option.map_some, Option.getD_some, Bool.and_eq_true] at here
  exact here.1.2

/-- The named constants stand in the store a call's return reads: the
execution holds them where the call was made, and neither the acts that
evaluate the arguments nor the call changes them. -/
theorem constants_after (reads : R.Reads src) {env : Env} {start : EntryStart} {received : start.Formed}
    {ms : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms) {made : Machine SourcePt}
    (mem : made ∈ ms) {a a1 a2 : ArrivalAt (R.setting src)} (store : a.store = made.store)
    {st : State (R.setting src)} {before : List (Act (R.setting src))} {inputs args : SValuation → Prop}
    (taken : ActsTaken (R.setting src) st before a a1 inputs args) {v : SValuation} (hv : args v)
    (kept : ConstantsKept (R.setting src).toRelSetting a1.store a2.store) (x : String)
    (hx : ((R.setting src).constant x).isSome = true) : (a2.store.get? ⟨.constant x, []⟩).isSome = true := by
  obtain ⟨⟨ty, k⟩, hk⟩ := Option.isSome_iff_exists.1 hx
  obtain ⟨w, hw, -⟩ := (reads.constants x ty k hk).2
  have stands : made.store.root? (.constant x) = some (.owned w) := constants_stand (reaches_of_mem ex mem) hw
  have first := (acts_keepConstants taken hv).2.2 x ty k hk
  rw [store] at first
  have last : a2.store.get? ⟨.constant x, []⟩ = some (.owned w) :=
    (kept x ty k hk).symm.trans (first.symm.trans stands)
  rw [last]
  rfl

/-- At the caller's ready frame the symbolic phase is the executed phase. -/
theorem ready_sourcePhase {c : SiteCode} {made : Machine SourcePt} {s : StrandId} {g : Frame SourcePt}
    (calls : made.CallsOrLaunch c) (ready : Ready made s g) : g.point.sourcePhase = g.point.phase := by
  obtain ⟨_, st', look, _, _, _, rest, frames⟩ := ready
  have frame : g ∈ st'.frames := by rw [frames]; exact List.mem_cons_self
  unfold Machine.strand? at look
  have present := List.mem_of_find?_eq_some look
  rcases (calls st' present g frame).1 with h | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [SourcePt.sourcePhase, h]

/-- A join uses the values saved at launch. No declaration lookup or
source node of the child is needed, including for a supplied definition. -/
theorem joined_available (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (plain : ∀ x ty k, (R.setting src).constant x = some (ty, k) → (R.setting src).referent ty = none)
    {q : SPt} {g : Frame SourcePt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (phase : g.point.sourcePhase = g.point.phase)
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after)
    {reach : StrandReach} {s store : Store} {events : List RowEvent} {dest : Place} {next : SourcePt}
    (row : execRow reach (Code.rowAt (R.code src) g.point g.act) s [] = .ok store events (.joinOne dest next))
    {st st' : State (R.setting src)} (formed : info.formedIn st = true) {v : SValuation}
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    {a z : Store} {history : (R.setting src).History}
    (passed : ReturnArgs (R.setting src) st' info v params) (ended : ResultEntry (R.setting src) info result)
    (stand : ∀ x, ((R.setting src).constant x).isSome = true → (z.get? ⟨.constant x, []⟩).isSome = true) :
    ∀ cl tag, (cl, tag) ∈ info.returnClauses → ∀ u ∈ cl.readUses,
      info.capturedCount u = false →
      u.available (R.setting src) (returnFrame (R.setting src) params result a z history) := by
  have none_ := joined_passes_none reads phase into row
  refine return_available_values laws plain (returnShape_of formed) formed passed ended stand fun e he => ?_
  rcases (passed.2.2 e he).2 with ⟨_, w, _, held, _⟩ | ⟨r, _, look, _⟩
  · exact ⟨w, held⟩
  · rw [none_] at look
    cases look

/-- Each selected reference belongs to the activation that received the
call. Use its entry history after replacement and the physical history
otherwise. The returned contents always come from the end of the call. -/
def PassedAtReturn (R : Reader) (src : SourceProgram) (of : SourcePt → String → Prop) (prior : List (Machine SourcePt)) :
    Prop :=
  ∀ s act made earlier g strand store events entry passed dests resume,
    CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume) →
    ∀ q before after (info : CallInfo (R.setting src)) st (a1 a2 : ArrivalAt (R.setting src))
    inputs args params v,
    SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after →
    of entry info.callee →
    R.stateAt src (SPt.of g.point) = some st →
    R.Traced src s act (made :: earlier) (SPt.of g.point) (R.reading src made earlier s g) inputs →
    ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events
      (.call entry passed dests resume) a1 args → args v →
    CoversUnder (R.setting src) (st.applyAll before) a1 v →
    ReturnArgs (R.setting src) (st.applyAll before) info v params →
    ∀ h rs atEnd, CalleeEnds R src prior s g.act earlier h rs atEnd →
    ParametersAtEntry (g.origin, (made.counts g.origin).acts) params →
    (∀ first, (first :: made :: earlier) <:+ prior →
      a2.history = R.history src (contractHistory (g.origin, (made.counts g.origin).acts) h.act first.trace atEnd.trace)) →
    (∀ e ∈ params, info.readsThrough e.name → ∀ p ∈ heldPlaces e.held, a2.store.get? p = atEnd.store.get? p) →
    ∀ s tag, (s, tag) ∈ info.returnClauses → ∀ u ∈ s.readUses, ∀ atEntry, u.selection = some atEntry →
      info.capturedCount u = false → ∀ e ∈ params, e.name = u.root → ((R.setting src).referent e.ty).isSome = true →
        PassedThere (R.setting src) a1.store a2.store a2.history atEntry e

/-- A host call has no return clause that selects a referent. -/
def HostReadsValues (R : Reader) (src : SourceProgram) (of : String → Prop) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s act made earlier g strand store events fn args waits dest writes next,
    CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next) →
    ∀ q before after (info : CallInfo (R.setting src)) st,
    SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after →
    R.stateAt src (SPt.of g.point) = some st → of info.callee → fn = info.callee →
    (R.declaration src fn).isSome = true →
    ∀ c tag, (c, tag) ∈ info.returnClauses → ∀ u ∈ c.readUses, u.selection = none

/-- What a return's clauses read is there, where each reference its callee was
passed is. -/
theorem returnReads_of_passed (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (code : CodeFormed (R.setting src) (R.symbolic src) (R.derives src)) {env : Env} {start : EntryStart}
    {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    (calls : ∀ n ∈ m :: prior, n.CallsOrLaunch (R.code src)) {of : String → Prop}
    (hosts : HostReadsValues R src of prior) {body : SourcePt → String → Prop}
    (there : PassedAtReturn R src body prior) (select : ∀ entry fn, of fn → body entry fn) :
    ReturnReadsOf R src of m prior := by
  refine ⟨?_⟩
  intro s act made earlier g strand store events c row q before after info st a1 a2 inputs args params result v into
    state traced source taken given hv covers passed ended kept ends
  have plain : ∀ x ty k, (R.setting src).constant x = some (ty, k) → (R.setting src).referent ty = none :=
    fun x ty k h => (reads.constants x ty k h).1
  have formed := continuation_formed code into state
  have shape := returnShape_of formed
  have mem : made ∈ m :: prior := List.mem_cons_of_mem _ (row.before.subset List.mem_cons_self)
  have stand := constants_after reads ex mem (a := R.reading src made earlier s g) rfl taken hv kept
  obtain ⟨atEnd, ends, history, same⟩ := ends
  cases ends with
  | host fn args' waits dest writes next strand' result' values running gives wrote =>
    obtain ⟨_, _, name, _⟩ := (given (fun _ _ h => by cases h)).2.2.2.2.2 v hv covers
    obtain ⟨_, _, _, _, declared, _⟩ := gives
    have none_ := hosts s act made earlier g strand store events fn args' waits dest writes next row
      q before after info st into state source name (by rw [declared]; rfl)
    obtain ⟨named, _, w, held, _⟩ := ended
    refine return_available laws plain shape passed.1 passed.2.1 named ⟨w, held⟩ stand
      (fun e he none_ => (parameter_held formed passed he).1 none_) ?_
    intro c tag hc u hu early sel
    cases sel.symm.trans (none_ c tag hc u hu)
  | inPlace c callee targs called own r noCall noJoin here first eq owned =>
    exact return_available_values laws plain shape formed passed ended stand owned
  | joined dest next t under n later h rs child returns alone to_ entry =>
    have phase := ready_sourcePhase (calls made mem) row.ready
    exact joined_available reads laws plain phase into row.row formed passed ended stand
  | body entry given_ dests resume _ _ _ atEntry =>
    obtain ⟨named, _, w, held, _⟩ := ended
    refine return_available laws plain shape passed.1 passed.2.1 named ⟨w, held⟩ stand
      (fun e he none_ => (parameter_held formed passed he).1 none_) ?_
    obtain ⟨h, rs, callee, view⟩ := history entry given_ dests resume rfl
    have atFirst : ∀ first, (first :: made :: earlier) <:+ prior →
        a2.history = R.history src (contractHistory (g.origin, (made.counts g.origin).acts)
          h.act first.trace atEnd.trace) := by
      intro first sub
      have full := sub.trans (List.suffix_cons m prior)
      have len : earlier.length + 1 ≤ prior.length := Nat.le_of_succ_le_succ full.length_le
      have found : (fromStart (m :: prior))[earlier.length + 1]? = some first :=
        (DescribeProof.Returns.turn_get m prior len).trans (congrArg some (DescribeProof.Returns.turn_eq full))
      simp only [view, bodyHistory, found, Option.getD_some]
    exact there s act made earlier g strand store events entry given_ dests resume row q before after info st a1 a2
      inputs args params v into (select entry _ source) state traced (given fun _ _ h => by cases h) hv covers passed h rs atEnd callee
      atEntry atFirst same

end ClauseReads
end Kernel
