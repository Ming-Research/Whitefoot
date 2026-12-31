module

public import Whitefoot.DescribeProof.CallerRecords
public import Whitefoot.DescribeProof.Expressions.ReadRoutes
public import Whitefoot.DescribeProof.Forms.Taken
public import Whitefoot.DescribeProof.ReferencesSelect.JoinNames
public import Whitefoot.DescribeProof.ReferencesSelect.JoinRecords
public import Whitefoot.DescribeProof.Transfers

/-!
# A selected target names only inputs the state's joins record (#2196)

A target is selected where the run took each input its condition names. Along a run of
an activation, the input last taken of each join of its function is among those the
join itself records (`traced_took`): the state at the join covers the arrival there,
so its record has the input taken (`step_took`), and nothing else changes what was
taken: not the acts of an edge, not what other sources do, and not a callee, whose
own joins may have the same names. A first arrival has taken none. Every record of a
later state has the inputs of the join's own (`records_headed`), so it has the one
taken, wherever the run went since.
-/

@[expose] public section


namespace Kernel

namespace DescribeProof.ReferencesSelect

open StateProof FormsProof
open _root_.Kernel.DescribeProof.Formed

variable {R : Reader} {src : SourceProgram}

/-- What is known of an accepted program's symbolic code and of the runs of it. -/
structure RunsKnown (R : Reader) (src : SourceProgram) : Prop where
  reads : R.Reads src
  laws : StateLaws (R.setting src)
  formed : CodeFormed (R.setting src) (R.symbolic src) (R.derives src)
  states : ∀ p st, stateAt (R.symbolic src) (R.derives src) p = some st → st.WellFormed = true
  covered : ∀ p a inputs, R.Run src p a inputs → ∃ st v, stateAt (R.symbolic src) (R.derives src) p = some st ∧
    inputs v ∧ CoversUnder (R.setting src) st a v

/-- Each join of the function `fn` records the input `took` has of it. -/
def TakenRecorded (R : Reader) (src : SourceProgram) (fn : String) (took : String → Option Nat) : Prop :=
  ∀ q j is, q.fn = fn → HeadAt (R.symbolic src) (R.derives src) q j is → ∀ i, took j = some i → i ∈ is

theorem TakenRecorded.same {f g : String} {t u : String → Option Nat} (h : TakenRecorded R src f t) (fn : f = g)
    (took : u = t) : TakenRecorded R src g u := by
  subst fn took
  exact h

theorem step_took (known : RunsKnown R src) {p q : SPt} {a b : ArrivalAt (R.setting src)}
    {before after : SValuation → Prop} (run : R.Run src p a before) (arrives : R.Run src q b after)
    (step : SymStep (R.symbolic src) (R.derives src) p a before q b after)
    (kept : TakenRecorded R src p.fn a.took) : TakenRecorded R src q.fn b.took := by
  have fn := step_fn known.reads step
  obtain ⟨T, w, state, _, cover⟩ := known.covered q b after arrives
  obtain ⟨st0, v, at0, hv, here⟩ := known.covered p a before run
  obtain ⟨back, nexts, formedIn⟩ := formed_into known.formed state
  -- The acts of the transfer keep what the arrival took.
  have acted : ∀ {st acts a' out}, stateAt (R.symbolic src) (R.derives src) p = some st →
      ActsTaken (R.setting src) st acts a a' before out → st.actsFormed acts = true → a'.took = a.took := by
    intro st acts a' out at_ taken actsFormed
    have same : st0 = st := Option.some.inj (at0.symm.trans at_)
    subst same
    exact (acts_keep known.laws taken (known.states p st0 at0) actsFormed ⟨v, hv, here⟩).2.1
  cases step with
  | step _ _ acts st _ _ _ _ into at_ taken =>
    rw [into] at formedIn
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some] at formedIn
    exact kept.same fn (acted at_ taken formedIn)
  | join _ j fork inputs i _ acts st _ a' _ out into input at_ taken =>
    rw [into] at formedIn
    simp only [Into.formedIn, Bool.and_eq_true] at formedIn
    have one := List.all_eq_true.1 formedIn.1 _ (List.mem_of_getElem? input)
    change ((stateAt (R.symbolic src) (R.derives src) p).map (·.actsFormed acts)).getD true = true at one
    rw [at_] at one
    have same := acted at_ taken one
    intro q' j' is at' head i' took
    have took : (if j' == j then some i else a'.took j') = some i' := took
    by_cases this_ : j' = j
    · obtain ⟨J, fork', ins', state', into', mem⟩ := head
      have point : q' = q := join_one known.reads into' (this_ ▸ into) at'
      rw [point] at state'
      have both : T = J := Option.some.inj (state.symm.trans state')
      subst both
      obtain ⟨k, hk, chose⟩ := cover.2.2.1 _ mem rfl
      have mine : w.took j' = some i' := by
        rw [cover.1]
        exact took
      exact Option.some.inj (chose.symm.trans mine) ▸ hk
    · have off : (j' == j) = false := by simpa using this_
      simp only [off, Bool.false_eq_true, ↓reduceIte] at took
      exact kept q' j' is (at'.trans fn.symm) head i' ((congrFun same j').symm.trans took)
  | headerEnter _ _ acts h st _ _ _ out into at_ taken =>
    rw [into] at formedIn
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    exact kept.same fn (acted at_ taken formedIn.1.1.1)
  | headerNext _ _ e acts eacts h st est _ _ _ out into next entering at_ taken =>
    exact kept.same fn (acted at_ taken (back _ _ next st at_))
  | invariant _ _ acts inv site st _ _ _ out into at_ taken =>
    rw [into] at formedIn
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    exact kept.same fn (acted at_ taken formedIn.1.1)

/-- A call leaves its caller with what it took before, whatever the callee took. -/
theorem return_took (known : RunsKnown R src) {p q : SPt} {a a1 a2 b : ArrivalAt (R.setting src)}
    {before args after : SValuation → Prop} (run : R.Run src p a before)
    (back : SymReturn (R.symbolic src) (R.derives src) p a before a1 args a2 q b after) : b.took = a.took := by
  obtain ⟨T, w, state, hw, cover⟩ := known.covered q b after (return_run run back)
  obtain ⟨st0, v, at0, hv, here⟩ := known.covered p a before run
  obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (state_made known.formed.1 state)
  obtain ⟨_, nexts, formedIn⟩ := formed_into known.formed state
  subst eq
  cases back with
  | mk _ _ pre post info st _ _ _ _ _ _ _ params result _ into at_ taken returned _ _ _ rest =>
    have same : st0 = st := Option.some.inj (at0.symm.trans at_)
    subst same
    rw [into] at made formedIn
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    subst made
    obtain ⟨⟨formedPre, formedCall⟩, formedPost⟩ := formedIn
    have wf := known.states p st0 at0
    have wfPre := (acts_joins known.laws pre st0 wf formedPre).2
    have wfCall := (Extend.callContinuation_wf known.laws (Extend.wellFormed_iff.1 wfPre) formedCall).2.wellFormed
    have wfPost := (acts_joins known.laws post _ wfCall formedPost).2
    obtain ⟨_, u, hu, covers⟩ := acts_covered known.laws taken wf formedPre ⟨v, hv, here⟩
    have toCall := (acts_keep known.laws taken wf formedPre ⟨v, hv, here⟩).2.1
    have over := (returned u hu covers).1.1.2.2.1
    have fromCall := (acts_back rest ⟨w, hw, covers_down known.laws wfPost cover⟩).2.2.1
    exact fromCall.trans (over.trans toCall)

section Runs

variable {env : Env} {start : EntryStart} {received : start.Formed}

/-- An activation's first arrival has taken no join's input. -/
theorem first_none {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) {s : StrandId} {f : Frame SourcePt}
    (arrives : Reader.Arrives (m :: prior) s f) (first : R.lastPoint src prior s f = none) (j : String) :
    (R.reading src m prior s f).took j = none := by
  obtain ⟨r, hr, _, none_, _⟩ := first_record ex arrives first
  show ((R.recordsOf src (m :: prior)).bind (·.get (s, f.readAct))).bind (·.took.lookup j) = none
  simp only [hr, none_, Option.bind_some, List.lookup_nil]

/-- Along a run that reads an execution, the input last taken of each join of the
function is one the join records. -/
theorem traced_took (known : RunsKnown R src) {s : StrandId} {act : ActId} {ms : List (Machine SourcePt)} {p : SPt}
    {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop} (h : R.Traced src s act ms p a inputs) :
    (∀ n later, (n :: later) <:+ ms → Execution (R.started src start received) env (n :: later)) →
      TakenRecorded R src p.fn a.took := by
  induction h with
  | entry ms p sig a _ _ _ begins =>
    intro ex q j is _ _ i took
    obtain ⟨m, prior, f, last, to_, sub, _, arrives, first, _, eq, _⟩ := begins
    rw [eq, first_none (ex m prior sub) arrives first j] at took
    cases took
  | along ms p q a b before after traced step run ih =>
    exact fun ex => step_took known (traced_run traced) run step (ih ex)
  | returned ms p q a b before after a1 args a2 traced back _ ih =>
    exact fun ex => (ih ex).same (return_fn known.reads back) (return_took known (traced_run traced) back)
  | later m ms p a inputs _ ih => exact fun ex => ih fun n later sub => ex n later (sub.trans (List.suffix_cons m ms))
  | settles m prior f a inputs _ _ _ _ _ took ih => exact fun ex => (ih ex).same rfl took

/-- Only the join records and the inputs taken must agree with the
standing point. The state itself may be a call continuation. -/
theorem targets_at (known : RunsKnown R src) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    {s : StrandId} {act : ActId} {p : SPt} {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
    (stands : R.Standing src m prior s act p a inputs) {st T : State (R.setting src)}
    (state : R.stateAt src p = some st) (joins : T.joins = st.joins)
    {v : SValuation} (took : v.took = a.took) (ref : String) : TargetKept (R.setting src) T v ref := by
  intro t only
  have recorded : TakenRecorded R src p.fn a.took := by
    obtain ⟨a0, traced, same | ⟨f, _, _, _, took, _⟩⟩ := stands
    · rw [same]
      exact traced_took known traced fun n later sub => execution_suffix _ n later ex sub
    · exact (traced_took known traced fun n later sub => execution_suffix _ n later ex sub).same rfl took
  have selected : t.selected v (evalAll (R.setting src) v T) = true :=
    (List.mem_filter.1 (only ▸ List.mem_singleton_self t)).2
  have holds : v.holds t.cond = true := by
    unfold RefTarget.selected at selected
    simp only [Bool.and_eq_true] at selected
    exact selected.1
  intro x hx
  have input := holds_iff.1 holds x hx
  by_cases some_ : ∃ e ∈ T.joins, e.2.1 = x.join
  · obtain ⟨e, he, eq⟩ := some_
    refine .inr ⟨e, he, eq, ?_⟩
    rw [joins] at he
    obtain ⟨q, fn, head⟩ := records_headed known.laws known.formed known.states (fun p q => incoming_fn known.reads) p st state e he
    exact recorded q e.2.1 e.2.2 fn head x.input (by rw [eq, ← took]; exact input)
  · exact .inl fun e he eq => some_ ⟨e, he, eq⟩

end Runs

end DescribeProof.ReferencesSelect

open DescribeProof DescribeProof.ReferencesSelect FormsProof in
/-- Along a run of an activation, the joins of each state record the inputs that a
reference's one selected target names. -/
theorem selectedTargetsKept : SelectedTargetsKept := by
  intro covered formed R w permits src env start received h _ m prior so
  have code := formed R src h.accepts h.reads
  have known : RunsKnown R src :=
    { reads := h.reads
      laws := h.laws
      formed := code
      states := Formed.accepted_wellFormed R src h.accepts h.reads h.laws
      covered := fun p a inputs run => by
        obtain ⟨st, v, state, holds, covers, _⟩ := covered (R.setting src) (R.symbolic src) (R.derives src) p a inputs
          h.laws h.sound h.accepts.headers code run
        exact ⟨st, v, state, holds, covers⟩ }
  intro s act p a inputs stands st acts pre post transfer state split a1 out taken v hv cover ref t only
  subst split
  have actsFormed := DescribeProof.transfers_formed R src h.accepts h.reads p st _ transfer
  rw [actsFormed_append, Bool.and_eq_true] at actsFormed
  have joins := (acts_joins h.laws pre st (known.states p st state) actsFormed.1).1
  have took : v.took = a.took := cover.1.trans (acts_back taken ⟨v, hv, cover⟩).2.2.1
  exact targets_at known so.execution stands state joins took ref t only

end Kernel
