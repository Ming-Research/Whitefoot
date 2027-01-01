module

public import Whitefoot.DescribeProof.CallWriteApart
public import Whitefoot.DescribeProof.MeasuredPoint
public import Whitefoot.DescribeProof.PassedLive
public import Whitefoot.DescribeProof.WaysKept.CallActs

/-! # Compare two evaluations of the arguments at the same call -/

@[expose] public section

namespace Kernel.DescribeProof.ArgumentReplay

open StateProof _root_.Kernel.DescribeProof.Formed

variable {σ : StateSetting} {st : State σ} {acts : List (Act σ)}
  {a b : ArrivalAt σ} {prior out : SValuation → Prop} {v : SValuation}

/-- Recover the batches of the specified output, including a step
whose execution supplied an additional known value. -/
theorem trace_back (taken : ActsTaken σ st acts a b prior out)
    (hv : out v) (cov : CoversUnder σ (st.applyAll acts) b v) :
    ∃ u, prior u ∧ CoversUnder σ st a u ∧ ActInputs σ st acts a b u v := by
  induction acts generalizing st a prior with
  | nil =>
    cases taken
    exact ⟨v, hv, cov, .nil _ _ _⟩
  | cons act acts ih =>
    obtain ⟨_, _, from_, rest⟩ := FormsProof.taken_cons taken
    obtain ⟨w, hw, cw, steps⟩ := ih rest cov
    obtain ⟨u, batch, hu, cu, fresh, one, output⟩ := from_ w hw
    exact ⟨u, hu, cu, .cons fresh one output cw steps⟩

/-- Batches need not agree. The only edits during evaluation consume
whole bindings, whose addresses are fixed before the first operand. -/
theorem same_store {a' b' : ArrivalAt σ} {u u' v' : SValuation}
    (left : ActInputs σ st acts a b u v) (right : ActInputs σ st acts a' b' u' v')
    (reads : ArgumentActs acts) (formed : st.actsFormed acts = true)
    (cu : CoversUnder σ st a u) (cu' : CoversUnder σ st a' u')
    (store : a.store = a'.store) (place : a.place = a'.place) : b.store = b'.store := by
  induction acts generalizing st a a' u u' with
  | nil => cases left; cases right; exact store
  | cons act acts ih =>
    cases left with
    | cons _ one _ cover rest =>
      cases right with
      | cons _ two _ cover' rest' =>
        obtain ⟨first, later⟩ := RootTypes.formed_cons formed
        refine ih rest rest' (fun x mem => reads x (List.mem_cons_of_mem _ mem)) later cover cover' ?_ ?_
        · rcases PassedLive.argument_act_cases (reads act List.mem_cons_self) with
            ⟨root, ver, rfl⟩ | ⟨_, quiet⟩
          · obtain ⟨p, atP, put, _⟩ := PassedLive.move_taken first one cu.2.1
            obtain ⟨q, atQ, put', _⟩ := PassedLive.move_taken first two cu'.2.1
            rw [place] at atP
            obtain rfl := Option.some.inj (atP.symm.trans atQ)
            rw [store] at put
            exact Option.some.inj (put.symm.trans put')
          · rw [(quiet _ _ _ _).2 one, (quiet _ _ _ _).2 two, store]
        · exact (PassedLive.operand_act_place (reads act List.mem_cons_self) first one cu.2.1).trans
            (place.trans (PassedLive.operand_act_place (reads act List.mem_cons_self) first two cu'.2.1).symm)

/-- Only the canonical names of the operands can affect ReturnArgs. -/
def SameOperands (st : State σ) (info : CallInfo σ) (v w : SValuation) : Prop :=
  ∀ name x, info.values.lookup name = some x ∨ info.refs.lookup name = some x →
    contentIn (evalAll σ v st) (st.canon x) = contentIn (evalAll σ w st) (st.canon x)

theorem SameOperands.returned {info : CallInfo σ} {w : SValuation}
    {params : List (RootEntry σ.toRelSetting)} (same : SameOperands st info v w)
    (ret : ReturnArgs σ st info w params) : ReturnArgs σ st info v params := by
  refine ⟨ret.1, ret.2.1, fun e he => ?_⟩
  obtain ⟨typed, value | ref⟩ := ret.2.2 e he
  · obtain ⟨x, owned, found, held, content, ty⟩ := value
    exact ⟨typed, .inl ⟨x, owned, found, held, (same e.name x (.inl found)).trans content, ty⟩⟩
  · obtain ⟨x, ty, found, content, rest⟩ := ref
    exact ⟨typed, .inr ⟨x, ty, found, (same e.name x (.inr found)).trans content, rest⟩⟩

/-- Compare two traces from one covered input. This leaves the
generated operand blocks to account for their new values. -/
def OperandsDetermined (st : State σ) (acts : List (Act σ)) (info : CallInfo σ)
    (a : ArrivalAt σ) (prior : SValuation → Prop) : Prop :=
  ∀ u, prior u → CoversUnder σ st a u → ∀ b b' v w,
    ActInputs σ st acts a b u v → ActInputs σ st acts a b' u w →
      SameOperands (st.applyAll acts) info v w

/-- Canonical reuse of a pre-existing node needs no determinism of
the new batch, even when it contains an unrelated fresh own value. -/
theorem old_node (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true) {b' : ArrivalAt σ} {u w : SValuation}
    (left : ActInputs σ st acts a b u v) (right : ActInputs σ st acts a b' u w)
    (n : SNode σ) (mem : n ∈ st.nodes) :
    contentIn (evalAll σ v (st.applyAll acts)) n.name =
      contentIn (evalAll σ w (st.applyAll acts)) n.name := by
  obtain ⟨sub, well⟩ := Identities.acts_ok laws acts st wf formed
  rw [content_sub v wf well sub n mem, content_sub w wf well sub n mem,
    ← left.keeps laws wf formed n mem, ← right.keeps laws wf formed n mem]

theorem no_acts (info : CallInfo σ) : OperandsDetermined st [] info a prior := by
  intro u _ _ b b' v w left right
  cases left
  cases right
  exact fun _ _ _ => rfl

theorem match_outputs (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true) (reads : ArgumentActs acts)
    {info : CallInfo σ} (determined : OperandsDetermined st acts info a prior)
    {b' : ArrivalAt σ} {out' : SValuation → Prop}
    (left : ActsTaken σ st acts a b prior out) (right : ActsTaken σ st acts a b' prior out')
    (hv : out v) (cov : CoversUnder σ (st.applyAll acts) b v) :
    b.store = b'.store ∧ ∃ w, out' w ∧ CoversUnder σ (st.applyAll acts) b' w ∧
      SameOperands (st.applyAll acts) info v w := by
  obtain ⟨u, hu, cu, steps⟩ := trace_back left hv cov
  obtain ⟨w, hw, _, ⟨_, cw⟩, other⟩ := acts_inputs laws right wf formed hu cu
  exact ⟨same_store steps other reads formed cu cu rfl rfl,
    w, hw, cw, determined u hu cu b b' v w steps other⟩

/-- A body or host call uses the parameters of the row execution
for each covered output of the specified execution. Ordered host
arguments and exclusions for vacated bindings stay with that list. -/
theorem given_at {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (covered : RunsCovered) (formed : AcceptedCodeFormed) (typed : SourceRootsTyped)
    (others : OthersAndAtomic) (rows : RowTakesActs)
    {m made : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env start received m prior)
    {s : StrandId} {act : ActId} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {c : Control SourcePt}
    (row : CallRow R src prior s act made earlier g strand store events c)
    (kind : match c with | .call .. | .host .. => True | _ => False)
    {q : SPt} {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {S : State (R.setting src)} {inputs args : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g q pre info post S inputs a1 args)
    (determined : OperandsDetermined S pre info (R.reading src made earlier s g) inputs) :
    ArgumentsGiven R src made s g S pre info (R.reading src made earlier s g) inputs store events c a1 args := by
  have evaluates : c.evaluatesArguments = true := by
    cases c <;> first | rfl | exact False.elim kind
  have past := soFar_before so row.before
  have atRow := rows covered formed typed others R w permits src env start received h free made earlier past
  obtain ⟨_, b, out, given⟩ := atRow.calls.calls (so.before _ row.before) s g strand row.ready
    row.running q pre info post S inputs at_.into at_.state at_.walked store events c row.row evaluates
  have wf := accepted_wellFormed R src h.accepts h.reads h.laws _ S at_.state
  have transfer := (CallWriteApart.call_formed h.accepts h.reads at_.into at_.state).2
  have ok := transfers_formed R src h.accepts h.reads _ _ _ transfer
  have reads := WaysKept.call_operands h.reads at_.into
  obtain ⟨_, _, u, hu, cu⟩ := taken_covers covered R src h.accepts h.reads h.laws h.sound ok
    at_.state (traced_run at_.traced) at_.taken
  have paired := fun v hv cov => match_outputs h.laws wf ok reads determined at_.taken given.1 (v := v) hv cov
  refine ⟨at_.taken, at_.entry, at_.place, at_.took, ?_, ?_⟩
  · rw [(paired u hu cu).1]
    exact given.2.2.2.2.1
  · cases c <;> try exact False.elim kind
    all_goals
      intro v hv cov
      obtain ⟨other, ho, co, same⟩ := (paired v hv cov).2
      obtain ⟨params, ret, rest⟩ := given.2.2.2.2.2 other ho co
      exact ⟨params, same.returned ret, rest⟩

end Kernel.DescribeProof.ArgumentReplay
