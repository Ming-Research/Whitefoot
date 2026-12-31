module

public import Whitefoot.DescribeProof.Expressions.EdgeTypes
public import Whitefoot.DescribeProof.Expressions.FoundBefore
public import Whitefoot.DescribeProof.HeldReferences.Continuation
public import Whitefoot.DescribeProof.HeldReferences.NumberPaths
public import Whitefoot.DescribeProof.RootsOnce

/-!
# Join choices at an exchange prefix [OP-11]

The point supplies the join records. At a continuation the arguments
have already run, and the witness for that execution comes from the
valuation of the continuation.
-/

@[expose] public section


namespace Kernel.DescribeProof

open StateProof StateProof.Extend HeldReferences

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {acts : List (Act (R.setting src))}
  {st : State (R.setting src)} {a : ArrivalAt (R.setting src)}
  {held : SValuation → Prop} {v : SValuation}

/-- Recover uniqueness at the operand cut, including a continuation
where argument evaluation has already changed some versions. -/
theorem exchange_roots_once (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (edge : OnEdge R src m prior s f acts st a held) : RootsMade.OneEach st := by
  obtain ⟨T, _, pre, _, _, listed, rfl, origin, _⟩ := edge
  rw [List.append_assoc] at listed
  have formed := transfers_formed R src accepts know.reads _ _ _ listed
  refine RootsMade.acts_once know.laws (wellFormed_iff.1 (origin.formals accepts know.reads know.laws).1)
    (RootTypes.formed_append formed).1 ?_
  cases origin with
  | point _ _ state _ => exact RootsMade.states_once accepts know.reads know.laws _ _ state
  | called q before after info S inputs args a1 targs own r into state stands first _ _ refs =>
    obtain ⟨_, ok, call⟩ := call_transfer accepts know.reads into state
    have wf := wellFormed_iff.1 (know.states _ _ state)
    have quiet := callContinuation_quiet know.laws (RootTypes.applyAll_wf know.laws wf ok) call
    rw [callValued_values refs] at quiet
    unfold RootsMade.OneEach
    rw [quiet.1.roots]
    exact RootsMade.acts_once know.laws wf ok (RootsMade.states_once accepts know.reads know.laws _ _ state)

/-- Join evidence depends only on the prefix and its input records.
In particular it does not require the next act to succeed. -/
theorem exchange_target_kept (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (ex : Execution (R.started src start received) env (m :: prior))
    (edge : OnEdge R src m prior s f acts st a held)
    (given : held v) (cv : CoversUnder (R.setting src) st a v) (ref : String) :
    TargetKept (R.setting src) st v ref := by
  have records : ReferencesSelect.RunsKnown R src :=
    ⟨know.reads, know.laws, know.formed, know.states, know.covered⟩
  obtain ⟨T, b, pre, post, inputs, listed, rfl, origin, taken⟩ := edge
  rw [List.append_assoc] at listed
  have formed := transfers_formed R src accepts know.reads _ _ _ listed
  have same := (ReferencesSelect.acts_joins know.laws pre T
    (origin.formals accepts know.reads know.laws).1 (RootTypes.formed_append formed).1).1
  obtain ⟨⟨u, hu, _⟩, _, took, _⟩ := FormsProof.acts_back taken ⟨v, given, cv⟩
  cases origin with
  | point _ _ state stands =>
    exact ReferencesSelect.targets_at records ex stands state same (cv.1.trans took) ref
  | called q before after info S inputs args a1 targs own r into state stands first _ _ refs =>
    obtain ⟨_, ok, call⟩ := call_transfer accepts know.reads into state
    obtain ⟨joins, well⟩ := ReferencesSelect.acts_joins know.laws before S (know.states _ _ state) ok
    have quiet := callContinuation_quiet know.laws (wellFormed_iff.1 well) call
    rw [callValued_values refs] at quiet
    obtain ⟨z, hz, cover, _⟩ := hu.1
    have earlier := (FormsProof.acts_back first ⟨z, hz, cover⟩).2.2.1
    exact ReferencesSelect.targets_at records ex stands state
      (same.trans (quiet.1.adds.joins.trans joins)) (cv.1.trans (took.trans earlier)) ref

/-- The binding supplies the target and the edge supplies the choice. -/
theorem exchange_held_selection (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (ex : Execution (R.started src start received) env (m :: prior))
    (edge : OnEdge R src m prior s f acts st a held)
    (given : held v) (cv : CoversUnder (R.setting src) st a v)
    {A : Place → (R.setting src).Ty → Prop} (al : AliveNumbers st v a A)
    {ref : String} (places : st.placesKnown ref = true)
    (holders : st.holdersOf ref ≠ []) (live : heldReferenceValid st a v ref = true)
    {h : Held} {tr ty : (R.setting src).Ty} (content : contentIn (evalAll (R.setting src) v st) (st.canon ref) = some h)
    (typed : st.tyOf (st.canon ref) = some tr) (refers : (R.setting src).referent tr = some ty) :
    SelectedSource (R.setting src) st v a.store ref h ty ∧ TargetKept (R.setting src) st v ref := by
  have wf := (edge.formed accepts know.reads know.laws).1
  have tracked := numbers_ref know.laws wf cv al live holders
  exact ⟨WithNumbers.selected_name know.laws (Growing.canon_of_has wf (has_of_tyOf typed)) tracked content typed refers places,
    exchange_target_kept know accepts ex edge given cv ref⟩

/-- The first write gives placesKnown even if the corresponding
read uses a known root. Recover it before walking the second operand. -/
theorem exchange_first_source (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (ex : Execution (R.started src start received) env (m :: prior))
    {bs rest : List (Act (R.setting src))} {i j c : Act (R.setting src)}
    (edge : OnEdge R src m prior s f (bs ++ i :: j :: c :: rest) st a held)
    {l : PlaceAt} {name ver : String} (write : l.writing name ver = some c)
    (given : held v) (cv : CoversUnder (R.setting src) st a v)
    {A : Place → (R.setting src).Ty → Prop} (al : AliveNumbers st v a A)
    {ref : String} (through : l.through = some ref)
    (holders : st.holdersOf ref ≠ []) (live : heldReferenceValid st a v ref = true)
    {g : Held} {tr ty : (R.setting src).Ty} (content : contentIn (evalAll (R.setting src) v st) (st.canon ref) = some g)
    (typed : st.tyOf (st.canon ref) = some tr) (refers : (R.setting src).referent tr = some ty) :
    SelectedSource (R.setting src) st v a.store ref g ty ∧ TargetKept (R.setting src) st v ref := by
  obtain ⟨wf, all⟩ := edge.formed accepts know.reads know.laws
  have formed : st.actsFormed ((bs ++ [i, j]) ++ c :: rest) = true := by
    rw [List.append_assoc]
    exact all
  obtain ⟨front, back⟩ := RootTypes.formed_append formed
  rw [State.actsFormed, Bool.and_eq_true] at back
  have atWrite : c.place? = some ⟨.through ref, l.path⟩ := by
    simp only [PlaceAt.writing, through, Option.some.injEq] at write
    rw [← write]
    rfl
  have places := FormsProof.placesKnown_before know.laws wf front typed
    (FormsProof.placesKnown_act atWrite back.1)
  exact exchange_held_selection know accepts ex edge given cv al places holders live content typed refers

end Kernel.DescribeProof
