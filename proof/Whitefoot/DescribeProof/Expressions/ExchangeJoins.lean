import Whitefoot.DescribeProof.Expressions.EdgeTypes
import Whitefoot.DescribeProof.HeldReferences.Continuation

/-!
# Join choices at an exchange prefix [OP-11]

The point supplies the join records. At a continuation the arguments
have already run, and the witness for that execution comes from the
valuation of the continuation.
-/

namespace Kernel.DescribeProof

open StateProof StateProof.Extend HeldReferences

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {acts : List (Act (R.setting src))}
  {st : State (R.setting src)} {a : ArrivalAt (R.setting src)}
  {held : SValuation → Prop} {v : SValuation}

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

end Kernel.DescribeProof
