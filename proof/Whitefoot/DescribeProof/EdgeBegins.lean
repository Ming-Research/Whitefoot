import Whitefoot.DescribeProof.FormalsApart
import Whitefoot.DescribeProof.Transfers
import Whitefoot.RowActsStatements

/-!
# Where the acts of an edge begin (part L8)

The acts of an edge begin at the point of the row's frame, or after a call that the
row makes in place (`EdgeFrom`). At both the state is well formed, and the
activation's own bindings are apart from the places its reference parameters were
given (`begins_apart`). The state after a call has the roots and the observed
referents of the one before it, and the arrival there the same places
(`call_continues`).
-/

namespace Kernel
namespace DescribeProof

open StateProof RootsMade FormalsApart

variable {R : Reader} {src : SourceProgram}

/-- The first transfer and the call itself are formed. The second
transfer uses the latter fact at its own starting state. -/
theorem call_transfer_of_reads (reads : R.Reads src) (accepts : R.Accepts src) {q p : SPt}
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {S : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p before info after) (state : R.stateAt src p = some S) :
    (p, some S, before) ∈ (R.symbolic src).transfers (R.derives src) ∧ S.actsFormed before = true ∧
      info.formedIn (S.applyAll before) = true := by
  have at_ : stateAt (R.symbolic src) (R.derives src) p = some S := state
  have mem := HeaderCounters.into_mem into (by intro is; cases is)
  have reached : q ∈ topo (R.symbolic src).table :=
    (Formed.topo_spec _ (Formed.table_nodup R src reads)).2.2.2 _ mem fun d hd =>
      Formed.table_fed R src accepts reads _ mem d hd
  have here := (acceptedCodeFormed R src accepts reads).2 q reached
  simp only [SymCode.formedAt, Bool.and_eq_true] at here
  have formedIn := here.2
  rw [into] at formedIn
  simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
  obtain ⟨⟨formedBefore, formedCall⟩, _⟩ := formedIn
  have edge : (p, some S, before) ∈ (R.symbolic src).transfers (R.derives src) := by
    have found : (statesOf (R.symbolic src) (R.derives src)).lookup p = some S := state
    rw [← found]
    unfold SrcCode.transfers
    dsimp only
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, mem, List.mem_cons_self⟩))
  exact ⟨edge, formedBefore, formedCall⟩

/-- The first transfer and the call itself are formed. The second
transfer uses the latter fact at its own starting state. -/
theorem call_transfer (know : RunsKnown R src) (accepts : R.Accepts src) {q p : SPt}
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {S : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p before info after) (state : R.stateAt src p = some S) :
    (p, some S, before) ∈ (R.symbolic src).transfers (R.derives src) ∧ S.actsFormed before = true ∧
      info.formedIn (S.applyAll before) = true :=
  call_transfer_of_reads know.reads accepts into state

/-- Around a call of an accepted program: the acts before it are those of a transfer
and are formed, the states before and after it are well formed, and the one after has
the roots of the one before. -/
theorem call_continues_of_reads (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    {q p : SPt}
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {S : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p before info after) (state : R.stateAt src p = some S) :
    (p, some S, before) ∈ (R.symbolic src).transfers (R.derives src) ∧ S.actsFormed before = true ∧
      (S.applyAll before).WellFormed = true ∧
      (callContinuation (R.setting src) (S.applyAll before) info).WellFormed = true ∧
      RootsFrom (S.applyAll before) (callContinuation (R.setting src) (S.applyAll before) info) := by
  obtain ⟨edge, formedBefore, formedCall⟩ := call_transfer_of_reads reads accepts into state
  have well := Formed.accepted_wellFormed R src accepts reads laws _ _ state
  have grown := (Identities.acts_ok laws before S well formedBefore).2
  have called :=
    ((transfersExtend _ (R.derives src) laws).2.2.2.2.1 (S.applyAll before) info grown formedCall).2
  exact ⟨edge, formedBefore, grown, called, call_from laws grown formedCall⟩

theorem call_continues (know : RunsKnown R src) (accepts : R.Accepts src) {q p : SPt}
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {S : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p before info after) (state : R.stateAt src p = some S) :
    (p, some S, before) ∈ (R.symbolic src).transfers (R.derives src) ∧ S.actsFormed before = true ∧
      (S.applyAll before).WellFormed = true ∧
      (callContinuation (R.setting src) (S.applyAll before) info).WellFormed = true ∧
      RootsFrom (S.applyAll before) (callContinuation (R.setting src) (S.applyAll before) info) :=
  call_continues_of_reads accepts know.reads know.laws into state

/-- Where the acts of an edge begin the state is well formed and, where the run admits
a valuation, its roots are apart. -/
theorem begins_apart (know : RunsKnown R src) (accepts : R.Accepts src) {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    (outside : EntryRecords.OutsideRefs (R.reading src m prior s f).entry f.readAct)
    {st0 : State (R.setting src)} {a0 : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
    (from_ : EdgeFrom R src m prior s f st0 a0 inputs) :
    st0.WellFormed = true ∧ ((∃ v, inputs v) → Separate st0 a0) := by
  cases from_ with
  | point _ _ state stands => exact ⟨know.states _ _ state, fun _ => standing_apart know stands outside state⟩
  | called q before after info S inputs args a1 targs own r into state stands taken =>
    obtain ⟨_, formed, _, called, roots⟩ := call_continues know accepts into state
    refine ⟨called, ?_⟩
    rintro ⟨_, ⟨v, hv, _⟩, _⟩
    exact ((acts_apart know.laws taken (know.states _ _ state) formed ⟨v, hv⟩).2
      (standing_apart know stands outside state)).along roots rfl

end DescribeProof
end Kernel
