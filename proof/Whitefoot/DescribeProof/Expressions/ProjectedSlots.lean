module

public import Whitefoot.DescribeProof.Expressions.Operands
public import Whitefoot.DescribeProof.Expressions.RunParent
public import Whitefoot.DescribeProof.Expressions.LengthCounts
public import Whitefoot.DescribeProof.Others
public import Whitefoot.OwnProofs.ReleaseOwners
public import Whitefoot.OwnProofs.ReturnStep
public import Whitefoot.OwnProofs.RowAgrees

/-! # Empty bindings of projected slices (#2272)

The reserved name is absent in the evaluating activation. Argument
evaluation may consume bindings before a continuation starts, so carry
absence through the actual argument acts as well.
-/

@[expose] public section

namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.Extend StateProof.ValueActs
  _root_.Kernel.DescribeProof.Formed

variable {σ : StateSetting} {st : State σ} {a b : ArrivalAt σ} {r : Root}

private theorem consume_empty {s t : Store} {p : Place} (put : s.put p none = some t)
    (empty : s.root? r = none) : t.root? r = none := by
  obtain ⟨q, path⟩ := p
  cases path with
  | nil =>
    change some (s.setRoot q none) = some t at put
    cases put
    by_cases eq : r = q
    · subst q
      exact Store.root?_setRoot_self _ _ _
    · exact (Store.root?_setRoot_other s none eq).trans empty
  | cons i rest =>
    obtain ⟨_, _, _, _, got, _, rfl⟩ := StateProof.put_part put
    have ne : r ≠ q := by
      intro eq
      subst q
      rw [empty] at got
      cases got
    exact (Store.root?_setRoot_other s _ ne).trans empty

private theorem operand_empty {act : Act σ} {v : SValuation} (op : outsideOperand act = false)
    (taken : ActTaken σ st v a b act) (empty : a.store.root? r = none) :
    b.store.root? r = none := by
  by_cases still : leavesStore act = true
  · have within : crosses act = false := by cases act <;> first | rfl | cases op
    rw [act_store taken still within]
    exact empty
  · cases act with
    | write root path w ver =>
      cases w with
      | consumed =>
        obtain ⟨p, h, _, _, gives, put, _⟩ := taken
        obtain rfl : h = none := gives
        exact consume_empty put empty
      | value | effect => cases path <;> cases op
    | through => cases op
    | declare => cases op
    | _ => exact absurd rfl still

theorem operands_keep_empty {acts : List (Act σ)} {inputs out : SValuation → Prop}
    (taken : ActsTaken σ st acts a b inputs out) (ops : OperandActs acts)
    (admitted : ∃ v, out v ∧ CoversUnder σ (st.applyAll acts) b v)
    (empty : a.store.root? r = none) : b.store.root? r = none := by
  induction taken with
  | nil => exact empty
  | cons st act acts a mid last prior out here rest ih =>
    obtain ⟨⟨_, from_, _⟩, _⟩ := acts_back rest admitted
    obtain ⟨v, holds, covers, _⟩ := fromAct_keeps from_
    obtain ⟨_, _, step⟩ := here v holds covers
    exact ih (fun x mem => ops x (List.mem_cons_of_mem _ mem)) admitted
      (operand_empty (ops act List.mem_cons_self) step empty)
  | known st act acts a mid last prior x h out _ here rest ih =>
    obtain ⟨⟨_, from_, _⟩, _⟩ := acts_back rest admitted
    obtain ⟨v, holds, covers, _⟩ := fromAct_keeps from_.1
    obtain ⟨_, _, step, _⟩ := here v holds covers
    exact ih (fun y mem => ops y (List.mem_cons_of_mem _ mem)) admitted
      (operand_empty (ops act List.mem_cons_self) step empty)

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {past : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt}

theorem projected_at_machine (runs : RunsAt w permits src env start received m)
    (active : EvaluatingFrame m s f) (name : String) :
    m.store.root? (.binding f.readAct ("%" ++ name ++ " base")) = none := by
  have present : m.ended = none ∧ ∃ strand, m.strand? s = some strand ∧ f ∈ strand.frames := by
    rcases active with ready | ⟨live, strand, callers, _, _, _, _, found, _, _, frames⟩
    · obtain ⟨live, strand, found, _, _, _, callers, frames⟩ := ready
      exact ⟨live, strand, found, by rw [frames]; exact List.mem_cons_self⟩
    · exact ⟨live, strand, found, by rw [frames]; exact List.mem_cons_self⟩
  obtain ⟨live, strand, found, frame⟩ := present
  rw [Others.read_own runs.toLandsAt found frame]
  exact noPercentHeld (R := (w.realized src env start received).run)
    (rowEventsAgree_of_shared rowEventsAgreeShared fun _ _ _ _ _ R => allAgree_of_agreeing returnAgrees R)
    (fun m' reach' => (allAgree_of_agreeing returnAgrees _ m' reach').agree)
    runs.source live (List.mem_of_find?_eq_some found) frame (projected_binding name).1

theorem edge_keep_empty {initial : State (R.setting src)} {entry : ArrivalAt (R.setting src)}
    {inputs : SValuation → Prop} (reads : R.Reads src)
    (origin : EdgeFrom R src m past s f initial entry inputs) (admitted : ∃ u, inputs u)
    (empty : m.store.root? r = none) : entry.store.root? r = none := by
  cases origin with
  | point => exact empty
  | called _ _ _ _ _ _ _ _ _ _ _ into _ _ taken _ _ _ =>
    obtain ⟨_, fromCall⟩ := admitted
    obtain ⟨v, held, covers, _⟩ := fromCall.1
    exact operands_keep_empty taken (WaysKept.call_operands reads into).operands ⟨v, held, covers⟩ empty

/-- A projection reached after operands only, starting either at the
point or at its continuation. No condition on later uses is needed. -/
theorem projected_after_operands (runs : RunsAt w permits src env start received m)
    (active : EvaluatingFrame m s f) (name : String)
    {initial : State (R.setting src)} {entry cut : ArrivalAt (R.setting src)}
    {inputs out : SValuation → Prop} {before : List (Act (R.setting src))}
    (origin : EdgeFrom R src m past s f initial entry inputs)
    (taken : ActsTaken (R.setting src) initial before entry cut inputs out)
    (ops : OperandActs before)
    (admitted : ∃ v, out v ∧ CoversUnder (R.setting src) (initial.applyAll before) cut v) :
    cut.store.root? (.binding f.readAct ("%" ++ name ++ " base")) = none := by
  obtain ⟨u, held, _⟩ := (acts_back taken admitted).1
  exact operands_keep_empty taken ops admitted
    (edge_keep_empty runs.reads origin ⟨u, held⟩ (projected_at_machine runs active name))

end Kernel.DescribeProof
