module

public import Whitefoot.CopyNames
public import Whitefoot.DescribeProof.OwnWriteApart
public import Whitefoot.DescribeProof.Expressions.Operands
public import Whitefoot.DescribeProof.Expressions.RunParent
public import Whitefoot.DescribeProof.Expressions.LengthCounts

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

/-- Only a whole-root installation can fill a vacant binding. -/
theorem put_keeps_vacancy {s t : Store} {p : Place} {h : Option Held} (put : s.put p h = some t)
    (apart : p.path = [] → p.root = r → h = none)
    (empty : s.root? r = none) : t.root? r = none := by
  obtain ⟨q, path⟩ := p
  cases path with
  | nil =>
    change some (s.setRoot q h) = some t at put
    cases put
    by_cases eq : r = q
    · subst q
      exact (Store.root?_setRoot_self s r h).trans (apart rfl rfl)
    · exact (Store.root?_setRoot_other s h eq).trans empty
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
        exact put_keeps_vacancy put (fun _ _ => rfl) empty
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
  {m : Machine SourcePt} {past : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt}

section Installations

variable {fn : SourceFn} {name root : String} {S : State (R.setting src)}
  {from_ to_ : ArrivalAt (R.setting src)} {v : SValuation}

/-- Keep the symbolic phase of the transfer, including continuations. -/
theorem projected_root_names (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) (mem : fn ∈ (R.source src).fns) (here : f.point.fn = fn.name)
    {acts : List (Act (R.setting src))} {held : SValuation → Prop}
    (edge : OnEdge R src m past s f acts S from_ held) :
    ∀ z ver, S.rootVer z = some ver →
      RootTypes.Named (R.params src) (R.source src) fn f.point.pos (SPt.of f.point).phase z := by
  obtain ⟨initial, _, before, after, _, transfer, rfl, _⟩ := edge
  exact (RootTypes.roots_named R src accepts reads laws mem).2 (SPt.of f.point) initial _
    before (acts ++ after) transfer here (List.append_assoc before acts after)

/-- Actual roots in a transfer are parameters, position-qualified
bindings or referents. The reserved base has none of these forms. -/
theorem projected_not_named (reads : R.Reads src) (mem : fn ∈ (R.source src).fns)
    {pos : SPos} {phase : Nat}
    (named : RootTypes.Named (R.params src) (R.source src) fn pos phase root) :
    root ≠ "%" ++ name ++ " base" := by
  intro eq
  subst root
  have suffix : ("%" ++ name ++ " base").toList.getLast? = some 'e' := by
    rw [String.toList_append, show " base".toList = [' ', 'b', 'a', 's'] ++ ['e'] by decide,
      ← List.append_assoc, List.getLast?_concat]
  have apart : ∀ x q, "%" ++ name ++ " base" ≠ binderName x q := by
    intro x q same
    obtain ⟨u, closed⟩ := position_closed q
    have last : (binderName x q).toList.getLast? = some ']' := by
      rw [binderName, String.toList_append, closed, ← List.append_assoc, List.getLast?_concat]
    rw [same, last] at suffix
    exact (by decide : some ']' ≠ some 'e') suffix
  rcases named with bind | ⟨y, same⟩ | ⟨_, _, _, same⟩ | ⟨_, _, _, _, same⟩
  · rcases RootTypes.binding_root reads mem bind with param | ⟨_, _, same, _⟩
    · refine RootTypes.param_char reads mem param (c := '%') (by decide) ?_
      rw [String.toList_append, String.toList_append]
      exact List.mem_append_left _ (List.mem_append_left _ (by decide))
    · exact apart _ _ same
  · have last : (referentName y).toList.getLast? = some '^' := by
      rw [referentName, String.toList_append, show "^".toList = ['^'] by decide, List.getLast?_concat]
    rw [same, last] at suffix
    exact (by decide : some '^' ≠ some 'e') suffix
  · exact apart _ _ same
  · exact apart _ _ same

/-- A declaration must use the placement already present for its
own name. Check the name in the state just after the declaration. -/
theorem declaration_keeps_projected (reads : R.Reads src) (mem : fn ∈ (R.source src).fns)
    (placed : RootsPlaced R src m past s f from_) (own : referentBinding root = none)
    {x y ver : String} (formed : (Act.declare x root y ver).formedIn S = true)
    (taken : ActTaken (R.setting src) S v from_ to_ (.declare x root y ver))
    (named : ∀ z t, (S.perform (.declare x root y ver)).rootVer z = some t →
      RootTypes.Named (R.params src) (R.source src) fn f.point.pos (SPt.of f.point).phase z)
    (empty : from_.store.root? (.binding f.readAct ("%" ++ name ++ " base")) = none) :
    to_.store.root? (.binding f.readAct ("%" ++ name ++ " base")) = none := by
  obtain ⟨_, _, _, roots, _⟩ := StateProof.declare_state formed
  have bound := named root ver (by rw [State.rootVer, roots]; simp)
  obtain ⟨p, _, put, _, _, _, _, _, _, _, _, same⟩ := taken
  refine put_keeps_vacancy put ?_ empty
  intro _ eq
  rw [same _ (OwnWriteApart.value_place placed own)] at eq
  exact (projected_not_named reads mem bound (Root.binding.inj eq).2).elim

/-- For either kind of write, use the selected root's placement.
A write to a proper subplace requires an already occupied root. -/
theorem write_keeps_projected (reads : R.Reads src) (mem : fn ∈ (R.source src).fns)
    (laws : StateLaws (R.setting src)) (wf : S.WellFormed = true)
    (cover : CoversUnder (R.setting src) S from_ v)
    (placed : RootsPlaced R src m past s f from_) (own : referentBinding root = none)
    {act : Act (R.setting src)} (formed : act.formedIn S = true) {p : Place} {h : Option Held}
    (at_ : WrittenAt S v from_ p h act) (into : OwnWriteApart.WritesInto S v root act)
    {t : Store} (put : from_.store.put p h = some t)
    (named : ∀ z ver, S.rootVer z = some ver →
      RootTypes.Named (R.params src) (R.source src) fn f.point.pos (SPt.of f.point).phase z)
    (empty : from_.store.root? (.binding f.readAct ("%" ++ name ++ " base")) = none) :
    t.root? (.binding f.readAct ("%" ++ name ++ " base")) = none := by
  obtain ⟨ver, q, _, version, place, same⟩ := OwnWriteApart.written_root laws wf cover formed at_ into put
  cases Option.some.inj (place.symm.trans (OwnWriteApart.value_place placed own))
  refine put_keeps_vacancy put ?_ empty
  intro _ eq
  exact (projected_not_named reads mem (named root ver version) (Root.binding.inj (same.symm.trans eq)).2).elim

end Installations

theorem edge_keep_empty {initial : State (R.setting src)} {entry : ArrivalAt (R.setting src)}
    {inputs : SValuation → Prop} (reads : R.Reads src)
    (origin : EdgeFrom R src m past s f initial entry inputs) (admitted : ∃ u, inputs u)
    (empty : m.store.root? r = none) : entry.store.root? r = none := by
  cases origin with
  | point => exact empty
  | called _ _ _ _ _ _ _ _ _ _ _ into _ _ taken _ _ _ =>
    obtain ⟨_, fromCall⟩ := admitted
    obtain ⟨v, held, covers, _⟩ := fromCall.1
    have kept := operands_keep_empty (a := R.reading src m past s f) (r := r) taken (WaysKept.call_operands reads into).operands ⟨v, held, covers⟩ empty
    exact kept

/-- A projection reached after operands only, starting either at the
point or at its continuation. No condition on later uses is needed. -/
theorem OperandPremises.projected_after_operands {Q : Type} {E : Prop}
    {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)}
    {q : SPos} {written : Tree → Tree}
    (given : OperandPremises env start received m past s f K fn rd q written) (name : String)
    {initial : State (R.setting src)} {entry cut : ArrivalAt (R.setting src)}
    {inputs out : SValuation → Prop} {before : List (Act (R.setting src))}
    (origin : EdgeFrom R src m past s f initial entry inputs)
    (taken : ActsTaken (R.setting src) initial before entry cut inputs out)
    (ops : OperandActs before)
    (admitted : ∃ v, out v ∧ CoversUnder (R.setting src) (initial.applyAll before) cut v) :
    cut.store.root? (.binding f.readAct ("%" ++ name ++ " base")) = none := by
  obtain ⟨u, held, _⟩ := (acts_back taken admitted).1
  obtain ⟨_, _, prem⟩ := given.premises
  exact operands_keep_empty taken ops admitted
    (edge_keep_empty prem.reads origin ⟨u, held⟩ (given.projectedEmpty name))

end Kernel.DescribeProof
