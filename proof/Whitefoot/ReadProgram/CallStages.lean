module

public import Whitefoot.ArgumentOffsets
public import Whitefoot.DescribeProof.EntryCalls
public import Whitefoot.TreeEquality

/-! # Which return item a recovered call evaluates -/

@[expose] public section

namespace Kernel

private theorem held_item {prm : RowParams} {src : Source} {f : SourceFn} {pos : SPos}
    {s e : Tree} {es : List Tree} {i : Nat} {m : PartMove}
    (here : stmtAt f.body pos = some s)
    (start : listStage? prm src f.name s.stmt 0 = some (es, 0, false))
    (item : es[i]? = some e)
    (mem : (some (21 + 2 * i), m) ∈ heldRows prm src f pos) :
    partMove? (scopeAt f pos) (.node "return_stmt" [e]) = some m := by
  simp only [heldRows, here, start] at mem
  obtain ⟨k, _, found⟩ := List.mem_filterMap.mp mem
  obtain ⟨original, atK, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨move, moved, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨phase, same⟩ := Prod.mk.inj (Option.some.inj found)
  have index : k = i := by
    have eq := Option.some.inj phase
    omega
  subst k
  rw [item] at atK
  cases atK
  cases same
  exact moved

/-- A plain item is evaluated on its first row. A held item is evaluated
only on its second row, which must restore the exact original tree. -/
theorem written_list_call {prm : RowParams} {src : Source} {f : SourceFn} {pos : SPos}
    {s expr written : Tree} {es : List Tree} {ph : Nat}
    (here : stmtAt f.body pos = some s)
    (start : listStage? prm src f.name s.stmt 0 = some (es, 0, false))
    (found : writtenCallAt prm src f pos ph expr = some written) :
    ∃ i : Nat, ∃ second, listStage? prm src f.name s.stmt ph = some (es, i, second) ∧
      es[i]? = some written ∧ ph ≠ 17 ∧
      ((second = false ∧ ph = (if i == 0 then 0 else 20 + 2 * i) ∧
        partMove? (scopeAt f pos) (.node "return_stmt" [written]) = none ∧ expr = written) ∨
       (second = true ∧ ph = 21 + 2 * i ∧ ∃ m,
        partMove? (scopeAt f pos) (.node "return_stmt" [written]) = some m ∧
        rowExprs m.stmt = [expr] ∧ m.written expr = written)) := by
  unfold writtenCallAt at found
  rw [here] at found
  obtain ⟨_, first, found⟩ := Option.bind_eq_some_iff.mp found
  cases first
  obtain ⟨⟨original, stage⟩, source, found⟩ := Option.bind_eq_some_iff.mp found
  unfold writtenSource at source
  rw [start] at source
  obtain ⟨⟨xs,i,second⟩, active, source⟩ := Option.bind_eq_some_iff.mp source
  have same := (DescribeProof.EntryCalls.stage_facts active).2.1.trans
    (DescribeProof.EntryCalls.stage_facts start).2.1.symm
  subst xs
  obtain ⟨e, item, source⟩ := Option.bind_eq_some_iff.mp source
  dsimp only at source
  obtain ⟨phase, eq⟩ := Option.ite_none_right_eq_some.mp source
  cases eq
  have prod : e.prod = "expr" := by
    have inside := List.mem_of_getElem? item
    rw [(DescribeProof.EntryCalls.stage_facts start).2.1] at inside
    exact eq_of_beq (List.mem_filter.mp inside).2
  have one : rowExprs (.node "return_stmt" [e]) = [e] := by
    change [e].filter (·.prod == "expr") = [e]
    simp [prod]
  dsimp only at found
  simp only [one] at found
  obtain ⟨evaluated, sameWritten⟩ := Option.ite_none_right_eq_some.mp found
  cases sameWritten
  have time := eq_of_beq phase
  have firstRow : (if i == 0 then 0 else 20 + 2 * i) ≠ 21 + 2 * i := by split <;> omega
  refine ⟨i, second, active, item, ?_, ?_⟩
  · cases second <;> simp only [Bool.false_eq_true, ↓reduceIte] at time <;> first | omega | (split at time <;> omega)
  · unfold evaluatesWritten at evaluated
    split at evaluated
    · rename_i plain
      obtain ⟨check, sameTree⟩ := Bool.and_eq_true.mp evaluated
      obtain ⟨different, _⟩ := Bool.and_eq_true.mp check
      have ne : ph ≠ 21 + 2 * i := by simpa using different
      cases second
      · exact .inl ⟨rfl, time, plain, (sameTree_eq sameTree).symm⟩
      · exact absurd time ne
    · rename_i m moved
      obtain ⟨atPhase, test⟩ := Bool.and_eq_true.mp evaluated
      have when_ : ph = 21 + 2 * i := eq_of_beq atPhase
      have yes : second = true := by
        cases second
        · exact (firstRow (time.symm.trans when_)).elim
        · rfl
      cases got : (heldRows prm src f pos).find? (fun row => row.1 == some (21 + 2 * i)) with
      | none => rw [got] at test; contradiction
      | some row =>
        rw [got] at test
        obtain ⟨key, part⟩ := row
        have checked := List.find?_some got
        have keyEq : key = some (21 + 2 * i) := eq_of_beq checked
        subst key
        have move := held_item here start item (List.mem_of_find?_eq_some got)
        rw [moved] at move
        cases move
        simp only [Option.any_some] at test
        split at test <;> try contradiction
        rename_i generated single
        obtain ⟨sameExpr, restored⟩ := Bool.and_eq_true.mp test
        cases sameTree_eq sameExpr
        exact .inr ⟨yes, when_, m, moved, single, sameTree_eq restored⟩

end Kernel
