module

public import Whitefoot.ArgumentOffsets
public import Whitefoot.DescribeProof.EntryCalls
public import Whitefoot.DescribeProof.Expressions.StageRows
public import Whitefoot.DescribeProof.Forms.TupleNames
public import Whitefoot.DescribeProof.ListLanding
public import Whitefoot.DescribeProof.RootTypes.Wants
public import Whitefoot.TreeEquality

/-! # Which return item a recovered call evaluates -/

@[expose] public section

namespace Kernel

/-- An item that holds operands is evaluated on its second row. -/
private theorem moved_produces {scope : List (String × String)} {i : Nat} {e : Tree} {m : PartMove}
    (moved : partMove? scope (.node "return_stmt" [e]) = some m) : (listedItem scope i e).produces = 21 + 2 * i := by
  simp only [ListedItem.produces, ListedItem.resume, listedItem, moved, Option.isSome_some, ↓reduceIte] <;> omega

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
    have eq : (listedItem (scopeAt f pos) k original).produces = 21 + 2 * i := Option.some.inj phase
    rw [moved_produces moved] at eq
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
  obtain ⟨phase, eq⟩ := Option.ite_none_right_eq_some.mp source
  cases eq
  have prod : e.prod = "expr" := by
    have inside := List.mem_of_getElem? item
    rw [(DescribeProof.EntryCalls.stage_facts start).2.1] at inside
    have valid := (List.mem_filter.mp inside).2
    exact eq_of_beq valid
  have one : rowExprs (.node "return_stmt" [e]) = [e] := by
    change [e].filter (·.prod == "expr") = [e]
    simp [prod]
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
      obtain ⟨check, sameTree⟩ := Bool.and_eq_true_iff.mp evaluated
      obtain ⟨different, _⟩ := Bool.and_eq_true_iff.mp check
      have ne : ph ≠ 21 + 2 * i := by simpa using different
      cases second
      · exact .inl ⟨rfl, time, plain, (sameTree_eq sameTree).symm⟩
      · exact absurd time ne
    · rename_i m moved
      obtain ⟨atPhase, test⟩ := Bool.and_eq_true_iff.mp evaluated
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
        have identical : m = part := Option.some.inj move
        subst part
        simp only [Option.any_some] at test
        split at test <;> try contradiction
        rename_i generated single
        obtain ⟨sameExpr, restored⟩ := Bool.and_eq_true_iff.mp test
        cases sameTree_eq sameExpr
        exact .inr ⟨yes, when_, m, moved, single, sameTree_eq restored⟩

/-- The expression selected by the row and the expression recovered
from the source have the same result ordinal, even if two items are
calls of the same function with equal arguments. -/
theorem written_list_evaluation {prm : RowParams} {src : Source} {f : SourceFn} {pos : SPos}
    {s expr written : Tree} {es : List Tree} {ph i : Nat} {second : Bool}
    (here : stmtAt f.body pos = some s)
    (start : listStage? prm src f.name s.stmt 0 = some (es, 0, false))
    (stage : listStage? prm src f.name s.stmt ph = some (es, i, second))
    (found : writtenCallAt prm src f pos ph expr = some written) :
    es[i]? = some written ∧
    DescribeProof.listedExpr (scopeAt f pos) es i second = some expr := by
  obtain ⟨k, resumed, active, item, _, how⟩ := written_list_call here start found
  rw [stage] at active
  cases active
  refine ⟨item, ?_⟩
  unfold DescribeProof.listedExpr
  rw [item, Option.bind_some]
  dsimp only [listedItem]
  rcases how with ⟨rfl, _, plain, rfl⟩ | ⟨rfl, _, m, held, row, _⟩
  · rw [plain]
  · rw [held]
    change some ((rowExprs m.stmt).headD written) = some expr
    rw [row]
    rfl

/-- Collection has no operand. This applies even when the whole
statement would have a part move outside a result list. -/
theorem collection_no_call {prm : RowParams} {src : Source} {f : SourceFn} {pos : SPos}
    {s : Tree} {es : List Tree} (here : stmtAt f.body pos = some s)
    (start : listStage? prm src f.name s.stmt 0 = some (es, 0, false)) (expr : Tree) :
    writtenCallAt prm src f pos 17 expr = none := by
  cases found : writtenCallAt prm src f pos 17 expr with
  | none => rfl
  | some written =>
    obtain ⟨_, _, _, _, ne, _⟩ := written_list_call here start found
    exact (ne rfl).elim

/-- A saving row cannot serve as the evaluation row of the next
item, even if both expressions read the same offsets. -/
theorem saving_no_call {prm : RowParams} {src : Source} {f : SourceFn} {pos : SPos}
    {s e : Tree} {es : List Tree} {ph i : Nat} {m : PartMove}
    (here : stmtAt f.body pos = some s)
    (start : listStage? prm src f.name s.stmt 0 = some (es, 0, false))
    (saving : listStage? prm src f.name s.stmt ph = some (es, i, false))
    (item : es[i]? = some e)
    (held : partMove? (scopeAt f pos) (.node "return_stmt" [e]) = some m) (expr : Tree) :
    writtenCallAt prm src f pos ph expr = none := by
  cases found : writtenCallAt prm src f pos ph expr with
  | none => rfl
  | some written =>
    obtain ⟨k, second, active, atK, _, cases_⟩ := written_list_call here start found
    rw [saving] at active
    cases active
    rw [item] at atK
    cases atK
    rcases cases_ with ⟨_, _, plain, _⟩ | ⟨bad, _⟩
    · rw [held] at plain
      cases plain
    · cases bad

private theorem held_lookup {prm : RowParams} {src : Source} {f : SourceFn} {pos : SPos}
    {s e : Tree} {es : List Tree} {i : Nat} {m : PartMove}
    (here : stmtAt f.body pos = some s)
    (start : listStage? prm src f.name s.stmt 0 = some (es, 0, false))
    (item : es[i]? = some e)
    (held : partMove? (scopeAt f pos) (.node "return_stmt" [e]) = some m) :
    (heldRows prm src f pos).find? (fun row => row.1 == some (21 + 2 * i)) =
      some (some (21 + 2 * i), m) := by
  cases got : (heldRows prm src f pos).find? (fun row => row.1 == some (21 + 2 * i)) with
  | none =>
    have mem : (some (21 + 2 * i), m) ∈ heldRows prm src f pos := by
      simp only [heldRows, here, start]
      refine List.mem_filterMap.mpr ⟨i, List.mem_range.mpr (List.getElem?_eq_some_iff.mp item).1, ?_⟩
      change (es[i]?.bind fun e => (listedItem (scopeAt f pos) i e).move?.bind fun m =>
        some (some (listedItem (scopeAt f pos) i e).produces, m)) = _
      rw [item, Option.bind_some, show (listedItem (scopeAt f pos) i e).move? = some m from held,
        Option.bind_some, moved_produces held]
    apply False.elim
    apply List.find?_eq_none.mp got _ mem
    simp
  | some row =>
    obtain ⟨key, part⟩ := row
    have checked := List.find?_some got
    have keyEq : key = some (21 + 2 * i) := eq_of_beq checked
    subst key
    have move := held_item here start item (List.mem_of_find?_eq_some got)
    rw [held] at move
    cases move
    rfl

open DescribeProof DescribeProof.Formed

/-- On a live evaluation edge the source reading succeeds for the actual
expression of the row. Neither a phase equation nor a successful lookup
of the held operands is required from the caller. -/
theorem live_list_written {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
    {src : Source} {bound : List (String × Owned)} {f : SourceFn} {pt : SourcePt}
    {s expr : Tree} {es : List Tree} {i : Nat} {second : Bool} {ed : SymEdge σ}
    (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
    (live : ed ∈ liveEdges prm sp src f) (source : ed.src = pt)
    (here : stmtAt f.body pt.pos = some s)
    (stage : listStage? prm src f.name s.stmt pt.phase = some (es, i, second))
    (listed : listedExpr (scopeAt f pt.pos) es i second = some expr) :
    ∃ written, es[i]? = some written ∧ writtenCallAt prm src f pt.pos pt.phase expr = some written := by
  have facts := EntryCalls.stage_facts stage
  have start : listStage? prm src f.name s.stmt 0 = some (es, 0, false) := by
    have active := facts.2.2.2
    rw [facts.2.1]
    rw [listStage_eq] at active ⊢
    rw [ite_eq_left (beq_iff_eq.mpr facts.1)] at active ⊢
    dsimp only at active ⊢
    split at active
    · rename_i many
      rw [ite_eq_left many]
      rfl
    · exact (active rfl).elim
  have eval := listed
  unfold listedExpr at eval
  obtain ⟨e, item, eval⟩ := Option.bind_eq_some_iff.mp eval
  dsimp only [listedItem, ListedItem.evaluated] at eval
  have time := CallLanding.listed_phase live source here stage listed item
  dsimp only [listedItem, ListedItem.produces, ListedItem.resume] at time
  have written := RootTypes.row_written (RootTypes.root_of (RootTypes.stmt_derived reads hf here))
    (e := e) (by rw [SourceStarts.return_rows facts.1, ← facts.2.1]; exact List.mem_of_getElem? item)
  have one : rowExprs (.node "return_stmt" [e]) = [e] := by
    change [e].filter (·.prod == "expr") = [e]
    simp [written.prod]
  refine ⟨e, item, ?_⟩
  cases move : partMove? (scopeAt f pt.pos) (.node "return_stmt" [e]) with
  | none =>
    rw [move] at eval
    cases eval
    have phase : pt.phase = (if i == 0 then 0 else 20 + 2 * i) := by
      simpa [move] using time.symm
    have plain : second = false := by
      by_cases zero : i = 0
      · exact (RootTypes.stage_return stage).2.2 (by simp [phase, zero])
      have large : 20 ≤ pt.phase := by simp [phase, zero]
      have parity : ((pt.phase - 20) % 2 == 1) = second :=
        congrArg (fun a => a.2.2) (Option.some.inj (((RootTypes.stage_next stage).2 _ large).symm.trans stage))
      rw [← parity]
      have even : (pt.phase - 20) % 2 ≠ 1 := by
        simp [zero] at phase
        omega
      simpa using even
    have ne : pt.phase ≠ 21 + 2 * i := by split at phase <;> omega
    subst second
    have original : writtenSource prm src f.name s.stmt pt.phase =
        some (.node "return_stmt" [expr], some (21 + 2 * i)) := by
      simp [writtenSource, start, stage, item]
      simpa using phase
    simp [writtenCallAt, here, original, one, evaluatesWritten, move, ne, sameTree_self]
  | some m =>
    rw [move] at eval
    cases second
    · cases eval
    cases eval
    have phase : pt.phase = 21 + 2 * i := by
      simp only [move, Option.isSome_some, ↓reduceIte] at time
      omega
    obtain ⟨single, back⟩ := CallPoints.moved_returned written move
    have lookup := held_lookup here start item move
    have original : writtenSource prm src f.name s.stmt pt.phase =
        some (.node "return_stmt" [e], some (21 + 2 * i)) := by
      simp [writtenSource, start, stage, item]
      exact phase
    generalize (rowExprs m.stmt).headD e = generated at single back ⊢
    simp [writtenCallAt, here, original, one]
    simp [evaluatesWritten, move, phase, lookup, single, back, sameTree_self]

/-- The declaration depends on the marker and callee, never on the
labels filled in by callOf or the operands discarded by its zip. -/
private theorem declaration_back {m : PartMove} (atoms : RootTypes.HeldAtoms m.held)
    (prm : RowParams) (src : Source) (caller : String) (ck : List Tree) :
    operandDeclaration prm src caller (.node "expr" [.node "call" (ck.map m.written)]) =
      operandDeclaration prm src caller (.node "expr" [.node "call" ck]) := by
  unfold operandDeclaration
  rw [FormsProof.instance_is, FormsProof.instance_is]
  simp only [callOf, Tree.kids, RootTypes.leaf_back atoms, RootTypes.resolve_written atoms,
    RootTypes.instance_written atoms]
  cases (hasLeaf ck "musttail" || hasLeaf ck "spawn") with
  | true => rfl
  | false =>
    cases resolveCall prm src (.node "call" ck) with
    | function name =>
      dsimp only [Bool.false_eq_true, ↓reduceIte]
      cases src.fn? name <;> rfl
    | external _ => cases instanceAt prm caller (.node "call" ck) <;> rfl
    | _ => rfl

/-- Restore the arguments of a live unmarked call, including any erroneous
or missing labels. The callee lookup preserves the entire child, so the
first token used for an external instance is unchanged too. -/
theorem live_list_operands {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
    {src : Source} {bound : List (String × Owned)} {f : SourceFn} {pt : SourcePt}
    {s : Tree} {ck es : List Tree} {i : Nat} {second : Bool} {ed : SymEdge σ}
    (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
    (live : ed ∈ liveEdges prm sp src f) (source : ed.src = pt)
    (here : stmtAt f.body pt.pos = some s)
    (stage : listStage? prm src f.name s.stmt pt.phase = some (es, i, second))
    (listed : listedExpr (scopeAt f pt.pos) es i second = some (.node "expr" [.node "call" ck])) :
    let expr := Tree.node "expr" [.node "call" ck]
    ∃ original : List Tree, ∃ restore : Tree → Tree,
      let written := Tree.node "expr" [.node "call" original]
      es[i]? = some written ∧ writtenCallAt prm src f pt.pos pt.phase expr = some written ∧
      original.find? (·.prod == "callee") = ck.find? (·.prod == "callee") ∧
      operandDeclaration prm src f.name written = operandDeclaration prm src f.name expr ∧
      callArgs original = (callArgs ck).map (fun p => (p.1, restore p.2)) ∧
      ((restore = id ∧ partMove? (scopeAt f pt.pos) (.node "return_stmt" [written]) = none) ∨
       ∃ m, partMove? (scopeAt f pt.pos) (.node "return_stmt" [written]) = some m ∧
        RootTypes.Numbered m.held ∧ restore = m.written ∧ m.written expr = written) := by
  obtain ⟨e, item, found⟩ := live_list_written reads hf live source here stage listed
  unfold listedExpr at listed
  rw [item, Option.bind_some] at listed
  dsimp only [listedItem] at listed
  cases move : partMove? (scopeAt f pt.pos) (.node "return_stmt" [e]) with
  | none =>
    rw [move] at listed
    cases listed
    exact ⟨ck, id, item, found, rfl, rfl, by simp, .inl ⟨rfl, move⟩⟩
  | some m =>
    rw [move] at listed
    cases second
    · cases listed
    have generated : (rowExprs m.stmt).headD e = .node "expr" [.node "call" ck] :=
      Option.some.inj listed
    have facts := EntryCalls.stage_facts stage
    have written := RootTypes.row_written (RootTypes.root_of (RootTypes.stmt_derived reads hf here))
      (e := e) (by rw [SourceStarts.return_rows facts.1, ← facts.2.1]; exact List.mem_of_getElem? item)
    have numbered : RootTypes.Numbered m.held := by
      refine (RootTypes.partMove_restored move ?_).1
      intro a ha
      rw [SourceStarts.return_rows rfl] at ha
      have mem : a ∈ [e] := (List.mem_filter.mp ha).1
      rw [List.mem_singleton.mp mem]
      exact written
    have back := (CallPoints.moved_returned written move).2
    rw [generated] at back
    have held := RootTypes.stage_held here stage
    rw [item, Option.bind_some, move] at held
    have atoms : RootTypes.HeldAtoms m.held := by
      intro x hx
      have all := RootTypes.held_reads (RootTypes.body_derived reads hf) here
        (by rw [held]; exact List.mem_cons_self) x hx
      exact ⟨all.1, all.2.1⟩
    have original := back
    rw [RootTypes.written_node (by decide) (by decide), List.map_cons, List.map_nil,
      RootTypes.written_node (by decide) (by decide)] at original
    rw [← original] at item found move back
    exact ⟨ck.map m.written, m.written, item, found, RootTypes.callee_written atoms ck,
      declaration_back atoms prm src f.name ck, args_back atoms ck, .inr ⟨m, move, numbered, rfl, back⟩⟩

/-- Compute the source reading from the evaluation row. The declaration
and count are checked on the row, while resolution sees the original
operands, including their token positions. -/
theorem live_list_sourceReads {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
    {src : Source} {bound : List (String × Owned)} {f : SourceFn} {pt : SourcePt}
    {s : Tree} {ck es : List Tree} {i : Nat} {second : Bool} {ed : SymEdge σ}
    (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
    (live : ed ∈ liveEdges prm sp src f) (source : ed.src = pt)
    (here : stmtAt f.body pt.pos = some s)
    (stage : listStage? prm src f.name s.stmt pt.phase = some (es, i, second))
    (listed : listedExpr (scopeAt f pt.pos) es i second = some (.node "expr" [.node "call" ck])) :
    let expr := Tree.node "expr" [.node "call" ck]
    ∃ original : List Tree, ∃ restore : Tree → Tree,
      es[i]? = some (.node "expr" [.node "call" original]) ∧
      callArgs original = (callArgs ck).map (fun p => (p.1, restore p.2)) ∧
      ∀ path callee, sourceReads path prm src f pt.pos pt.phase expr callee =
        (do
          let (name, params) ← operandDeclaration prm src f.name expr
          if name == callee && (callArgs ck).length == params.length then
            resolvedReads path ((callArgs ck).map fun p => restore p.2)
          else none) := by
  obtain ⟨original, restore, item, found, _, decl, args, _⟩ :=
    live_list_operands reads hf live source here stage listed
  refine ⟨original, restore, item, args, ?_⟩
  intro path callee
  unfold sourceReads
  rw [found]
  cases h : operandDeclaration prm src f.name (.node "expr" [.node "call" ck]) with
  | none =>
    rw [h] at decl
    simp [writtenArguments, decl]
  | some pair =>
    obtain ⟨name, params⟩ := pair
    rw [h] at decl
    simp [writtenArguments, decl, Tree.kids, args]
    split
    · change resolvedReads path ((callArgs original).map Prod.snd) = _
      rw [args, List.map_map]
      rfl
    · rfl

end Kernel
