module

public import Whitefoot.DescribeProof.Forms.Returning.SecondApart
public import Whitefoot.DescribeProof.Forms.Returning.SecondPlain

/-!
# Dispatch on a held expression (#2124)

A non-calling taking opening of one expression is a match or a nested
conditional. The second row tests the rewritten expression and uses the
arms of the original statement.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.Formed DescribeProof.RootTypes

private theorem second_test {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
    {src : Source} {caller : String} {t c : Tree}
    (opening : openingGroup prm sp src caller t = .taking)
    (kids : RowKids c t) (runs : RunsHere prm src caller c)
    (declared : declaredCall? prm sp src caller c = none) :
    (IsMatch t ∧ testKind? t = some "match_stmt" ∧
      ((valueForm? t).getD t).kids.find? (·.prod == "expr") = some c) ∨
    (t.prod = "value_if" ∧ testKind? t = some "if_stmt") := by
  obtain ⟨_, ret, passed, calls | ⟨_, other, lets⟩⟩ := taking_opening opening
  · obtain ⟨e, mem, call⟩ := calls
    rw [kids.rows] at mem
    obtain rfl := List.mem_singleton.1 mem
    exact absurd call (by simp [CallsAny, runs.call, runs.library, declared])
  have kinds : t.prod = "let_stmt" ∧ formOf t = none ∨ t.prod = "match_stmt" ∨ t.prod = "value_if" := by
    cases kids with
    | bare => simp [Tree.prod] at other
    | sets => simp [Tree.prod] at other
    | gives => simp [Tree.prod] at other
    | returns => exact absurd rfl ret
    | lets _ _ _ _ _ _ _ form => exact .inl ⟨rfl, form⟩
    | tests p ks among _ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at among
      rcases among with rfl | is
      · simp [Tree.prod] at other
      · exact .inr is
  have test : (IsMatch t ∧ testKind? t = some "match_stmt") ∨
      (t.prod = "value_if" ∧ testKind? t = some "if_stmt") := by
    rcases kinds with ⟨kind, form⟩ | kind | kind
    · obtain ⟨v, value, ne⟩ := lets kind form
      have found : t.kids.find? (fun k => k.prod == "value_if" || k.prod == "value_match") = some v := by
        simpa [valueForm?, kind] using value
      have right : v.prod = "value_if" ∨ v.prod = "value_match" := by simpa using List.find?_some found
      have is := right.resolve_left ne
      exact .inl ⟨.inr ⟨kind, form, v, value, is⟩, by simp [testKind?, value, is]⟩
    · exact .inl ⟨.inl kind, by simp [testKind?, valueForm?, kind]⟩
    · exact .inr ⟨kind, by simp [testKind?, valueForm?, kind]⟩
  rcases test with ⟨match_, test⟩ | chained
  · refine .inl ⟨match_, test, ?_⟩
    cases kids.first ret passed with
    | tests _ found => exact found
    | bare _ _ _ no | sets _ _ no | gives _ no | lets _ _ _ _ _ no => rw [no] at test; cases test
  · exact .inr chained

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop} {move : PartMove}
  {env : Env} {start : EntryStart} {received : start.Formed} {w : Witness R} {permits : HostPermits}

theorem Here.second_test_step (h : Here R src m prior s f strand fn s0 st0 inputs)
    (H : CallTaken.Known w permits src env start received m prior)
    (others : OthersKeep R src env m prior) (expressions : ExpressionsTake R src env start m prior)
    (placeReads : ReadsAtFoundPlaces R src env start m prior)
    (placeForms : FormsAtFoundPlaces R src env start m prior)
    (now : R.Described src env start (m :: prior))
    (none_ : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none)
    (moves : partMove? (scopeAt fn f.point.pos) s0.stmt = some move) (second : f.point.phase = afterPartMove)
    (ret : move.stmt.prod ≠ "return_stmt") (passed : propagated? move.stmt = none)
    (jumps : PlainJump R src m f strand)
    (form : s0.stmt.prod = "let_stmt" → formOf s0.stmt = none)
    (opening : openingGroup (R.params src) (R.stateParams src) (R.source src) fn.name move.stmt = .taking)
    {c : Tree} (kids : RowKids c move.stmt) (runs : RunsHere (R.params src) (R.source src) fn.name c)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name c = none) :
    ReturningStep R src m prior s f strand fn st0 inputs := by
  have premises := H.base
  have reads := premises.reads
  have plain := machine_plain premises.static
    (fun u source before step => premises.contexts.places u m source before (H.free u before) step) H.reach
  have other : s0.stmt.prod ≠ "return_stmt" := fun is => ret ((partMove_prod moves).trans is)
  have apart : s0.stmt.prod = "let_stmt" → ∀ k ∈ s0.stmt.kids, k.prod ≠ "place" := by
    intro is p mem place
    have some_ := let_place (root_of (stmt_derived reads h.mem h.stands)) is mem place
    rw [form is] at some_
    cases some_
  refine h.second_noncall premises expressions H.writes none_ moves second ret passed jumps ?_
  intro pi fuel stmt _ row begun
  obtain ⟨pm, read⟩ := RowRead.of_reads reads h.mem h.stands row.reads other apart
  refine ⟨h.spent_taking premises H.free H.reach expressions H.writes none_ moves second form other passed
    (by intro e mem; rw [kids.rows] at mem; rwa [List.mem_singleton.1 mem]) jumps, ?_⟩
  have prod : prodAt fn.body f.point.pos = some pi.stmt.prod := by simp [prodAt, h.stands, stmt, partMove_prod moves]
  rcases second_test opening kids runs declared with ⟨kind, test, found⟩ | ⟨kind, test⟩
  · have arms := row_arms reads h.mem h.stands (by rw [rowStmt_some moves]; exact test)
    rw [rowStmt_some moves] at arms
    refine ⟨opening_of_takes <| h.opening_match premises plain others row rfl read (by rw [stmt]; exact kind)
      (by rw [stmt]; exact arms) ?_ (placeReads now _ _ _ inputs _ _ _ _ _ _ row.atReads)
      (placeForms now _ _ _ inputs _ _ _ _ _ _ row.atReads fuel (Nat.le_refl _)) begun,
      first_lands prod rfl (.inl (.inl (by rw [stmt, test]; rfl)))⟩
    intro e is
    rw [stmt] at is
    rw [Option.some.inj (is.expr.symm.trans found)]
    exact ⟨runs.call, declared, runs.object⟩
  · refine ⟨opening_of_takes <| h.opening_chained premises row rfl read (by rw [stmt]; exact kind) ?_ begun,
      first_lands prod rfl (.inl (.inr (by rw [stmt, test]; rfl)))⟩
    intro e mem
    rw [stmt, kids.rows] at mem
    rw [List.mem_singleton.1 mem]
    exact ⟨runs.call, declared, runs.object⟩

theorem Here.second_ordinary (h : Here R src m prior s f strand fn s0 st0 inputs)
    (H : CallTaken.Known w permits src env start received m prior)
    (others : OthersKeep R src env m prior) (expressions : ExpressionsTake R src env start m prior)
    (placeReads : ReadsAtFoundPlaces R src env start m prior)
    (placeForms : FormsAtFoundPlaces R src env start m prior)
    (now : R.Described src env start (m :: prior))
    (group : R.rowGroup src f.point = .taking) (second : f.point.phase = afterPartMove)
    (uncalled : ¬ PassesCall (R.symbolic src) (SPt.of f.point)) (jumps : PlainJump R src m f strand) :
    ReturningStep R src m prior s f strand fn st0 inputs := by
  obtain ⟨none_, move, moves, opening⟩ := h.taking_second H.base.accepts H.base.reads group second
  have pair : move.stmt.prod ≠ "return_stmt" ∧ propagated? move.stmt = none := by
    rcases opening with plain | taking
    · obtain ⟨_, passed, kinds⟩ := plain_opening plain
      exact ⟨fun ret => by simp [ret] at kinds, passed⟩
    · obtain ⟨_, ret, passed, _⟩ := taking_opening taking
      exact ⟨ret, passed⟩
  rcases h.second_forms H.base.accepts H.base.reads none_ moves second uncalled with form | ⟨kind, p, mem, place⟩
  · obtain ⟨c, kids, runs, declared⟩ :=
      h.second_expression H.base.accepts H.base.reads none_ moves second uncalled opening form pair.1 pair.2
    rcases opening with plain | taking
    · exact h.second_plain_step H expressions none_ moves second pair.1 pair.2 jumps form plain kids runs declared
    · exact h.second_test_step H others expressions placeReads placeForms now none_ moves second pair.1 pair.2
        jumps form taking kids runs declared
  · exact h.second_apart_step H expressions placeReads now none_ moves second pair.1 pair.2 jumps kind mem place

end Kernel.FormsProof
