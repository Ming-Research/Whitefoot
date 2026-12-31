module

public import Whitefoot.DescribeProof.Forms.Returning.SecondSet
public import Whitefoot.DescribeProof.Forms.RootsApart

/-!
# Ordinary statements over held operands (#2124)

The rewritten opening reads the source expression through the move's
mapping. Its shape determines the destination without requiring that
the temporary names themselves were parsed from the source.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.Formed DescribeProof.RootTypes

private theorem opening_destination {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
    {src : Source} {fn : SourceFn} {pos : SPos} {s c : Tree} {rd : ActReads σ} {fuel : Nat}
    (prod : prodAt fn.body pos = some s.prod) (shape : FirstShape c s)
    (passed : propagated? s = none) (runs : RunsHere prm src fn.name c)
    (declared : declaredCall? prm sp src fn.name c = none) :
    ∀ e ∈ stmtEdges prm sp src fn ⟨fn.name, pos, 0, none⟩ s rd fuel, e.call = none →
      TakeLanded fn ⟨fn.name, pos, 0, none⟩ e := by
  have next : ∀ {q : SPos} a, followingWith fn.body q = some a → Lands fn ⟨fn.name, pos, 0, none⟩ a.1 :=
    fun _ h => .inl (following_came h)
  have lift : ∀ e : SymEdge σ, Landed fn ⟨fn.name, pos, 0, none⟩ e → TakeLanded fn ⟨fn.name, pos, 0, none⟩ e := by
    rintro e ⟨name, caller, came | ⟨same, _, late⟩⟩
    · exact ⟨name, caller, .inl came⟩
    · exact ⟨name, caller, .inr (.inl ⟨same, late⟩)⟩
  intro e he noCall
  obtain ⟨_, _, spawn, noStart, object⟩ := runs
  cases shape with
  | tests test _ =>
    refine first_lands prod rfl ?_ e he noCall
    left
    rcases test with test | test <;> simp [test]
  | bare rest k kind test kids eq =>
    subst c
    simp only [stmtEdges, early0, test, kind, kids, declared, startedCall?, spawn, noStart, Option.map_none,
      object, Option.getD_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at he
    split at he
    · exact lift e (mk_first rfl next e he)
    · cases he
  | sets p kind test target expr =>
    simp only [stmtEdges, early0, test, kind, target, expr, declared, object, Option.getD_none,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at he
    split at he
    · split at he
      · exact lift e (mk_first rfl next e he)
      · cases he
    · cases he
  | gives kind test expr =>
    cases init : enclosingInit fn.body pos with
    | none =>
      simp only [stmtEdges, early0, test, kind, init, Option.getD_none, ↓reduceIte] at he
      cases he
    | some q =>
      simp only [stmtEdges, early0, test, kind, init, expr, declared, object, Option.getD_none, ↓reduceIte] at he
      split at he
      · exact lift e (mk_first rfl next e he)
      · cases he
  | lets a rhs x rest kind test form kids found expr =>
    simp only [stmtEdges, early0, test, kind, form, passed, kids, found, expr, declared, startedCall?, spawn,
      noStart, Option.map_none, object, Option.getD_none, Option.any_none, Option.bind_some, Bool.false_eq_true,
      ↓reduceIte] at he
    split at he
    · exact lift e (mk_first rfl next e he)
    · cases he

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop} {move : PartMove}
  {env : Env} {start : EntryStart} {received : start.Formed} {w : Witness R} {permits : HostPermits}

theorem Here.second_plain_step (h : Here R src m prior s f strand fn s0 st0 inputs)
    (H : CallTaken.Known w permits src env start received m prior)
    (expressions : ExpressionsTake R src env start m prior)
    (none_ : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none)
    (moves : partMove? (scopeAt fn f.point.pos) s0.stmt = some move) (second : f.point.phase = afterPartMove)
    (ret : move.stmt.prod ≠ "return_stmt") (passed : propagated? move.stmt = none)
    (jumps : PlainJump R src m f strand)
    (form : s0.stmt.prod = "let_stmt" → formOf s0.stmt = none)
    (opening : openingGroup (R.params src) (R.stateParams src) (R.source src) fn.name move.stmt = .plain)
    {c : Tree} (kids : RowKids c move.stmt) (runs : RunsHere (R.params src) (R.source src) fn.name c)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name c = none) :
    ReturningStep R src m prior s f strand fn st0 inputs := by
  have premises := H.base
  have reads := premises.reads
  have plain := machine_plain premises.static
    (fun u source before step => premises.contexts.places u m source before (H.free u before) step) H.reach
  have bindings := binding_rows (premises.runsAt H.free H.reach) (premises.tries H.free) h.ready h.at_ h.reach_plain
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
    (by intro e mem; rw [kids.rows] at mem; rwa [List.mem_singleton.1 mem]) jumps, ?_, ?_⟩
  · refine opening_takes row bindings rfl read (grown_at reads h.mem h.stands)
      (h.listed premises.accepts reads).2.2 h.stands reads h.mem (by rw [stmt]; exact opening)
      (fun _ => spare_of premises.static plain) (slots_apart h premises.accepts reads premises.laws) ?_ ?_ begun
    · intro kind p e target expr
      rw [stmt] at target expr
      exact (h.second_assignment premises.accepts reads premises.laws none_ moves kind
        (fuel := fuel) (by rw [← stmt]; exact row.reads) target expr).1
    · intro kind p e target expr
      rw [stmt] at target expr
      exact (h.second_assignment premises.accepts reads premises.laws none_ moves kind
        (fuel := fuel) (by rw [← stmt]; exact row.reads) target expr).2
  · rw [stmt]
    exact opening_destination (by simp [prodAt, h.stands, partMove_prod moves])
      (kids.first ret passed) passed runs declared

end Kernel.FormsProof
