module

public import Whitefoot.DescribeProof.Forms.Returning.LateRows
public import Whitefoot.DescribeProof.Forms.SlotReads

/-!
# The outcome of a call at phase 1 (#2124)

Use the same predecessor information as the proof of root types. The
continuation gives the result node its declared type. Restoring any held
operands identifies the source expression whose outcome the machine reads.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.RootTypes

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop}

theorem Here.returned_at (h : Here R src m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (one : f.point.phase = 1) :
    Returned (R.params src) (R.stateParams src) (R.source src) fn.name (RootTypes.rowStmt fn f.point.pos s0) f.point.pos st0 := by
  obtain ⟨settled, sig, entry, counts, P, _⟩ := part_placed R src accepts reads laws h.mem
  obtain ⟨_, _, map⟩ := RootTypes.map_read reads h.mem
  have walk := walk_ok (c := R.symbolic src) (derives := R.derives src) reads laws h.mem map entry
    (entry_formed P entry) counts
  have state := h.state
  rw [SPt.of_plain h.caller] at state
  have at_ := (base_all laws P entry walk _ st0 state h.named).1 (.inl Formed.tagClass_empty) st0 state
  exact returned_of (at_.res.result one s0 h.stands)

private theorem propagation_back {pos : SPos}
    (reads : R.Reads src) (hf : fn ∈ (R.source src).fns)
    (hs : stmtAt fn.body pos = some s0) (kind : s0.stmt.prod = "let_stmt")
    (passed : (propagated? (RootTypes.rowStmt fn pos s0)).isSome = true) :
    ∃ pm, Back s0 pm (RootTypes.rowStmt fn pos s0) := by
  cases move : partMove? (scopeAt fn pos) s0.stmt with
  | none =>
    rw [rowStmt_none move]
    have same := written_none (m := noMove) rfl
    exact ⟨noMove, (fun _ mem => by cases mem), rfl, (map_same fun k _ => same k).symm, .inl same, .inl same⟩
  | some pm =>
    rw [rowStmt_some move]
    have root := root_of (stmt_derived reads hf hs)
    have mem : pm ∈ heldMoves (R.params src) (R.source src) fn pos 1 := by simp [heldMoves, hs, listStage?, kind, move]
    have held := held_reads (body_derived reads hf) hs mem
    obtain ⟨e, he, a, ha, moved⟩ := partMove_moves move
    have apart : ∀ k ∈ s0.stmt.kids, k.prod ≠ "place" := by
      intro k hk place
      obtain ⟨_, has⟩ := row_propagation reads hf hs passed
      obtain ⟨rhs, hr, is⟩ := List.any_eq_true.1 has
      exact List.find?_eq_none.1 (let_alone root.derived.self kind hk (by rw [place]; decide)
        (q := "propagate_let_rhs") (by decide) (by rw [place]; decide)) rhs hr is
    obtain ⟨_, prod, whole⟩ := restored move (fun t ht => row_written root ht)
      (root.derived.imp fun _ h => h.fit) root.derived.self (fun _ => apart)
    refine ⟨pm, fun x hx => ⟨(held x hx).1, (held x hx).2.1⟩, prod, ?_, .inr ⟨e, he, a, ha, moved⟩,
      .inr fun kind _ found => second_unsaved move (fun t ht => row_written root ht)
        (root.derived.imp fun _ h => h.fit) kind found⟩
    rw [← kids_back (by rw [prod, kind]; decide) (by rw [prod, kind]; decide), whole]

theorem Here.called_outcome (h : Here R src m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    {e : Tree} {dc : DeclaredCall (R.setting src)}
    (kind : (RootTypes.rowStmt fn f.point.pos s0).prod = "let_stmt")
    (passed : propagated? (RootTypes.rowStmt fn f.point.pos s0) = some e)
    (called : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc) :
    ∀ w, (R.setting src).typed w dc.decl.resultTy = true →
      OutcomeRead (R.setting src) (R.params src) (R.source src) dc.decl.resultTy
        (((R.stateParams src).declared fn.name).map (·.resultTy)) w := by
  have original := (rowStmt_prod fn f.point.pos s0).symm.trans kind
  obtain ⟨pm, back⟩ := propagation_back reads h.mem h.stands original (Option.isSome_iff_exists.2 ⟨e, passed⟩)
  have row : RowReads (R.params src) (R.stateParams src) (R.source src) fn f.point.pos pm False
      (heldReads pm f.point.pos (scopeReads (R.params src) (R.stateParams src) (R.source src) fn f.point.pos)) :=
    ⟨fun _ => rfl, back.atoms, fun bad => bad.elim⟩
  obtain ⟨_, _, map⟩ := RootTypes.map_read reads h.mem
  have here := (h.listed accepts reads).2.2
  obtain ⟨ty, _, _, ev, _⟩ := back_outcome reads laws h.mem map here h.stands back row kind passed
  obtain ⟨rhs, right, expr⟩ := Option.bind_eq_some_iff.1 passed
  have prod := found_prod right
  have prop : propagated? s0.stmt = some (pm.written e) := by
    unfold propagated?
    rw [back.find right]
    exact back.inner (by rw [prod]; decide) (by rw [prod]; decide) expr
  have type := (row.exprs e).symm.trans ev.reads
  rw [← ev.decl called] at type
  exact reads.places.outcomes fn h.mem (f.point.pos, s0)
    (List.mem_filterMap.2 ⟨f.point.pos, here, by rw [h.stands]; rfl⟩) _ _ prop type

theorem Here.outcome_type (h : Here R src m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (one : f.point.phase = 1) {t e : Tree} (statement : RootTypes.rowStmt fn f.point.pos s0 = t)
    (kind : t.prod = "let_stmt") (plain : valueForm? t = none) (passed : propagated? t = some e) :
    ∃ dc, declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc ∧
      dc.endsRow = true ∧ st0.tyOf (st0.canon (takenName f.point.pos)) = some dc.decl.resultTy ∧
      ∀ w, (R.setting src).typed w dc.decl.resultTy = true →
        OutcomeRead (R.setting src) (R.params src) (R.source src) dc.decl.resultTy
          (((R.stateParams src).declared fn.name).map (·.resultTy)) w := by
  subst t
  have dispatch : (testKind? (RootTypes.rowStmt fn f.point.pos s0)).getD (RootTypes.rowStmt fn f.point.pos s0).prod = "let_stmt" := by
    simp [testKind?, plain, kind]
  obtain ⟨dc, called, enters, value⟩ := (h.returned_at accepts reads laws one).outcome dispatch e passed
  refine ⟨dc, called, enters, value, ?_⟩
  exact h.called_outcome accepts reads laws kind passed called

end Kernel.FormsProof
