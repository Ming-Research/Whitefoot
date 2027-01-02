module

public import Whitefoot.DescribeProof.Forms.ExchangedRows
public import Whitefoot.DescribeProof.Forms.Returning.AtReturn
public import Whitefoot.DescribeProof.Forms.Returning.SpentReturn
public import Whitefoot.DescribeProof.Forms.Returning.Stored
public import Whitefoot.DescribeProof.Forms.Walks

/-!
# A return of several values leaves its held bindings unselected (#2124)

The second row of a return of several expressions evaluates each of them over
the held values, and then returns the values or writes each to its slot. Each
held binding is an operand of one of the expressions (`second_exprs_use`), whose
evaluation consumes it. An exchange among them writes only what it read, which
is no reference into a consumed binding (`comes_exprs`). What the slots hold at
the end is owned (`Here.stored_results`), so their writes put no reference
anywhere. So no valid reference goes into a held binding
(`Here.spent_several`).
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.Formed DescribeProof.RootTypes

/-! ## The expressions of the second row -/

/-- The expressions over the held values, each held value that is
no offset an operand of one. -/
theorem second_exprs_use {scope : List (String × String)} {s : Tree} {move : PartMove}
    (moves : partMove? scope s = some move)
    (all : ∀ e ∈ rowExprs s, DescribeProof.RootTypes.Written e) :
    ∃ es, move.stmt = .node s.prod (withRowExprs s es).kids ∧ es.length = (rowExprs s).length ∧
      (∀ e ∈ es, e.prod = "expr") ∧ ∀ z ∈ move.held, IsOffset z.1 ∨ ∃ e ∈ es, moveOf z.1 ∈ operandsOf e := by
  unfold partMove? at moves
  generalize endedOwners scope s = ended at moves
  cases ended with
  | nil => cases moves
  | cons owner owners =>
    have moves := Option.some.inj moves
    have done := folded_along
      (I := fun (pre : List Tree) (st : List Tree × List (String × Tree)) => st.1.length = pre.length ∧
        (∀ e ∈ st.1, e.prod = "expr") ∧ ∀ z ∈ st.2, IsOffset z.1 ∨ ∃ e ∈ st.1, moveOf z.1 ∈ operandsOf e)
      (rowExprs s) [] ([], [])
      ⟨rfl, fun _ mem => absurd mem List.not_mem_nil, fun _ mem => absurd mem List.not_mem_nil⟩
      (f := fun (done, held) e =>
        let ops := operandsOf e
        let (ops', held) := (ops.drop (updateOperands s)).foldl (init := (ops.take (updateOperands s), held))
          fun (done, held) a =>
            let (a', held) := holdOperand scope (owner :: owners) held a
            (done ++ [a'], held)
        (done ++ [withOperands e ops'], held))
      fun pre st e he h => by
        obtain ⟨done, held⟩ := st
        obtain ⟨len, prods, prior⟩ := h
        change done.length = pre.length at len
        have W := all e he
        have inner := folded_along
          (I := fun (pre : List Tree) (st : List Tree × List (String × Tree)) => st.1.length = pre.length ∧
            (∀ a ∈ st.1, a.prod = "atom") ∧ ∀ z ∈ st.2, z ∈ held ∨ IsOffset z.1 ∨ moveOf z.1 ∈ st.1)
          ((operandsOf e).drop (updateOperands s)) ((operandsOf e).take (updateOperands s))
          ((operandsOf e).take (updateOperands s), held)
          ⟨rfl, fun a mem => W.atoms a (List.mem_of_mem_take mem), fun _ mem => .inl mem⟩
          (f := fun (done, held) a =>
            let (a', held) := holdOperand scope (owner :: owners) held a
            (done ++ [a'], held))
          fun pre st a ha h' => by
            obtain ⟨ops, saved⟩ := st
            obtain ⟨len, atoms, prior⟩ := h'
            change ops.length = pre.length at len
            have prod := (holdOperand_held (scope := scope) (ended := owner :: owners) saved
              (W.atoms a (List.mem_of_mem_drop ha))).1
            have uses := holdOperand_uses (scope := scope) (ended := owner :: owners) (held := saved) a
            dsimp only
            revert prod uses
            generalize holdOperand scope (owner :: owners) saved a = next
            obtain ⟨arg, after⟩ := next
            intro prod uses
            refine ⟨by simp [len], fun b mem => ?_, fun z mem => ?_⟩
            · rcases List.mem_append.1 mem with old | last
              · exact atoms b old
              · rw [List.mem_singleton.1 last]
                exact prod
            · rcases uses z mem with old | offset | new
              · exact (prior z old).imp_right fun used => used.imp_right (List.mem_append_left _)
              · exact .inr (.inl offset)
              · exact .inr (.inr (List.mem_append_right _ (List.mem_singleton.2 new)))
        rw [List.take_append_drop] at inner
        have whole : ∀ last : List Tree × List (String × Tree),
            last.1.length = (operandsOf e).length ∧ (∀ a ∈ last.1, a.prod = "atom") ∧
              (∀ z ∈ last.2, z ∈ held ∨ IsOffset z.1 ∨ moveOf z.1 ∈ last.1) →
            (done ++ [withOperands e last.1]).length = (pre ++ [e]).length ∧
              (∀ e' ∈ done ++ [withOperands e last.1], e'.prod = "expr") ∧
              ∀ z ∈ last.2, IsOffset z.1 ∨ ∃ e' ∈ done ++ [withOperands e last.1], moveOf z.1 ∈ operandsOf e' := by
          rintro ⟨ops, saved⟩ ⟨count, atoms, uses⟩
          refine ⟨by simp [len], fun e' mem => ?_, fun z mem => ?_⟩
          · rcases List.mem_append.1 mem with old | last
            · exact prods e' old
            · rw [List.mem_singleton.1 last]
              exact W.prod
          · rcases uses z mem with old | offset | inside
            · exact (prior z old).imp_right fun ⟨e', there, rest⟩ => ⟨e', List.mem_append_left _ there, rest⟩
            · exact .inl offset
            · have nonempty : operandsOf e ≠ [] := by
                intro none_
                rw [none_] at count
                have empty : ops = [] := List.length_eq_zero_iff.1 count
                have inside : moveOf z.1 ∈ ops := inside
                rw [empty] at inside
                cases inside
              refine .inr ⟨withOperands e ops, List.mem_append_right _ List.mem_cons_self, ?_⟩
              rw [replaced_operands W nonempty count atoms]
              exact inside
        exact whole _ inner
    rw [List.nil_append] at done
    subst moves
    exact ⟨_, rfl, done.1, done.2.1, done.2.2⟩

/-! ## Expressions in their order -/

section Rows

variable {P : Type} {r : StrandReach} {act : ActId} {scope : List (String × String)} {prm : RowParams}
  {src : Source} {fuel : Nat} {x y : String}

theorem ends_exprs (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String)) (fuel : Nat) :
    ∀ es : List Tree, Ends (P := P) r (withExprs prm src act scope fuel es)
  | [] => Ends.gives []
  | e :: es => by
    show Ends r fun k : List Held → Row P => withExpr prm src act scope fuel e fun h =>
      withExprs prm src act scope fuel es fun hs => k (h :: hs)
    exact (ends_expr prm src act scope fuel e).andThen
      (V := fun h k => withExprs prm src act scope fuel es fun hs => k (h :: hs)) fun h =>
        (ends_exprs prm src act scope fuel es).andThen (V := fun hs k => k (h :: hs)) fun hs => Ends.gives (h :: hs)

theorem exprs_congr : ∀ (es : List Tree) {k k' : List Held → Row P},
    (∀ hs, hs.length = es.length → k hs = k' hs) →
    withExprs prm src act scope fuel es k = withExprs prm src act scope fuel es k'
  | [], _, _, same => same [] rfl
  | e :: es, k, k', same => by
    show withExpr prm src act scope fuel e (fun h => withExprs prm src act scope fuel es fun hs => k (h :: hs)) =
      withExpr prm src act scope fuel e fun h => withExprs prm src act scope fuel es fun hs => k' (h :: hs)
    exact congrArg (withExpr prm src act scope fuel e) (funext fun h =>
      exprs_congr es fun hs len => same (h :: hs) (congrArg (· + 1) len))

theorem quiet_writes {next : Row P} (quiet : Quiet r next) : ∀ {ps : List (Place × Held)},
    (∀ p ∈ ps, ∃ w, p.2 = .owned w) → Quiet r (writeAll ps next)
  | [], _ => quiet
  | (p, v) :: ps, own => by
    obtain ⟨w, eq⟩ := own _ List.mem_cons_self
    obtain rfl : v = .owned w := eq
    exact quiet_owned_write p w (quiet_writes quiet fun q mem => own q (List.mem_cons_of_mem _ mem))

end Rows

/-- The rest of a return of owned values puts no reference anywhere. -/
theorem quiet_returned {r : StrandReach} (prm : RowParams) (src : Source) (fn : SourceFn) (pt : SourcePt) (act : ActId)
    (s : Tree) (ws : List Owned) : Quiet r (returningRow prm src fn pt act s (ws.map Held.owned)) := by
  have own : ∀ p ∈ ((List.range fn.results.length).map (returnedSlot act pt.pos)).zip (ws.map Held.owned),
      ∃ w, p.2 = .owned w := by
    rintro ⟨q, v⟩ mem
    obtain ⟨w, _, eq⟩ := List.mem_map.1 (List.of_mem_zip mem).2
    exact ⟨w, eq.symm⟩
  unfold returningRow
  split
  · exact quiet_outside _
  · split
    · refine quiet_writes ?_ own
      split <;> exact quiet_leaves leaves_edge
    · split
      · exact quiet_writes (quiet_finish _) own
      · split
        · split
          · exact quiet_finish _
          · exact quiet_outside _
        · exact quiet_writes (quiet_finish _) own

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop} {move : PartMove}

/-- **A return of several expressions over held values leaves no valid reference
into a held binding.** -/
theorem Here.spent_several (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (expressions : ExpressionsTake R src env start m prior) (writes : WritesTake R src env start m prior)
    (none_ : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none)
    (moves : partMove? (scopeAt fn f.point.pos) s0.stmt = some move) (second : f.point.phase = afterPartMove)
    (kind : s0.stmt.prod = "return_stmt") (several : (move.stmt.kids.filter (·.prod == "expr")).length ≠ 1)
    (jumps : PlainJump R src m f strand) : HeldSpent R src m s f strand move := by
  intro t events c ran x mem
  have ordinary : f.point.phase ≠ 2 ∧ f.point.phase ≠ runLeavePhase := by
    rw [second]
    decide
  obtain ⟨role, source⟩ := (h.source_or_blocked ordinary jumps).resolve_right fun blocked =>
    ((blocked (fun _ _ _ => False) False).1 _ _ _ ran).elim
  obtain ⟨pi, fuel, stmt, _, rowEq, row, _⟩ := h.second_row role premises expressions writes none_ moves second
  have ret : pi.stmt.prod = "return_stmt" := by
    rw [stmt]
    exact (partMove_prod moves).trans kind
  have root := root_of (stmt_derived premises.reads h.mem h.stands)
  obtain ⟨es, shape, count, prods, uses⟩ := second_exprs_use moves fun e he => row_written root he
  have rows : rowExprs s0.stmt = s0.stmt.kids.filter (·.prod == "expr") := by simp [rowExprs, kind]
  have listed : move.stmt.kids.filter (·.prod == "expr") = es := by
    rw [shape]
    show (withRowExprs s0.stmt es).kids.filter (·.prod == "expr") = es
    rw [SourceStarts.return_refill kind]
    exact refill_filter _ _ (by rw [count, rows]) fun e mem => by simpa using prods e mem
  rw [listed] at several
  have code : Code.rowAt (R.code src) f.point f.act =
      withExprs (R.params src) (R.source src) f.readAct (secondReads R src fn f.point move).names fuel es
        (returningRow (R.params src) (R.source src) fn ⟨fn.name, f.point.pos, 0, none⟩ f.readAct pi.stmt) := by
    rw [source, rowEq f.act, ← h.own, several_row (es := es) ret (by rw [stmt]; exact listed)
      (fun e is => several (by rw [is]; rfl)), row.scope, row.fuels]
  -- Each expression gives one value, so the row has as many as it returns.
  obtain ⟨guard, is⟩ : ∃ g : List Held → Row SourcePt, ∀ hs, g hs = if hs.length = es.length then
      returningRow (R.params src) (R.source src) fn ⟨fn.name, f.point.pos, 0, none⟩ f.readAct pi.stmt hs
      else .outside "" := ⟨_, fun _ => rfl⟩
  have guarded : Code.rowAt (R.code src) f.point f.act =
      withExprs (R.params src) (R.source src) f.readAct (secondReads R src fn f.point move).names fuel es guard :=
    code.trans (exprs_congr es fun hs len => ((is hs).trans (ite_eq_left len)).symm)
  obtain ⟨z, there, rfl⟩ := held_name mem
  have named : (secondReads R src fn f.point move).names.lookup z.1 = some (binderName z.1 f.point.pos) :=
    held_lookup _ there
  rw [after_trace]
  rcases uses z there with offset | used
  · exact offset.unselected premises free reach ran _ _
  have rest : ∀ hs, StaysOff m s strand.reach (Code.rowAt (R.code src) f.point f.act)
      (.binding f.readAct (binderName z.1 f.point.pos)) (guard hs) := by
    intro hs
    rw [is]
    split
    · next len =>
      intro u acc path un t' events' c' goes
      have fits : hs.length = fn.results.length := Decidable.byContradiction fun off => by
        have goes := goes
        unfold returningRow at goes
        rw [ite_eq_left (by rw [List.length_map, List.length_range]; exact bne_iff_ne.2 off)] at goes
        exact stops_outside _ _ _ _ _ _ goes
      have wide : fn.results.length ≠ 1 := by
        rw [← fits, len]
        exact several
      obtain ⟨ws, owned⟩ : ∃ ws : List Owned, hs = ws.map Held.owned :=
        (return_components (R := R) (src := src) (m := m) (f := f) (strand := strand) (fn := fn)
          (pt := ⟨fn.name, f.point.pos, 0, none⟩) (stmt := pi.stmt) (hs := hs) (t := u)
          (Post := fun _ _ _ => ∃ ws : List Owned, hs = ws.map Held.owned) (Site := True) h.reach_plain
          (return_unselected premises (reached_plain premises free reach) (pos := f.point.pos)
            fun _ mem => kept_own (List.mem_append_left
              (takenNames (R.params src) (R.source src) fn.name pi.stmt f.point.pos) mem))
          (h.stored_results premises free reach) fits wide path
          fun ws eq => ⟨fun _ _ _ _ => ⟨ws, eq⟩, fun _ _ _ => trivial⟩).1 _ _ _ goes
      rw [owned] at path goes
      exact stays_quiet (quiet_returned _ _ _ _ _ _ _) _ _ path un _ _ _ goes
    · exact stays_stops (stops_outside _)
  have comes := comes_exprs (prm := R.params src) (src := R.source src) (fuel := fuel)
    (ExitHistory.recording (row_runs (premises.runsAt free reach) h.ready h.at_).1) h.reach_plain
    (reads_off premises free reach role h.ready h.at_ h.reach_plain _) named used rest
  rw [← guarded] at comes
  exact comes _ _ .entry _ _ _ ran

end Kernel.FormsProof
