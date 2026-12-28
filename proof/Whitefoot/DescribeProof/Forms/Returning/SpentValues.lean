import Whitefoot.DescribeProof.Forms.Returning.AtReturn
import Whitefoot.DescribeProof.Forms.Returning.SpentReturn
import Whitefoot.DescribeProof.Forms.Returning.Stored
import Whitefoot.DescribeProof.Forms.Walks

/-!
# A return of several values leaves its held bindings unselected (#2124)

The second row of a return of several expressions evaluates each of them over
the held values, and then returns the values or writes each to its slot. Each
held binding is an operand of one of the expressions (`second_exprs_use`), whose
evaluation consumes it. What the slots hold at the end is owned
(`Here.stored_results`), so the writes put no reference anywhere, and nor does
the evaluation of an expression that exchanges no two places. So no valid
reference goes into a held binding (`Here.spent_several`).
-/

namespace Kernel.FormsProof

open DescribeProof DescribeProof.Formed DescribeProof.RootTypes

/-! ## The expressions of the second row -/

/-- The expressions over the held values, each held value an operand of one. -/
theorem second_exprs_use {scope : List (String × String)} {s : Tree} {move : PartMove}
    (moves : partMove? scope s = some move)
    (all : ∀ e ∈ rowExprs s, DescribeProof.RootTypes.Written e) :
    ∃ es, move.stmt = .node s.prod (withRowExprs s es).kids ∧ es.length = (rowExprs s).length ∧
      (∀ e ∈ es, e.prod = "expr") ∧ ∀ z ∈ move.held, ∃ e ∈ es, ∃ a ∈ operandsOf e, UsesSlot z.1 a := by
  unfold partMove? at moves
  generalize endedOwners scope s = ended at moves
  cases ended with
  | nil => cases moves
  | cons owner owners =>
    have moves := Option.some.inj moves
    have done := folded_along
      (I := fun (pre : List Tree) (st : List Tree × List (String × Tree)) => st.1.length = pre.length ∧
        (∀ e ∈ st.1, e.prod = "expr") ∧ ∀ z ∈ st.2, ∃ e ∈ st.1, ∃ a ∈ operandsOf e, UsesSlot z.1 a)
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
            (∀ a ∈ st.1, a.prod = "atom") ∧ ∀ z ∈ st.2, z ∈ held ∨ ∃ a ∈ st.1, UsesSlot z.1 a)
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
            · rcases uses z mem with old | new
              · rcases prior z old with first | ⟨b, hb, used⟩
                · exact .inl first
                · exact .inr ⟨b, List.mem_append_left _ hb, used⟩
              · exact .inr ⟨arg, List.mem_append_right _ List.mem_cons_self, new⟩
        rw [List.take_append_drop] at inner
        have whole : ∀ last : List Tree × List (String × Tree),
            last.1.length = (operandsOf e).length ∧ (∀ a ∈ last.1, a.prod = "atom") ∧
              (∀ z ∈ last.2, z ∈ held ∨ ∃ a ∈ last.1, UsesSlot z.1 a) →
            (done ++ [withOperands e last.1]).length = (pre ++ [e]).length ∧
              (∀ e' ∈ done ++ [withOperands e last.1], e'.prod = "expr") ∧
              ∀ z ∈ last.2, ∃ e' ∈ done ++ [withOperands e last.1], ∃ a ∈ operandsOf e',
                UsesSlot z.1 a := by
          rintro ⟨ops, saved⟩ ⟨count, atoms, uses⟩
          refine ⟨by simp [len], fun e' mem => ?_, fun z mem => ?_⟩
          · rcases List.mem_append.1 mem with old | last
            · exact prods e' old
            · rw [List.mem_singleton.1 last]
              exact W.prod
          · rcases uses z mem with old | ⟨a, inside, used⟩
            · obtain ⟨e', there, rest⟩ := prior z old
              exact ⟨e', List.mem_append_left _ there, rest⟩
            · have nonempty : operandsOf e ≠ [] := by
                intro none_
                rw [none_] at count
                have empty : ops = [] := List.length_eq_zero_iff.1 count
                have inside : a ∈ ops := inside
                rw [empty] at inside
                cases inside
              refine ⟨withOperands e ops, List.mem_append_right _ List.mem_cons_self, a, ?_, used⟩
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

/-- An expression that exchanges no two places makes the accesses of its operands
only. -/
theorem unswapped_expr {Q : Row P → Prop} (rel : OperandRelation fun (row _ : Row P) => Q row) {value : Tree}
    (noExchange : ∀ ck, value.kids = [.node "call" ck] → resolveCall prm src (.node "call" ck) ≠ .exchange)
    {k : Held → Row P} (rest : ∀ h, Q (k h)) : Q (withExpr prm src act scope fuel value k) := by
  have out : ∀ why, Q (.outside why) := rel.outside
  have many : ∀ (ns : List Tree) (l : List Held → Row P), (∀ hs, Q (l hs)) →
      Q (withAtoms prm src act scope fuel ns l) := fun ns l h => rel.atoms prm src act scope fuel ns l l h
  have result : ∀ (hs : List Held) (op : List Owned → Except String Owned), Q (match ownedAll hs with
      | some vs => fromResult (op vs) k
      | none => .outside "an operation on a reference") := by
    intro hs op
    split
    · unfold fromResult
      split
      · exact rest _
      · exact out _
    · exact out _
  unfold withExpr
  dsimp only
  split
  · next a op b kids => exact many _ _ fun hs => result hs (prm.operation (String.join (op.tokens.map Tok.text)) [])
  · next ak kids => exact (rel.operands prm src act scope fuel).1 _ k k rest
  · next row tail kids =>
    exact many _ _ fun hs => result hs (prm.operation (String.join (row.tokens.map Tok.text)) [])
  · next ck kids =>
    split
    · next row _ => exact many _ _ fun hs => result hs (prm.operation row (callTargs ck))
    · refine many _ _ fun hs => ?_
      split
      · exact out _
      · split
        · exact rest _
        · exact out _
    · exact absurd (by assumption) (noExchange ck kids)
    all_goals exact out _
  · exact out _

theorem unswapped_exprs {Q : Row P → Prop} (rel : OperandRelation fun (row _ : Row P) => Q row) :
    ∀ {es : List Tree}, (∀ e ∈ es, ∀ ck, e.kids = [.node "call" ck] →
      resolveCall prm src (.node "call" ck) ≠ .exchange) →
    ∀ {k : List Held → Row P}, (∀ hs, Q (k hs)) → Q (withExprs prm src act scope fuel es k)
  | [], _, _, rest => rest []
  | e :: es, noExchange, k, rest => by
    show Q (withExpr prm src act scope fuel e fun h => withExprs prm src act scope fuel es fun hs => k (h :: hs))
    exact unswapped_expr rel (noExchange e List.mem_cons_self) fun h =>
      unswapped_exprs rel (fun e' mem => noExchange e' (List.mem_cons_of_mem _ mem)) fun hs => rest (h :: hs)

/-- Expressions one of which uses a held binding consume it, and what follows it
in the row puts no reference anywhere. -/
theorem spends_exprs (straight : r.redirect = []) (there : scope.lookup x = some y) :
    ∀ {es : List Tree}, (∃ e ∈ es, ∃ a ∈ operandsOf e, UsesSlot x a) →
    (∀ e ∈ es, ∀ ck, e.kids = [.node "call" ck] → resolveCall prm src (.node "call" ck) ≠ .exchange) →
    ∀ {k : List Held → Row P}, (∀ hs, Quiet r (k hs)) →
      Spends r (.binding act y) (withExprs prm src act scope fuel es k)
  | [], ⟨_, mem, _⟩, _, _, _ => absurd mem List.not_mem_nil
  | e :: es, ⟨e', mem, used⟩, noExchange, k, rest => by
    have later : ∀ e' ∈ es, ∀ ck, e'.kids = [.node "call" ck] →
        resolveCall prm src (.node "call" ck) ≠ .exchange :=
      fun e' mem => noExchange e' (List.mem_cons_of_mem _ mem)
    show Spends r _ (withExpr prm src act scope fuel e fun h =>
      withExprs prm src act scope fuel es fun hs => k (h :: hs))
    rcases List.mem_cons.1 mem with is | among
    · rw [is] at used
      have tail : ∀ h, Quiet r (withExprs prm src act scope fuel es fun hs => k (h :: hs)) := fun h =>
        unswapped_exprs quiet_operands later fun hs => rest (h :: hs)
      refine spends_expression straight there used (noExchange e List.mem_cons_self) (fun w => tail _)
        fun ak atom => ?_
      have operands : operandsOf e = [.node "atom" ak] := by simp only [operandsOf, atom]
      obtain ⟨a, inside, uses⟩ := used
      rw [operands] at inside
      rw [List.mem_singleton.1 inside] at uses
      exact spends_slot straight there uses tail
    · exact unswapped_expr (spends_operands _) (noExchange e List.mem_cons_self) fun h =>
        spends_exprs straight there ⟨e', among, used⟩ later fun hs => rest (h :: hs)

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

/-- Expressions that ran gave a value each, whatever follows them. -/
theorem exprs_given {es : List Tree} {k : List Held → Row P} {s t : Store} {acc events : List RowEvent}
    {c : Control P}
    (ran : execRow r (withExprs prm src act scope fuel es k) s acc = .ok t events c) :
    ∃ hs u records, hs.length = es.length ∧
      RowPrefix r (withExprs prm src act scope fuel es k) s (k hs) u records ∧
      ∀ l : List Held → Row P,
        execRow r (withExprs prm src act scope fuel es l) s acc = execRow r (l hs) u (acc ++ records) := by
  obtain ⟨guard, is⟩ : ∃ g : List Held → Row P,
      ∀ hs, g hs = if hs.length = es.length then k hs else .outside "" := ⟨_, fun _ => rfl⟩
  have same : withExprs prm src act scope fuel es k = withExprs prm src act scope fuel es guard :=
    exprs_congr es fun hs len => ((is hs).trans (ite_eq_left len)).symm
  obtain ⟨fin, walk, pass⟩ := ends_exprs (P := P) (r := r) prm src act scope fuel es s
  cases fin with
  | stops why =>
    have walk : ∀ l acc, execRow r (withExprs prm src act scope fuel es l) s acc = .stuck why := walk
    rw [walk] at ran
    cases ran
  | gives u records hs =>
    have walk : ∀ l acc, execRow r (withExprs prm src act scope fuel es l) s acc =
      execRow r (l hs) u (acc ++ records) := walk
    refine ⟨hs, u, records, Decidable.byContradiction fun off => ?_, pass k, fun l => walk l acc⟩
    rw [same, walk, is, ite_eq_right off] at ran
    exact stops_outside _ _ _ _ _ _ ran

/-- What a row does where a condition holds, with an end outside the source
elsewhere. -/
theorem quiet_where {α : Type} {k : α → Row P} {ok : α → Prop} (quiet : ∀ v, ok v → Quiet r (k v)) :
    ∃ g : α → Row P, (∀ v, ok v → g v = k v) ∧ ∀ v, Quiet r (g v) := by
  classical
  refine ⟨fun v => if ok v then k v else .outside "", fun v is => ite_eq_left is, fun v => ?_⟩
  dsimp only
  split
  · next is => exact quiet v is
  · exact quiet_outside _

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

/-- **A return of several expressions over held values, none of which exchanges
two places, leaves no valid reference into a held binding.** -/
theorem Here.spent_several (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (expressions : ExpressionsTake R src env start m prior) (writes : WritesTake R src env start m prior)
    (none_ : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none)
    (moves : partMove? (scopeAt fn f.point.pos) s0.stmt = some move) (second : f.point.phase = afterPartMove)
    (kind : s0.stmt.prod = "return_stmt") (several : (move.stmt.kids.filter (·.prod == "expr")).length ≠ 1)
    (noExchange : ∀ e ∈ move.stmt.kids.filter (·.prod == "expr"), ∀ ck, e.kids = [.node "call" ck] →
      resolveCall (R.params src) (R.source src) (.node "call" ck) ≠ .exchange)
    (jumps : PlainJump R src m f strand) : HeldSpent R src m s f strand move := by
  intro t events c ran x mem
  have ordinary : f.point.phase ≠ 2 ∧ f.point.phase ≠ runLeavePhase := by
    rw [second]
    decide
  have source := (h.source_or_blocked ordinary jumps).resolve_right fun blocked =>
    ((blocked (fun _ _ _ => False) False).1 _ _ _ ran).elim
  obtain ⟨pi, fuel, stmt, rowEq, row, _⟩ := h.second_row premises expressions writes none_ moves second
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
  rw [listed] at several noExchange
  have code : Code.rowAt (R.code src) f.point f.act =
      withExprs (R.params src) (R.source src) f.readAct (secondReads R src fn f.point move).names fuel es
        (returningRow (R.params src) (R.source src) fn ⟨fn.name, f.point.pos, 0, none⟩ f.readAct pi.stmt) := by
    rw [source, rowEq f.act, ← h.own, several_row (es := es) ret (by rw [stmt]; exact listed)
      (fun e is => several (by rw [is]; rfl)), row.scope, row.fuels]
  have ran' := ran
  rw [code] at ran'
  obtain ⟨hs, u, records, len, path, goes⟩ := exprs_given ran'
  have rest := (goes _).symm.trans ran'
  rw [List.nil_append] at rest
  have fits : hs.length = fn.results.length := Decidable.byContradiction fun off => by
    unfold returningRow at rest
    rw [ite_eq_left (by rw [List.length_map, List.length_range]; exact bne_iff_ne.2 off)] at rest
    exact stops_outside _ _ _ _ _ _ rest
  have wide : fn.results.length ≠ 1 := by
    rw [← fits, len]
    exact several
  have owned : ∃ ws : List Owned, hs = ws.map Held.owned :=
    (return_components (R := R) (src := src) (m := m) (f := f) (strand := strand) (fn := fn)
      (pt := ⟨fn.name, f.point.pos, 0, none⟩) (stmt := pi.stmt) (hs := hs) (t := u)
      (Post := fun _ _ _ => ∃ ws : List Owned, hs = ws.map Held.owned) (Site := True) h.reach_plain
      (return_unselected premises (machine_plain premises free reach) (pos := f.point.pos)
        fun _ mem => kept_own (List.mem_append_left
          (takenNames (R.params src) (R.source src) fn.name pi.stmt f.point.pos) mem))
      (h.stored_results premises free reach) fits wide (by rw [code]; exact path)
      fun ws eq => ⟨fun _ _ _ _ => ⟨ws, eq⟩, fun _ _ _ => trivial⟩).1 _ _ _ rest
  obtain ⟨g, same, quiet⟩ := quiet_where (r := strand.reach)
    (k := returningRow (R.params src) (R.source src) fn ⟨fn.name, f.point.pos, 0, none⟩ f.readAct pi.stmt)
    (ok := fun hs => ∃ ws : List Owned, hs = ws.map Held.owned)
    fun _ ⟨ws, eq⟩ => by
      rw [eq]
      exact quiet_returned _ _ _ _ _ _ _
  have again : execRow strand.reach (withExprs (R.params src) (R.source src) f.readAct
      (secondReads R src fn f.point move).names fuel es g) m.store [] = .ok t events c := by
    rw [goes g, same hs owned, List.nil_append]
    exact rest
  obtain ⟨z, there, rfl⟩ := held_name mem
  rw [after_trace]
  have named : (secondReads R src fn f.point move).names.lookup z.1 = some (binderName z.1 f.point.pos) :=
    held_lookup _ there
  obtain ⟨pre, v, more, rfl, silent⟩ :=
    spends_exprs h.reach_plain named (uses z there) noExchange quiet _ _ _ _ _ again
  exact unselected_emit (ExitHistory.recording (row_runs premises free reach h.ready h.at_).1) rfl rfl rfl silent

end Kernel.FormsProof
