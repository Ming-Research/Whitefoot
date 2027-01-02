module

public import Whitefoot.DescribeProof.Forms.Returning.ExitKind

/-!
# The rows after saving the return values (#2124)

An exit that forwards a failure comes from a propagation in the source,
even when the row uses held operands. This identifies the scope to release
at phase 9 and rules out a delivery at phase 14.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof

variable {R : Reader} {src : SourceProgram} {fn : SourceFn} {pos : SPos} {s0 : Tree}

private theorem propagation_parent :
    ∀ p ∈ grammar, "propagate_let_rhs" ∈ DeliveryProof.refsE p.rhs → p.name = "let_stmt" := by
  decide +kernel

private theorem parent_let {t : Tree} (derived : RootTypes.Derived t)
    {ks : List Tree} (mem : .node "propagate_let_rhs" ks ∈ t.kids) : t.prod = "let_stmt" := by
  cases t with
  | leaf tok => cases mem
  | node p kids =>
    obtain ⟨pr, hp, shape⟩ := derived
    obtain ⟨inside, named⟩ := DeliveryProof.production_mem hp
    exact named.symm.trans (propagation_parent pr inside (DeliveryProof.kid_ref shape mem))

open RootTypes in
theorem row_propagation (reads : R.Reads src) (hf : fn ∈ (R.source src).fns)
    (stands : stmtAt fn.body pos = some s0)
    (prop : (propagated? (RootTypes.rowStmt fn pos s0)).isSome = true) :
    s0.stmt.prod = "let_stmt" ∧ hasNode s0.stmt.kids "propagate_let_rhs" = true := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 prop
  obtain ⟨rhs, found, _⟩ := Option.bind_eq_some_iff.1 he
  have mem := List.mem_of_find?_eq_some found
  have prod := found_prod found
  by_cases is : s0.stmt.prod = "let_stmt"
  · obtain ⟨g, eq, _, same, _⟩ := Scope.row_let (f := fn) (pos := pos) is
    rw [eq] at mem
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 mem
    exact ⟨is, List.any_eq_true.2 ⟨k, hk, beq_iff_eq.2 ((same k).symm.trans prod)⟩⟩
  exfalso
  apply is
  have tree := stmt_derived reads hf stands
  obtain ⟨ks, rfl⟩ := node_of prod (by decide)
  cases move : partMove? (scopeAt fn pos) s0.stmt with
  | none =>
    rw [rowStmt_none move] at mem
    exact parent_let tree.self mem
  | some m =>
    rw [rowStmt_some move] at mem
    have root := root_of tree
    obtain ⟨_, same, whole⟩ := restored move (fun e he => row_written root he)
      (tree.imp fun _ h => h.fit) tree.self (fun eq => absurd eq is)
    obtain ⟨a, ha, _⟩ := partMove_moves move
    have other : m.stmt.prod ≠ "atom" ∧ m.stmt.prod ≠ "callee" := by
      rw [same]
      constructor <;> intro kind <;>
      · unfold rowExprs at ha
        rw [kind] at ha
        have ha : a ∈ ([] : List Tree) := ha
        cases ha
    have back : m.written (.node "propagate_let_rhs" ks) ∈ m.stmt.kids.map m.written :=
      List.mem_map_of_mem mem
    rw [← kids_back other.1 other.2, whole, written_node (by decide) (by decide)] at back
    exact parent_let tree.self back

private theorem read_after (reads : R.Reads src) (hf : fn ∈ (R.source src).fns)
    {pt : SourcePt} (stands : stmtAt fn.body pt.pos = some s0) (caller : pt.caller = none)
    {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
    (read : ReadAt (R.params src) (R.stateParams src) (R.source src) fn pt s0 pi rd fuel written)
    (phase : pt.phase = 9) : bindsAfter pi.stmt = bindsAfter s0 := by
  have plain : bindsAfter s0.stmt = bindsAfter s0 := by
    unfold bindsAfter
    rw [RootTypes.stmt_same (RootTypes.stmt_bare_at reads hf stands)]
  have mem := read.reads
  unfold rowReads at mem
  simp only [stands] at mem
  rcases List.mem_append.1 mem with left | right
  · rcases List.mem_cons.1 left with eq | moved
    · rw [(Prod.mk.inj eq).1]
      exact plain
    obtain ⟨m, hm, eq⟩ := List.mem_map.1 moved
    have listed : listStage? (R.params src) (R.source src) fn.name s0.stmt 9 = none := by simp [listStage?]
    unfold heldMoves at hm
    simp only [stands, SPt.of_plain caller, phase, listed] at hm
    have after := (Scope.row_binds reads hf stands).after
    rw [RootTypes.rowStmt_some (statementMove_some (Option.mem_toList.1 hm)), (Prod.mk.inj eq).1] at after
    exact after
  · split at right
    · rw [(Prod.mk.inj (List.mem_singleton.1 right)).1]
      exact plain
    · cases right

theorem Here.late_step {env : Env} {start : EntryStart} {received : start.Formed}
    {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
    {st0 : State (R.setting src)} {inputs : SValuation → Prop}
    (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (expressions : ExpressionsTake R src env start m prior) (writes : WritesTake R src env start m prior)
    {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
    (read : ReadAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written)
    (late : f.point.phase = 4 ∨ f.point.phase = 9 ∨ f.point.phase = 14)
    (jumps : PlainJump R src m f strand) : ReturningStep R src m prior s f strand fn st0 inputs := by
  have state := h.state
  have point : f.point = ⟨fn.name, f.point.pos, f.point.phase, none⟩ :=
    RootTypes.source_same h.named rfl rfl h.caller
  rw [point] at state
  have kind := (late_return premises.accepts premises.reads h.mem h.stands late state).imp_right
    (row_propagation premises.reads h.mem h.stands)
  rcases late with four | nine | join
  · exact h.last_step premises free ex read (.inl four) jumps
  · exact h.nine_step premises free ex expressions writes read nine kind
      (read_after premises.reads h.mem h.stands h.caller read nine) jumps
  · refine h.join_step premises read join ?_ jumps
    rcases kind with k | ⟨k, _⟩ <;> rw [k] <;> decide

end Kernel.FormsProof
