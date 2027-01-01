module

public import Whitefoot.DescribeProof.KnownReferents.Edges
public import Whitefoot.DescribeProof.KnownReferents.Parts

/-!
# Evaluating a list of results (part L8, #2193)

The first row can end owners and hold operands. On the second row the
expression read over those held values restores to the same member of
the original return. Only the temporary bindings leave on this edge.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open RootTypes (scopeReads heldReads noMove written_none stmt_derived root_of Own)

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {consts : List (String × Owned)} {f : SourceFn} {pt : SourcePt} {q : SPos} {m : PartMove}
  {s e : Tree} {es : List Tree} {i : Nat} {second : Bool}

theorem list_restored (is : e.prod = "expr") (written : RootTypes.Written e)
    (moves : partMove? (scopeAt f q) (.node "return_stmt" [e]) = some m) :
    m.written ((rowExprs m.stmt).headD e) = e ∧ ((rowExprs m.stmt).headD e).prod = "expr" := by
  have one : rowExprs (.node "return_stmt" [e]) = [e] := by
    change [e].filter (·.prod == "expr") = [e]
    simp [is]
  obtain ⟨_, es', stmt, back, exprs⟩ := RootTypes.partMove_restored moves (by
    rw [one]
    intro t ht
    cases List.mem_singleton.1 ht
    exact written)
  rw [one] at back
  obtain ⟨e', rfl, eq⟩ := List.map_eq_singleton_iff.1 back
  have is' := exprs e' List.mem_cons_self
  have same : m.stmt = .node "return_stmt" [e'] := by
    rw [stmt]
    change Tree.node "return_stmt" (refill (·.prod == "expr") [e] [e']) = _
    simp [refill, is]
  rw [same]
  change m.written (([e'].filter (·.prod == "expr")).headD e) = e ∧
    (([e'].filter (·.prod == "expr")).headD e).prod = "expr"
  simp [is', eq]

variable (reads : StateReading src prm sp consts) (hf : f ∈ src.fns) (formal : FormalRoots sp f)
include reads hf formal

theorem held_leaves (m : PartMove) (q : SPos) :
    Walks (sourceFixes sp f) ((m.names q).map fun (_, r) => Act.leave (σ := σ) r) := by
  refine walks_all fun a ha => ?_
  obtain ⟨_, mem, rfl⟩ := List.mem_map.1 ha
  obtain ⟨⟨x, _⟩, _, rfl⟩ := List.mem_map.1 mem
  exact local_leave reads hf formal x q

/-- The places a joined transfer held end after the call reads them. -/
theorem transfer_leaves (q : SPos) : Walks (sourceFixes sp f) (heldAtTransfer (σ := σ) f q) := by
  unfold heldAtTransfer
  refine walks_all fun a ha => ?_
  obtain ⟨_, mem, rfl⟩ := List.mem_map.1 ha
  obtain ⟨_, _, mem⟩ := List.mem_flatMap.1 mem
  obtain ⟨⟨x, _⟩, _, rfl⟩ := List.mem_map.1 mem
  exact local_leave reads hf formal x q

theorem list_walks (hs : stmtAt f.body pt.pos = some s)
    (stage : listStage? prm src f.name s.stmt pt.phase = some (es, i, second)) (fuel : Nat) :
    EdgeList (sourceFixes sp f) (listEdges prm sp src f pt (scopeReads prm sp src f pt.pos) fuel es i second) := by
  have held := RootTypes.stage_held hs stage
  obtain ⟨is, list⟩ := stage_list stage
  have R := root_of (stmt_derived reads hf hs)
  unfold listEdges
  extract_lets nm value
  have hValue : ∀ {m : PartMove} {rd e leaves}, RowNames sp f pt.pos m rd →
      Args (Operand f pt.pos m) e → Walks (sourceFixes sp f) leaves →
      EdgeList (sourceFixes sp f) (value rd e leaves) := by
    intro m rd e leaves names args done
    have I := source_inputs reads hf names
    have quiet : ∀ {acts owns}, Walks (sourceFixes sp f) acts → EdgeList (sourceFixes sp f)
        (mkEdge f pt [] 0 (some ((pt.pos, afterListed es.length i), [])) (acts ++ leaves) none owns) :=
      fun w => edge_walk reads hf formal (fun _ h => by cases h)
        (literal_site _ (by unfold afterListed; split <;> omega)) (w.append done)
    simp only [value]
    split
    · next dc called =>
      split
      · next made =>
        exact call_edge_walk reads hf formal (fun _ h => by cases h)
          (.inl (literal_site _ (by unfold afterListed; split <;> omega)))
          (call_walks I (declared_args args called) made) done
      · exact edges_nil
    · next obj =>
      split
      · next made _ =>
        have walk := (evaluations I fuel).atom _ _ (object_arg args obj) _ made
        exact edges_object _ (quiet (walk.append (walks_one trivial)))
      · exact edges_nil
    · exact edges_nil
    · split
      · next made => exact quiet (expr_walks I args made)
      · exact edges_nil
  clear_value value
  split
  · exact edges_nil
  · next e he =>
    have mem := List.mem_of_getElem? he
    rw [list] at mem
    obtain ⟨inside, expr⟩ := List.mem_filter.1 mem
    have expr := eq_of_beq expr
    have own := (Own.self (t := s.stmt) (by rw [is]; decide)).kid R inside (by rw [expr]; decide)
    have seen := stmt_seen reads hf hs (by rw [is]; decide) (by rw [is]; decide) own
    rw [he, Option.bind_some] at held
    dsimp only [listedItem, ListedItem.resume, ListedItem.evaluated]
    split
    · have plain : Seen f pt.pos (noMove.written e) := by rw [written_none rfl]; exact seen
      exact hValue (scope_names reads hf _) (seen_args .nil plain expr) .nil
    · next m moves =>
      have moves : partMove? (scopeAt f pt.pos) (.node "return_stmt" [e]) = some m := moves
      rw [moves] at held
      have slot : m ∈ heldMoves prm src f pt.pos pt.phase := by rw [held]; exact List.mem_cons_self
      dsimp only
      split
      · have atoms := slot_atoms reads hf hs slot
        have source : e ∈ rowExprs s.stmt := by rw [rowExprs, is]; exact mem
        obtain ⟨back, kind⟩ := list_restored expr (RootTypes.row_written R source) moves
        refine hValue (item_names reads hf i _ atoms) (seen_args atoms (by rw [back]; exact seen) kind) ?_
        refine walks_all fun a ha => ?_
        obtain ⟨_, member, rfl⟩ := List.mem_map.mp ha
        obtain ⟨⟨x, _⟩, _, rfl⟩ := List.mem_map.mp member
        exact local_leave reads hf formal (listedKey i x) pt.pos
      · split
        · next made =>
          exact edge_walk reads hf formal (fun _ h => by cases h) (literal_site _ (by omega))
            (partMove_walks reads hf (some i) hs slot made)
        · exact edges_nil

end Kernel.DescribeProof.KnownReferents
