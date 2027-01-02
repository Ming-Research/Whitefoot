module

public import Whitefoot.DescribeProof.KnownReferents.Syntax

/-!
# The first row of a move of a part (part L8, #2193)

A move ends a root only when its path starts there and takes no referent
step. The row's other new versions are those of the temporary bindings
that hold its operand values. Their names begin with `#`.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open RootTypes (Own noMove written_none scopeReads stmt_derived root_of)
open _root_.Kernel.DescribeProof.Formed (gives_mapM)

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {consts : List (String × Owned)} {f : SourceFn} {q : SPos} {ph fuel : Nat} {s a : Tree} {m : PartMove}
  {r y : String} {acts : List (Act σ)}

theorem stage_list {es : List Tree} {i : Nat} {second : Bool} {caller : String}
    (stage : listStage? prm src caller s ph = some (es, i, second)) :
    s.prod = "return_stmt" ∧ es = s.kids.filter (·.prod == "expr") := by
  exact ⟨(RootTypes.stage_return stage).1, RootTypes.stage_exprs stage⟩

/-- A stage uses a single expression from the return. Every other first
row uses the statement itself. In both cases its operands are checked at
the position of the statement. -/
theorem moved_row (hs : stmtAt f.body q = some s) (R : RootTypes.Root s.stmt)
    (held : m ∈ heldMoves prm src f q ph) :
    beforeGuard s = s.stmt ∧ ∃ t, partMove? (scopeAt f q) t = some m ∧ ∀ e ∈ rowExprs t, e ∈ rowExprs s.stmt := by
  unfold heldMoves at held
  rw [hs] at held
  dsimp only at held
  split at held
  · next es i second stage =>
    obtain ⟨e, he, moves⟩ := Option.bind_eq_some_iff.1 (Option.mem_toList.1 held)
    obtain ⟨is, list⟩ := stage_list stage
    refine ⟨Listed.no_guard (by rw [is]; decide) (RootTypes.no_when R.derived (by rw [is]; decide)),
      _, moves, fun e' he' => ?_⟩
    have he' : e' ∈ [e].filter (·.prod == "expr") := he'
    cases List.mem_singleton.1 (List.mem_filter.1 he').1
    rw [rowExprs, is]
    rw [list] at he
    exact List.mem_of_getElem? he
  · have moves := statementMove_some (Option.mem_toList.1 held)
    exact ⟨RootTypes.partMove_whole R moves, _, moves, fun _ h => h⟩

theorem moved_clear (use : copiesReferences f q (atomExpr a) = true) (atom : a.prod = "atom")
    (move : movedPart? a = some y) (name : (scopeAt f q).lookup y = some r) :
    ¬ (sourceFixes prm src sp f).Whole r := by
  intro whole
  obtain ⟨ks, rfl⟩ := RootTypes.node_of atom (by decide)
  unfold movedPart? at move
  split at move
  · next w pr x steps hk =>
    split at move
    · cases move
    · next no =>
      cases move
      have hk : ks = [.leaf w, .node pr (.node "pbase" [.leaf x] :: steps)] := hk
      subst ks
      have first := through_first (f := f) (pos := q) (p := .node pr (.node "pbase" [.leaf x] :: steps)) (steps := steps)
        (y := x) use rfl name (whole_known whole)
      obtain ⟨step, mem, is⟩ := List.any_eq_true.1 first
      exact no (Bool.or_eq_true_iff.2 (.inr (List.any_eq_true.2 ⟨step, List.mem_of_mem_take mem, is⟩)))
  · cases move

theorem ended_from {t : Tree} {scope : List (String × String)} (moves : partMove? scope t = some m) (mem : r ∈ m.ended) :
    ∃ e ∈ rowExprs t, ∃ a ∈ operandsOf e, ∃ y, movedPart? a = some y ∧ scope.lookup y = some r := by
  have ended : r ∈ endedOwners scope t := by
    unfold partMove? at moves
    cases h : endedOwners scope t with
    | nil => rw [h] at moves; cases moves
    | cons a l => rw [h] at moves; cases moves; exact mem
  obtain ⟨x, hx, name⟩ := List.mem_filterMap.1 (List.mem_eraseDups.1 ended)
  obtain ⟨atom, ha, move⟩ := List.mem_filterMap.1 hx
  obtain ⟨e, he, ha⟩ := List.mem_flatMap.1 (List.mem_of_mem_drop ha)
  exact ⟨e, he, atom, ha, x, move, name⟩

theorem walks_flatten {F : Fixes} {ls : List (List (Act σ))} (all : ∀ l ∈ ls, Walks F l) :
    Walks F ls.flatten := by
  induction ls with
  | nil => exact .nil
  | cons l rest ih =>
    rw [List.flatten_cons]
    exact (all l List.mem_cons_self).append (ih fun x hx => all x (List.mem_cons_of_mem _ hx))

variable (reads : StateReading src prm sp consts) (hf : f ∈ src.fns)
include reads hf

theorem ended_clear (hs : stmtAt f.body q = some s) (held : m ∈ heldMoves prm src f q ph) (mem : r ∈ m.ended) :
    ¬ (sourceFixes prm src sp f).Whole r := by
  have R := root_of (stmt_derived reads hf hs)
  obtain ⟨all, t, moves, sub⟩ := moved_row hs R held
  obtain ⟨e, he, atom, ha, x, move, name⟩ := ended_from moves mem
  have source := sub _ he
  rcases RootTypes.row_sourced R source with sourced | ⟨w, p, _, _, _, rfl⟩
  · obtain ⟨own, is⟩ := RootTypes.operands_own R sourced atom ha
    exact moved_clear (copied reads hf (Listed.typed_at (mem_bodyPositions hs) hs (by
      rw [all]; exact Listed.trees_atom own (.inl is)))) is move name
  · have ha : atom ∈ [Tree.node "atom" [.leaf w, p]] := ha
    cases List.mem_singleton.1 ha
    have listed : (q, s) ∈ statementsOf f := List.mem_filterMap.2 ⟨q, mem_bodyPositions hs, by rw [hs]; rfl⟩
    have checked := List.all_eq_true.1 (Bool.and_eq_true_iff.1 (reads.known.used f hf)).2 _ listed
    exact moved_clear (List.all_eq_true.1 checked _ source) rfl move name

theorem ended_apart (hs : stmtAt f.body q = some s) (held : m ∈ heldMoves prm src f q ph) (mem : r ∈ m.ended)
    (y : String) : r ≠ referentName y := by
  obtain ⟨_, _, moves, _⟩ := moved_row hs (root_of (stmt_derived reads hf hs)) held
  obtain ⟨_, _, _, _, _, _, name⟩ := ended_from moves mem
  exact scope_apart reads hf name y

theorem held_operand (hs : stmtAt f.body q = some s) (held : m ∈ heldMoves prm src f q ph)
    {x : String × Tree} (hx : x ∈ m.held) : Operand f q noMove (heldAtom x.2) := by
  have R := root_of (stmt_derived reads hf hs)
  have whole := (moved_row hs R held).1
  have seen : ∀ u, Own s.stmt u → Seen f q (noMove.written u) := by
    intro u own
    rw [written_none rfl]
    exact ⟨own.derived R, s.stmt, R.small, own,
      fun e he => Listed.typed_at (mem_bodyPositions hs) hs (by rw [whole]; exact he)⟩
  have read := (RootTypes.held_reads (RootTypes.body_derived reads hf) hs held x hx).2
  rw [whole] at read
  obtain ⟨⟨ks, eq⟩, _, own | ⟨p, hp, own, is⟩⟩ := read
  · refine .atom ?_ (seen _ own)
    unfold heldAtom
    rw [eq]
    split <;> rfl
  · rw [hp]
    exact .part is (seen _ own)

theorem slot_atoms (hs : stmtAt f.body q = some s) (held : m ∈ heldMoves prm src f q ph) :
    RootTypes.HeldAtoms m.held := by
  have all := RootTypes.held_reads (RootTypes.body_derived reads hf) hs held
  exact fun x hx => ⟨(all x hx).1, (all x hx).2.1⟩

theorem partMove_walks (index : Option Nat) (hs : stmtAt f.body q = some s) (held : m ∈ heldMoves prm src f q ph) {nm : String → String}
    (got : partMoveActs (scopeReads prm sp src f q) fuel q (m.saved index) nm = some acts) : Walks (sourceFixes prm src sp f) acts := by
  have I := source_inputs reads hf (scope_names reads hf q)
  have atoms := slot_atoms reads hf hs held
  unfold partMoveActs at got
  obtain ⟨holds, made, got⟩ := Option.bind_eq_some_iff.1 got
  have each : ∀ l ∈ holds, Walks (sourceFixes prm src sp f) l := by
    refine gives_mapM _ (fun ⟨x, a⟩ hx l h => ?_) holds made
    dsimp only at h
    obtain ⟨_, h⟩ := RootTypes.guarded h
    obtain ⟨⟨as, v⟩, got, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨z, hz, eq⟩ : ∃ z ∈ m.held, (x, a) = (saveKey index z.1, z.2) := by
      cases index with
      | none => exact ⟨(x, a), hx, rfl⟩
      | some i =>
        simp only [PartMove.saved] at hx
        obtain ⟨z, hz, same⟩ := List.mem_map.mp hx
        exact ⟨z, hz, same.symm⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    have w := (evaluations I fuel).atom _ _ (held_operand reads hf hs held hz) _ got
    exact w.append (walks_one (held_clear reads hf q (saveKey_head index (atoms _ hz).1)))
  cases got
  refine Walks.append ?_ (walks_all fun a ha => ?_)
  · exact walks_flatten each
  · obtain ⟨_, hr, rfl⟩ := List.mem_map.1 ha
    exact ⟨ended_clear reads hf hs held hr, ended_apart reads hf hs held hr, fun e => nomatch e⟩

end Kernel.DescribeProof.KnownReferents
